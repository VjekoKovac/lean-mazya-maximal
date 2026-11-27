module

public import Mazya.FrequencyPackets
public import Mazya.Positive
public import Mazya.Embedding
public import Mathlib.Tactic

/-! Uniform Besov estimates for the Section 3 test sequence. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped NNReal ENNReal SchwartzMap FourierTransform RealInnerProductSpace
namespace Mazya

variable {n : ℕ}

/-- Evaluation of the projection of a Schwartz function is linear in that input. -/
def schwartzBlockAt (m : 𝓢(Domain n, ℂ)) (x : Domain n) :
    𝓢(Domain n, ℂ) →ₗ[ℂ] ℂ where
  toFun f := (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ m) f) x
  map_add' f g := by simp
  map_smul' c f := by simp

theorem schwartzBlockAt_apply (m f : 𝓢(Domain n, ℂ)) (x : Domain n) :
    schwartzBlockAt m x f = projection m (f.toLp 2) x := by
  rw [projection_fourier_schwartz]
  change (𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 (𝓕⁻ m)) (𝓕 f))) x = _
  simp only [fourier_fourierInv_eq]
  exact congrFun (SchwartzMap.fourierInv_coe _) x

/-- Real sine modulation is the difference of positive and negative packets divided by 2i. -/
def sinePackets (a : 𝓢(Domain n, ℂ)) (v : ℕ → Domain n) (N : ℕ) : 𝓢(Domain n, ℂ) :=
  (2*Complex.I : ℂ)⁻¹ • ∑ k ∈ Finset.range N, (wavePacket a (v k) - wavePacket a (-v k))

private theorem proj_sinePackets_le (m a : 𝓢(Domain n, ℂ)) (v : ℕ → Domain n) (N : ℕ)
    (x : Domain n) (b : ℕ → ℝ)
    (hb : ∀ k, ‖projection m ((wavePacket a (v k)).toLp 2) x‖ ≤ b k)
    (hb' : ∀ k, ‖projection m ((wavePacket a (-v k)).toLp 2) x‖ ≤ b k) :
    ‖projection m ((sinePackets a v N).toLp 2) x‖ ≤ ∑ k ∈ Finset.range N, b k := by
  let P := schwartzBlockAt m x
  have hn : ‖((2*Complex.I : ℂ)⁻¹)‖ = 1/2 := by simp
  rw [← schwartzBlockAt_apply]
  change ‖P _‖ ≤ _
  simp only [sinePackets, map_smul, map_sum, map_sub, norm_smul, hn]
  have h := norm_sum_le (Finset.range N) (fun k => P (wavePacket a (v k)) - P (wavePacket a (-v k)))
  have bound : ∑ k ∈ Finset.range N, ‖P (wavePacket a (v k)) - P (wavePacket a (-v k))‖ ≤
      ∑ k ∈ Finset.range N, 2*b k := by
    apply Finset.sum_le_sum
    intro k hk
    refine (norm_sub_le _ _).trans ?_
    simp only [P, schwartzBlockAt_apply]
    linarith [hb k, hb' k]
  rw [← Finset.mul_sum] at bound
  linarith

/-- The input frequencies are 2, 4, …, 2ᴺ. Every finite sum has the same bound,
independent of N, for the concrete low block and supremum over high blocks. -/
theorem uniform_besov_sinePackets {φ : ℝ → ℝ} (hφ : IsCutoff φ) (hn : 0 < n)
    (a : 𝓢(Domain n, ℂ)) (v : ℕ → Domain n) (hv : ∀ k, ‖v k‖ = 2^(k+1)) :
    ∃ C : ℝ≥0, ∀ N : ℕ, besovNorm φ ((sinePackets a v N).toLp 2) ≤ C := by
  obtain ⟨A,hA,hlo⟩ := low_packet_envelope hφ a
  obtain ⟨B,hB,hhi⟩ := band_packet_envelope hφ a hn
  have hv' (k : ℕ) : 1 ≤ ‖v k‖ := by rw [hv]; exact one_le_pow₀ (by norm_num)
  have hvn' (k : ℕ) : 1 ≤ ‖-v k‖ := by rw [norm_neg]; exact hv' k
  refine ⟨⟨2*A+4*B, by positivity⟩, fun N => ?_⟩
  have hlow (x : Domain n) : ‖projection (lowSymbol φ) ((sinePackets a v N).toLp 2) x‖ ≤ 2*A := by
    obtain ⟨m, hm⟩ := lowSymbol_schwartz (n:=n) hφ
    rw [← hm]
    refine (proj_sinePackets_le m a v N x (fun k => A*((1/2:ℝ)^k)) (fun k => ?_)
      (fun k => ?_)).trans ?_
    · rw [hm]
      refine (hlo _ (hv' k) x).trans ?_
      rw [hv, pow_succ, div_pow, one_pow, ← mul_div_assoc, mul_one]
      gcongr; linarith [show 0 < (2:ℝ)^k by positivity]
    · rw [hm]
      refine (hlo _ (hvn' k) x).trans ?_
      rw [norm_neg, hv, pow_succ, div_pow, one_pow, ← mul_div_assoc, mul_one]
      gcongr; linarith [show 0 < (2:ℝ)^k by positivity]
    · rw [← Finset.mul_sum, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hA
  have hband (j : ℕ) (x : Domain n) :
      ‖projection (bandSymbol φ j) ((sinePackets a v N).toLp 2) x‖ ≤ 4*B := by
    let r := (2:ℝ)/2^j
    have hr : 0 < r := by positivity
    let w (k : ℕ) := min (2^k*r) (2^k*r)⁻¹
    have hw (k : ℕ) : min (‖v k‖/2^j) ((2:ℝ)^j/‖v k‖) = w k := by
      simp only [w, r, hv k, pow_succ, mul_div_assoc, mul_inv_rev, inv_div]
      congr 1
      field_simp
    obtain ⟨m, hm⟩ := bandSymbol_schwartz (n:=n) hφ j
    rw [← hm]
    refine (proj_sinePackets_le m a v N x (fun k => B*w k) (fun k => ?_)
      (fun k => ?_)).trans ?_
    · simpa only [hm, ← hw] using hhi _ (hv' k) j x
    · simpa only [hm, norm_neg, ← hw] using hhi _ (hvn' k) j x
    · obtain ⟨hs, hsum⟩ := dyadic_cancellation_sum hr
      have hb : (∑ k ∈ Finset.range N, w k) ≤ 4 :=
        (hs.sum_le_tsum _ (fun k _ => le_min (by positivity) (by positivity))).trans hsum
      rw [← Finset.mul_sum, mul_comm 4]
      exact mul_le_mul_of_nonneg_left hb hB
  have htop := eLpNormEssSup_le_of_ae_bound (μ:=volume) (.of_forall hlow)
  have htop' (j : ℕ) := eLpNormEssSup_le_of_ae_bound (μ:=volume) (.of_forall (hband j))
  have hloMeas : AEStronglyMeasurable (projection (lowSymbol φ) ((sinePackets a v N).toLp 2)) volume := by
    obtain ⟨H, hH⟩ := lowKernel_schwartz (n:=n) hφ
    exact (projection_measurable _ _ (hH ▸ H.continuous.measurable)).aestronglyMeasurable
  have hhiMeas (j : ℕ) : AEStronglyMeasurable (projection (bandSymbol φ j) ((sinePackets a v N).toLp 2)) volume := by
    obtain ⟨H, hH⟩ := bandKernel_schwartz (n:=n) hφ j
    exact (projection_measurable _ _ (hH ▸ H.continuous.measurable)).aestronglyMeasurable
  simp only [besovNorm, eLpNorm_exponent_top hloMeas, eLpNorm_exponent_top (hhiMeas _)]
  refine (add_le_add htop (iSup_le htop')).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_coe_nnreal (p := ⟨2*A+4*B, by positivity⟩)

end Mazya
