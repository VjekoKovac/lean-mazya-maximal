module

public import Mazya.LittlewoodPaley
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

/-!
# Frequency localization of the test functions

The projection of a Schwartz test function can be computed by multiplying its
Fourier transform by the symbol. This makes the finite overlap of spectrally
localized test functions explicit.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap Convolution RealInnerProductSpace
namespace Mazya
variable {n : ℕ}

/-- The paper's projection on an L² class agrees pointwise with the usual
Schwartz Fourier multiplier, including its convolution normalization. -/
theorem projection_fourier_schwartz (m f : 𝓢(Domain n, ℂ)) (x : Domain n) :
    projection m (f.toLp 2) x =
      (𝓕⁻ (fun ξ => m ξ * (𝓕 f) ξ)) x := by
  let M := ContinuousLinearMap.mul ℂ ℂ
  obtain h := SchwartzMap.convolution_apply M (𝓕⁻ m) f x
  have hL : projection m (f.toLp 2) x =
      SchwartzMap.convolution M (𝓕⁻ m) f x := by
    rw [h, MeasureTheory.convolution_def]
    unfold projection
    apply integral_congr_ae
    have hrep : ∀ᵐ u ∂volume, (f.toLp 2 volume) u = f u := f.coeFn_toLp 2 volume
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hrep] with y hy
    change (f.toLp 2) (x-y) = f (x-y) at hy
    rw [hy, ← SchwartzMap.fourierInv_coe]
    exact mul_comm _ _
  rw [hL]
  change (𝓕⁻ (SchwartzMap.pairing M (𝓕 (𝓕⁻ m)) (𝓕 f))) x = _
  simp only [FourierTransform.fourier_fourierInv_eq]
  exact congrFun (SchwartzMap.fourierInv_coe _) x

/-- Taking absolute values after Fourier inversion gives the frequency-side L¹ estimate. -/
theorem norm_projection_fourier_le (m f : 𝓢(Domain n, ℂ)) (x : Domain n) :
    ‖projection m (f.toLp 2) x‖ ≤ ∫ ξ, ‖m ξ * (𝓕 f) ξ‖ := by
  rw [projection_fourier_schwartz, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-- A modulation written as an inverse Fourier transform of a translated envelope. -/
def wavePacket (a : 𝓢(Domain n, ℂ)) (v : Domain n) : 𝓢(Domain n, ℂ) :=
  𝓕⁻ (a.compSubConstCLM ℂ v)

theorem fourier_wavePacket (a : 𝓢(Domain n, ℂ)) (v ξ : Domain n) :
    (𝓕 (wavePacket a v)) ξ = a (ξ-v) := by simp [wavePacket]

/-- Physical-space description with the same Fourier convention as the paper. -/
theorem wavePacket_apply (a : 𝓢(Domain n, ℂ)) (v x : Domain n) :
    wavePacket a v x = 𝐞 ⟪v,x⟫ • (𝓕⁻ a) x := by
  unfold wavePacket
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  let g := fun ξ : Domain n => 𝐞 ⟪ξ,x⟫ • a ξ
  have h (ξ : Domain n) : 𝐞 ⟪ξ,x⟫ • (a.compSubConstCLM ℂ v) ξ =
      (𝐞 ⟪v,x⟫ : Circle) • g (ξ-v) := by
    simp only [g, SchwartzMap.compSubConstCLM_apply, ← smul_assoc,
      smul_eq_mul, ← AddChar.map_add_eq_mul, inner_sub_left, add_sub_cancel]
  simp_rw [h]
  rw [Circle.smul_def, ← integral_smul]
  simp only [← Circle.smul_def]
  rw [show (∫ ξ, (𝐞 ⟪v,x⟫ : Circle) • g (ξ-v)) =
    ∫ ξ, (𝐞 ⟪v,x⟫ : Circle) • g ξ from integral_sub_right_eq_self (fun ξ => (𝐞 ⟪v,x⟫ : Circle) • g ξ) v]

/-- A compact multiplier at distance at least D from the modulation frequency
can be estimated by any Schwartz decay seminorm of the envelope. -/
theorem norm_projection_packet_gap (m a : 𝓢(Domain n, ℂ)) {R D : ℝ}
    (hR : 0 ≤ R) (hD : 0 < D) (q : ℕ) (hm : ∀ ξ, ‖m ξ‖ ≤ 1)
    (hsupp : ∀ ξ, R < ‖ξ‖ → m ξ = 0) (v : Domain n)
    (hgap : ∀ ξ, m ξ ≠ 0 → D ≤ ‖ξ-v‖) (x : Domain n) :
    ‖projection m ((wavePacket a v).toLp 2) x‖ ≤
      (SchwartzMap.seminorm ℝ q 0 a) / D^q *
        (R^n * volume.real (Metric.closedBall (0 : Domain n) 1)) := by
  let s := Metric.closedBall (0 : Domain n) R
  let C := (SchwartzMap.seminorm ℝ q 0 a) / D^q
  have hbound := norm_projection_fourier_le m (wavePacket a v) x
  simp_rw [fourier_wavePacket] at hbound
  refine hbound.trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (fun ξ hξ => by
    have : R < ‖ξ‖ := by simpa [s] using hξ
    simp [hsupp ξ this])]
  have hlim : ∀ ξ ∈ s, ‖‖m ξ * a (ξ-v)‖‖ ≤ C := by
    intro ξ hξ
    by_cases hz : m ξ = 0
    · simp only [hz, zero_mul, norm_zero]
      exact div_nonneg (apply_nonneg _ _) (pow_nonneg hD.le _)
    rw [norm_norm, norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hm ξ)).trans
    apply (le_div_iff₀ (pow_pos hD _)).mpr
    calc
      ‖a (ξ-v)‖ * D^q ≤ ‖a (ξ-v)‖ * ‖ξ-v‖^q := by gcongr; exact hgap ξ hz
      _ ≤ _ := by simpa only [mul_comm] using SchwartzMap.norm_pow_mul_le_seminorm ℝ a q (ξ-v)
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (isCompact_closedBall (0:Domain n) R).measure_lt_top hlim
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    Measure.addHaar_real_closedBall' volume _ hR, finrank_euclideanSpace_fin] at h
  exact h

/-- The large-modulation estimate in (3.2). -/
theorem norm_projection_packet_far (m a : 𝓢(Domain n, ℂ)) {R : ℝ} (hR : 0 < R)
    (hm : ∀ ξ, ‖m ξ‖ ≤ 1) (hsupp : ∀ ξ, R < ‖ξ‖ → m ξ = 0)
    {v : Domain n} (hv : 2*R ≤ ‖v‖) (x : Domain n) :
    ‖projection m ((wavePacket a v).toLp 2) x‖ ≤
      (SchwartzMap.seminorm ℝ n 0 a) *
      volume.real (Metric.closedBall (0 : Domain n) 1) * ((2*R)/‖v‖)^n := by
  have hvpos : 0 < ‖v‖ := by linarith
  refine (norm_projection_packet_gap m a hR.le (D:=‖v‖/2) (by positivity) n hm hsupp v
    (fun ξ hξ => ?_) x).trans_eq ?_
  · have hξ' : ‖ξ‖ ≤ R := le_of_not_gt (fun hh => hξ (hsupp ξ hh))
    have htri := norm_add_le (v-ξ) ξ
    rw [sub_add_cancel, norm_sub_rev] at htri
    linarith
  · simp only [div_pow, mul_pow]
    field_simp


/-- A uniform estimate for the finitely many resonant modes. -/
theorem norm_projection_packet_le (m a : 𝓢(Domain n, ℂ)) (hm : ∀ ξ, ‖m ξ‖ ≤ 1)
    (v x : Domain n) :
    ‖projection m ((wavePacket a v).toLp 2) x‖ ≤ ∫ ξ, ‖a ξ‖ := by
  have h := norm_projection_fourier_le m (wavePacket a v) x
  simp_rw [fourier_wavePacket] at h
  refine h.trans ?_
  rw [← integral_sub_right_eq_self (fun ξ => ‖a ξ‖) v]
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (a.integrable.norm.comp_sub_right v)
  filter_upwards with ξ
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm ξ)

private theorem cutoff_range {φ : ℝ → ℝ} (hφ : IsCutoff φ) (t : ℝ) :
    0 ≤ φ t ∧ φ t ≤ 1 := by
  constructor
  · by_cases ht : 2 ≤ t
    · rw [hφ.zero _ ht]
    · exact (hφ.zero 2 le_rfl) ▸ hφ.antitone (le_of_not_ge ht)
  · by_cases ht : t ≤ 1
    · rw [hφ.one _ ht]
    · exact (hφ.one 1 le_rfl) ▸ hφ.antitone (le_of_not_ge ht)

private theorem band_range {φ : ℝ → ℝ} (hφ : IsCutoff φ) (j : ℕ) (ξ : Domain n) :
    ‖bandSymbol φ j ξ‖ ≤ 1 := by
  unfold bandSymbol
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  obtain ⟨ha, hb⟩ := cutoff_range hφ (‖ξ‖ / 2 ^ (j+1))
  obtain ⟨hc, hd⟩ := cutoff_range hφ (‖ξ‖ / 2 ^ j)
  constructor <;> linarith

private theorem band_zero_below {φ : ℝ → ℝ} (hφ : IsCutoff φ) (j : ℕ) (ξ : Domain n)
    (hξ : ‖ξ‖ ≤ 2^j) : bandSymbol φ j ξ = 0 := by
  have hξ' : ‖ξ‖ ≤ 2^(j+1) := hξ.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  simp [bandSymbol, hφ.one _ ((div_le_one (by positivity)).mpr hξ),
    hφ.one _ ((div_le_one (by positivity)).mpr hξ')]

private theorem band_zero_above {φ : ℝ → ℝ} (hφ : IsCutoff φ) (j : ℕ) (ξ : Domain n)
    (hξ : 4*2^j ≤ ‖ξ‖) : bandSymbol φ j ξ = 0 := by
  have h1 : 2*(2:ℝ)^j ≤ ‖ξ‖ := by nlinarith only [hξ, (show 0 ≤ (2:ℝ)^j by positivity)]
  have h2 : 2*(2:ℝ)^(j+1) ≤ ‖ξ‖ := by rw [pow_succ]; linarith
  simp [bandSymbol, hφ.zero _ ((le_div_iff₀ (by positivity)).mpr h1),
    hφ.zero _ ((le_div_iff₀ (by positivity)).mpr h2)]

/-- For modulation frequencies below the band, rapid decay on the other
side of the annulus supplies a factor 2⁻ʲ, independently of the modulation. -/
theorem band_packet_below {φ : ℝ → ℝ} (hφ : IsCutoff φ) (a : 𝓢(Domain n, ℂ))
    (j : ℕ) {v : Domain n} (hv : 2*‖v‖ ≤ 2^j) (x : Domain n) :
    ‖projection (bandSymbol φ j) ((wavePacket a v).toLp 2) x‖ ≤
      (SchwartzMap.seminorm ℝ (n+1) 0 a) * 2^(n+1) * 4^n *
        volume.real (Metric.closedBall (0 : Domain n) 1) / 2^j := by
  obtain ⟨m, hm⟩ := bandSymbol_schwartz (n:=n) hφ j
  rw [← hm]
  refine (norm_projection_packet_gap m a (R:=4*2^j) (D:=2^j/2) (by positivity)
    (by positivity) (n+1) (fun ξ => by rw [congrFun hm]; exact band_range hφ j ξ)
    (fun ξ hξ => by rw [congrFun hm]; exact band_zero_above hφ j ξ hξ.le) v
    (fun ξ hξ => ?_) x).trans_eq ?_
  · have hh : 2^j < ‖ξ‖ := lt_of_not_ge (fun hz => hξ (by rw [congrFun hm]; exact band_zero_below hφ _ _ hz))
    have htri := norm_add_le (ξ-v) v
    rw [sub_add_cancel] at htri
    linarith
  · let z := (2:ℝ)^j
    change _ / (z/2)^(n+1) * ((4*z)^n * _) = _ / z
    have hz : z ≠ 0 := by positivity
    simp only [div_pow, mul_pow, pow_succ]
    field_simp


/-- The paper's large-modulation estimate, specialized to the actual dyadic symbols. -/
theorem band_packet_above {φ : ℝ → ℝ} (hφ : IsCutoff φ) (a : 𝓢(Domain n, ℂ))
    (j : ℕ) {v : Domain n} (hv : 8*2^j ≤ ‖v‖) (x : Domain n) :
    ‖projection (bandSymbol φ j) ((wavePacket a v).toLp 2) x‖ ≤
      (SchwartzMap.seminorm ℝ n 0 a) * volume.real (Metric.closedBall (0 : Domain n) 1) *
        ((8*2^j)/‖v‖)^n := by
  obtain ⟨m, hm⟩ := bandSymbol_schwartz (n:=n) hφ j
  rw [← hm]
  convert norm_projection_packet_far m a (R:=4*2^j) (by positivity)
    (fun ξ => by rw [congrFun hm]; exact band_range hφ j ξ)
    (fun ξ hξ => by rw [congrFun hm]; exact band_zero_above hφ j ξ hξ.le)
    (v:=v) (by linarith) x using 1; ring_nf

/-- One integrable geometric profile controls all high blocks of a single
modulation, with constants independent of its frequency, the band and x. -/
theorem band_packet_envelope {φ : ℝ → ℝ} (hφ : IsCutoff φ) (a : 𝓢(Domain n, ℂ))
    (hn : 0 < n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Domain n), 1 ≤ ‖v‖ → ∀ j x,
    ‖projection (bandSymbol φ j) ((wavePacket a v).toLp 2) x‖ ≤
      C * min (‖v‖ / 2^j) (2^j / ‖v‖) := by
  let V := volume.real (Metric.closedBall (0 : Domain n) 1)
  let A := (SchwartzMap.seminorm ℝ (n+1) 0 a) * 2^(n+1) * 4^n * V
  let B := (SchwartzMap.seminorm ℝ n 0 a) * V
  let L := ∫ ξ, ‖a ξ‖
  have hV : 0 ≤ V := measureReal_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  let C := A + B * 8^n + 8*L
  have hAC : A ≤ C := by dsimp [C]; linarith [mul_nonneg hB (show 0 ≤ (8:ℝ)^n by positivity)]
  have hBC : B * 8^n ≤ C := by dsimp [C]; linarith
  have hLC : 8*L ≤ C := by dsimp [C]; linarith [mul_nonneg hB (show 0 ≤ (8:ℝ)^n by positivity)]
  refine ⟨C, hA.trans hAC, ?_⟩
  intro v hv j x
  let R := (2:ℝ)^j
  have hR : 0 < R := by positivity
  have hv' : 0 < ‖v‖ := by linarith
  change _ ≤ C * min (‖v‖/R) (R/‖v‖)
  by_cases hlo : 2*‖v‖ ≤ R
  · have h := band_packet_below hφ a j hlo x
    change _ ≤ A/R at h
    have h₁ : ‖v‖/R ≤ 1 := (div_le_one hR).2 (by linarith)
    have h₂ : 1 ≤ R/‖v‖ := (one_le_div hv').2 (by linarith)
    rw [min_eq_left (h₁.trans h₂)]
    refine h.trans ?_
    rw [← mul_div_assoc]
    gcongr
    exact hAC.trans (le_mul_of_one_le_right (hA.trans hAC) hv)
  by_cases hhi : 8*R ≤ ‖v‖
  · have h := band_packet_above hφ a j hhi x
    change _ ≤ B * ((8*R)/‖v‖)^n at h
    have h₁ : R/‖v‖ ≤ 1 := (div_le_one hv').2 (by linarith)
    have h₂ : 1 ≤ ‖v‖/R := (one_le_div hR).2 (by linarith)
    rw [min_eq_right (h₁.trans h₂)]
    calc
      _ ≤ B * ((8*R)/‖v‖)^n := h
      _ = (B * 8^n) * (R/‖v‖)^n := by rw [mul_div_assoc, mul_pow]; ring
      _ ≤ C * (R/‖v‖) := mul_le_mul hBC
        (pow_le_of_le_one (by positivity) h₁ hn.ne') (by positivity) (hA.trans hAC)
  · obtain ⟨m,hm⟩ := bandSymbol_schwartz (n:=n) hφ j
    have h := norm_projection_packet_le m a (fun ξ => by rw [congrFun hm]; exact band_range hφ j ξ) v x
    rw [hm] at h
    have h₁ : 1/8 ≤ ‖v‖/R := (le_div_iff₀ hR).2 (by linarith)
    have h₂ : 1/8 ≤ R/‖v‖ := (le_div_iff₀ hv').2 (by linarith)
    have hh := mul_le_mul hLC (le_min h₁ h₂) (by norm_num) (hA.trans hAC)
    change _ ≤ L at h
    linarith

/-- The low block of a single modulation has inverse-frequency decay. -/
theorem low_packet_envelope {φ : ℝ → ℝ} (hφ : IsCutoff φ) (a : 𝓢(Domain n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Domain n), 1 ≤ ‖v‖ → ∀ x,
    ‖projection (lowSymbol φ) ((wavePacket a v).toLp 2) x‖ ≤ C / ‖v‖ := by
  obtain ⟨m,hm⟩ := lowSymbol_schwartz (n:=n) hφ
  have hnorm (ξ : Domain n) : ‖m ξ‖ ≤ 1 := by
    rw [congrFun hm, lowSymbol, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_range hφ _).1]
    exact (cutoff_range hφ _).2
  have hs (ξ : Domain n) (hξ : 2 < ‖ξ‖) : m ξ = 0 := by
    rw [congrFun hm, lowSymbol, hφ.zero _ hξ.le]
    simp
  let V := volume.real (Metric.closedBall (0 : Domain n) 1)
  let A := (SchwartzMap.seminorm ℝ 1 0 a) * 2 * (2:ℝ)^n * V
  let L := ∫ ξ, ‖a ξ‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hA : 0 ≤ A := by dsimp [A,V]; positivity
  refine ⟨A + 4*L, by positivity, ?_⟩
  intro v hv x
  rw [← hm]
  have hv' : 0 < ‖v‖ := by linarith
  by_cases hfar : 4 ≤ ‖v‖
  · have hgap (ξ : Domain n) (hξ : m ξ ≠ 0) : ‖v‖/2 ≤ ‖ξ-v‖ := by
      have hξ' : ‖ξ‖ ≤ 2 := le_of_not_gt (fun hh => hξ (hs ξ hh))
      have htri := norm_add_le (v-ξ) ξ
      rw [sub_add_cancel, norm_sub_rev] at htri
      linarith
    refine (norm_projection_packet_gap m a (R:=2) (D:=‖v‖/2) (by norm_num)
      (by positivity) 1 hnorm hs v hgap x).trans ?_
    rw [pow_one]
    dsimp only [A, V]
    field_simp
    linarith
  · refine (norm_projection_packet_le m a hnorm v x).trans ((le_div_iff₀ hv').2 ?_)
    change L*‖v‖ ≤ A + 4*L
    nlinarith only [hA, mul_le_mul_of_nonneg_left (le_of_not_ge hfar) hL]

end Mazya
