module

public import Mazya.BesovDilation
public import Mazya.Multipliers
public import Mazya.Embedding
public import Mathlib.Tactic

/-! # The positive-dilation estimate in Section 3

For the blocks moved below the lowest index, multiply the new symbol by
φ(|ξ|/2). This multiplication preserves the symbol. Its input projection
is just the sum of the original low block and the first band. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped SchwartzMap ENNReal NNReal FourierTransform
namespace Mazya
variable {n : ℕ}

/-- Positive homothety acting on the L² classes underlying B. -/
def dilateL2 (f : L2 n) (R : ℝ) (hR : 0 < R) : L2 n := by
  let u := fun x ↦ f (R • x)
  have h : MemLp u 2 volume := by
    change eLpNorm (fun x ↦ f (R • x)) 2 volume < ⊤
    rw [eLpNorm_two_dilate _ hR]
    exact ENNReal.mul_lt_top (by finiteness) (Lp.memLp f)
  exact h.toLp u

theorem dilateL2_ae (f : L2 n) {R : ℝ} (hR : 0 < R) :
    (dilateL2 f R hR : Domain n → ℂ) =ᵐ[volume] fun x ↦ f (R • x) := by
  unfold dilateL2
  apply MemLp.coeFn_toLp

theorem norm_dilateL2 (f : L2 n) {R : ℝ} (hR : 0 < R) :
    ‖dilateL2 f R hR‖ = (Real.sqrt (R ^ n))⁻¹ * ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (dilateL2_ae f hR), eLpNorm_two_dilate _ hR,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_inv, ← Lp.norm_def]

private theorem multiplier_absorb (a b : 𝓢(Domain n, ℂ)) (h : ∀ ξ, a ξ * b ξ = a ξ)
    (f : L2 n) : multiplier a (multiplier b f) = multiplier a f := by
  apply (Lp.fourierTransformₗᵢ (Domain n) ℂ).injective
  apply Lp.ext
  filter_upwards [fourier_multiplier_ae a (multiplier b f), fourier_multiplier_ae b f,
    fourier_multiplier_ae a f] with ξ h₁ h₂ h₃
  change (𝓕 (multiplier a (multiplier b f)) : L2 n) ξ = (𝓕 (multiplier a f) : L2 n) ξ
  rw [h₁, h₂, h₃, ← mul_assoc, h]

private theorem projection_absorb_estimate (a b : 𝓢(Domain n, ℂ)) (h : ∀ ξ, a ξ * b ξ = a ξ)
    (f : L2 n) {M : ℝ≥0∞} (hM : M ≠ ∞) (hb : eLpNorm (projection b f) ∞ volume ≤ M) :
    eLpNorm (projection a f) ∞ volume ≤
      ENNReal.ofReal (∫ y, ‖(𝓕⁻ (a : Domain n → ℂ)) y‖) * M := by
  have hproj : projection a f =ᵐ[volume] projection a (multiplier b f) := by
    apply (multiplier_ae_projection a f).symm.trans
    rw [← multiplier_absorb a b h f]
    exact multiplier_ae_projection a _
  rcases hK : (𝓕⁻ a : 𝓢(Domain n, ℂ)) with K
  have hK' : (K : Domain n → ℂ) = 𝓕⁻ (a : Domain n → ℂ) := by
    rw [← hK, SchwartzMap.fourierInv_coe]
  rw [eLpNorm_congr_ae hproj, eLpNorm_exponent_top
    (projection_measurable _ _ (hK' ▸ K.continuous.measurable)).aestronglyMeasurable]
  have hbt : eLpNormEssSup (multiplier b f) volume ≤ M := by
    rw [← eLpNorm_exponent_top (Lp.memLp (multiplier b f)).aestronglyMeasurable,
      eLpNorm_congr_ae (multiplier_ae_projection b f)]
    exact hb
  have hpoint : ∀ᵐ y ∂volume, ‖multiplier b f y‖ ≤ M.toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (multiplier b f) volume] with y hy
    simpa using ENNReal.toReal_mono hM (hy.trans hbt)
  have hpt := projection_le_mass (a : Domain n → ℂ) (multiplier b f) hpoint (hK' ▸ K.integrable)
  have hnorm := eLpNormEssSup_le_of_ae_bound (μ := volume) (.of_forall hpt)
  simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM, mul_comm M]
    using hnorm

private theorem kernel_mass_rescale (a : Domain n → ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ x, ‖(𝓕⁻ (fun ξ : Domain n ↦ a (R⁻¹ • ξ))) x‖) = ∫ x, ‖(𝓕⁻ a) x‖ := by
  simp_rw [fourierInv_rescale a hR, norm_smul, Real.norm_of_nonneg (pow_nonneg hR.le _)]
  rw [integral_const_mul]
  let F := fun y ↦ ‖(𝓕⁻ a) y‖
  change R^n * (∫ x, F (R • x)) = ∫ x, F x
  rw [Measure.integral_comp_smul_of_nonneg volume F R (hR := hR.le), finrank_euclideanSpace_fin,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]

/-- Fixed finite constant for all expanding dyadic dilations. -/
def expansionConstant (φ : ℝ → ℝ) (n : ℕ) : ℝ≥0 :=
  (∫ y : Domain n, ‖(𝓕⁻ (@lowSymbol n φ)) y‖).toNNReal +
  (∫ y : Domain n, ‖(𝓕⁻ (@bandSymbol n φ 0)) y‖).toNNReal + 1

/-- The expanding half of the paper's Besov dilation lemma. -/
theorem besovNorm_dilate_up {φ : ℝ → ℝ} (hφ : IsCutoff φ) (m : ℕ) (f : L2 n)
    (hf : besovNorm φ f < ∞) :
    besovNorm φ (dilateL2 f (2^m) (by positivity)) ≤
      (expansionConstant φ n : ℝ≥0∞) * besovNorm φ f := by
  let R : ℝ := 2^m
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  let g := dilateL2 f R hR
  let M := besovNorm φ f
  let Lmass := ENNReal.ofReal (∫ y : Domain n, ‖(𝓕⁻ (@lowSymbol n φ)) y‖)
  let Hmass := ENNReal.ofReal (∫ y : Domain n, ‖(𝓕⁻ (@bandSymbol n φ 0)) y‖)
  obtain ⟨b,hb⟩ := scaledSymbol_schwartz (n := n) hφ (a := (2:ℝ)^1) (by positivity)
  have hbNorm : eLpNorm (projection b f) ∞ volume ≤ M := by
    have hid : projection b f = projection (lowSymbol φ) f + projection (bandSymbol φ 0) f := by
      funext x
      rw [hb, projection_low_telescoping hφ]
      simp
    rw [hid]
    apply (eLpNorm_add_le (by simp)).trans
    exact add_le_add_right (le_iSup (fun i ↦ eLpNorm (projection (bandSymbol φ i) f) ∞ volume) 0) _
  have hform (s : Domain n → ℂ) :
      eLpNorm (projection s g) ∞ volume = eLpNorm (projection (fun ξ ↦ s (R • ξ)) f) ∞ volume := by
    have hpt (x : Domain n) := projection_rescale s f g (R:=R⁻¹) (inv_pos.mpr hR)
      (by simpa only [inv_inv] using dilateL2_ae f hR) x
    simp only [inv_inv] at hpt
    simp_rw [show projection s g = fun x ↦ projection (fun ξ ↦ s (R • ξ)) f (R • x) from funext hpt]
    exact eLpNorm_top_dilate _ hR
  have hsmall (s : Domain n → ℂ) (a : 𝓢(Domain n, ℂ)) (ha : (a : Domain n → ℂ) = s)
      (hs : ∀ ξ : Domain n, 2 < ‖ξ‖ → s (R • ξ) = 0) :
      eLpNorm (projection s g) ∞ volume ≤ ENNReal.ofReal (∫ y, ‖(𝓕⁻ s) y‖) * M := by
    let e : Domain n ≃L[ℝ] Domain n := ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne')
    let a' := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e a
    have ha' : (a' : Domain n → ℂ) = fun ξ ↦ s (R • ξ) := by
      funext ξ
      exact congrFun ha (R • ξ)
    have hid (ξ : Domain n) : a' ξ * b ξ = a' ξ := by
      rw [congrFun ha' ξ, congrFun hb ξ]
      by_cases hξ : ‖ξ‖ ≤ 2
      · rw [hφ.one _ (by simpa using (div_le_one (by norm_num : 0 < (2:ℝ))).mpr hξ)]
        simp
      · simp [hs ξ (lt_of_not_ge hξ)]
    have hbound := projection_absorb_estimate a' b hid f hf.ne hbNorm
    rw [ha'] at hbound
    rw [hform]
    convert hbound using 2
    have hmass := kernel_mass_rescale s (R := R⁻¹) (inv_pos.mpr hR)
    simpa only [inv_inv] using congrArg ENNReal.ofReal hmass.symm
  have hlo : eLpNorm (projection (lowSymbol φ) g) ∞ volume ≤ Lmass * M := by
    obtain ⟨a,ha⟩ := lowSymbol_schwartz (n:=n) hφ
    refine hsmall _ a ha fun ξ hξ ↦ ?_
    have hξ' : (2:ℝ) ≤ R * ‖ξ‖ := hξ.le.trans (le_mul_of_one_le_left (norm_nonneg _) hR1)
    simp [lowSymbol, norm_smul, Real.norm_of_nonneg hR.le, hφ.zero _ hξ']
  have hhi (i : ℕ) : eLpNorm (projection (bandSymbol φ i) g) ∞ volume ≤ (Hmass+1)*M := by
    by_cases hi : i < m
    · obtain ⟨a,ha⟩ := bandSymbol_schwartz (n:=n) hφ i
      have hsm := hsmall (bandSymbol φ i) a ha (fun ξ hξ ↦ by
        have hI : (2:ℝ)^(i+1) ≤ R := pow_le_pow_right₀ (by norm_num) (by omega)
        have hI' : (2:ℝ)^i ≤ (2:ℝ)^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have ha : 2 ≤ R * ‖ξ‖ / 2^(i+1) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        have hb : 2 ≤ R * ‖ξ‖ / 2^i := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        simp [bandSymbol, norm_smul, Real.norm_of_nonneg hR.le, hφ.zero _ ha, hφ.zero _ hb])
      rw [bandKernel_mass] at hsm
      exact hsm.trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      have hid : (fun ξ : Domain n ↦ bandSymbol φ (m+k) (R • ξ)) = bandSymbol φ k := by
        funext ξ
        simp only [bandSymbol, norm_smul, Real.norm_of_nonneg hR.le, R, Nat.add_assoc, pow_add]
        congr 2 <;> field_simp
      rw [hform, hid]
      have hBand : eLpNorm (projection (bandSymbol φ k) f) ∞ volume ≤ M :=
        (le_iSup (fun j ↦ eLpNorm (projection (bandSymbol φ j) f) ∞ volume) k).trans le_add_self
      exact hBand.trans (le_mul_of_one_le_left zero_le le_add_self)
  change eLpNorm (projection (lowSymbol φ) g) ∞ volume +
    (⨆ i, eLpNorm (projection (bandSymbol φ i) g) ∞ volume) ≤ _
  convert add_le_add hlo (iSup_le hhi) using 1
  simp [expansionConstant, Lmass, Hmass, M, add_mul]
  ac_rfl

end Mazya
