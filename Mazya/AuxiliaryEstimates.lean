module
public import Mazya.AuxiliaryBand
public import Mazya.DilatedKernel
public import Mazya.SignumBV
import Mathlib.Tactic

/-! # The two-sided scale bound of Lemma 2 for the signum kernel

The proof uses the smooth kernel's derivative at small scales and its
cancellation against the translated signum at large scales. -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal FourierTransform SchwartzMap
namespace Mazya
variable {n : ℕ}

private theorem mass_moment_dilate (h : Domain n → ℂ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ y : Domain n, ‖t^n • h (t • y)‖ₑ * ‖y‖ₑ) =
      ENNReal.ofReal (t⁻¹) * ∫⁻ y, ‖h y‖ₑ * ‖y‖ₑ := by
  let g (y : Domain n) := ‖h y‖ₑ * ‖y‖ₑ
  have he (y : Domain n) : ‖t^n • h (t • y)‖ₑ * ‖y‖ₑ =
      ENNReal.ofReal (t^n * t⁻¹) * g (t • y) := by
    simp only [g, eNorm_smul, ← ofReal_norm (t^n), ← ofReal_norm t,
      Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (pow_nonneg ht.le n)]
    calc
      _ = ENNReal.ofReal (t^n) * (‖h (t • y)‖ₑ * ‖y‖ₑ) := by ac_rfl
      _ = ENNReal.ofReal ((t^n * t⁻¹) * t) * (‖h (t • y)‖ₑ * ‖y‖ₑ) := by
        rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ac_rfl
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_comp_dilate g ht, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

private theorem mass_at_one {h : Domain n → ℂ} (hh : Integrable h) (hz : ∫ y, h y = 0)
    (C : ℝ≥0) (hC : ∀ y : Domain n, (∫⁻ x, ‖unitSignum (x-y)-unitSignum x‖ₑ) ≤ C * ‖y‖ₑ) :
    (∫⁻ x, ‖signumConvolution 1 h x‖ₑ) ≤
      (‖(volume.real (Metric.ball (0 : Domain n) 1))⁻¹‖ₑ * C) * ∫⁻ y, ‖h y‖ₑ * ‖y‖ₑ := by
  simp_rw [signumConvolution_one, eNorm_smul]
  rw [lintegral_const_mul' _ _ (by finiteness), mul_assoc]
  apply mul_le_mul_right
  refine (meanZero_convolution_L1 hh hz measurable_unitSignum norm_unitSignum_le_one).trans ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro y
  calc
    _ ≤ ‖h y‖ₑ * ((C : ℝ≥0∞) * ‖y‖ₑ) := mul_le_mul_right (hC y) _
    _ = _ := by ac_rfl

/-- Uniform two-sided bound on the L¹ mass of the convolutions of the signum
kernel with the auxiliary band kernels. Constants may depend on the cutoff
and dimension. The band index in the manuscript is `j = k + 1`. -/
theorem aux_signum_bound (hn : 0 < n) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    ∃ C : ℝ≥0, ∀ (k : ℕ) {r : ℝ}, 0 < r →
      (∫⁻ x : Domain n, ‖signumConvolution r (𝓕⁻ (auxSymbol φ k)) x‖ₑ) ≤
        C * ENNReal.ofReal (min ((2:ℝ)^k * r) (((2:ℝ)^k * r)⁻¹)) := by
  obtain ⟨h, he⟩ := auxKernel_schwartz (n := n) hφ 0
  obtain ⟨C, hC⟩ := signum_translation hn
  let A := ∫⁻ x, ‖fderiv ℝ h x‖ₑ
  let M := ∫⁻ x, ‖h x‖ₑ * ‖x‖ₑ
  let D := ‖(volume.real (Metric.ball (0 : Domain n) 1))⁻¹‖ₑ * C * M
  have hA : A ≠ ⊤ := by
    have hi : Integrable (fun x => ‖fderiv ℝ h x‖) := by
      simpa using h.integrable_pow_mul_iteratedFDeriv volume 0 1
    simpa [A] using hi.hasFiniteIntegral.ne
  have hM : M ≠ ⊤ := by
    have hi : Integrable (fun x => ‖h x‖ * ‖x‖) := by
      simpa [mul_comm] using h.integrable_pow_mul volume 1
    simpa [M, eNorm_mul, Real.eNorm_of_nonneg (norm_nonneg _)] using hi.hasFiniteIntegral.ne
  have hD : D ≠ ⊤ := by dsimp [D]; finiteness
  let E := max A D
  have hE : E ≠ ⊤ := by dsimp [E]; exact (max_lt hA.lt_top hD.lt_top).ne
  refine ⟨E.toNNReal, fun k r hr => ?_⟩
  rw [ENNReal.coe_toNNReal hE]
  let t : ℝ := (2:ℝ)^k*r
  have ht : 0 < t := by dsimp [t]; positivity
  have hK : (𝓕⁻ (@auxSymbol n φ k)) = fun y => ((2:ℝ)^k)^n • h (((2:ℝ)^k) • y) := by
    ext y
    rw [auxKernel_rescale, ← he]
  rw [hK, signumConvolution_mass_rescale r h (by positivity)]
  change (∫⁻ x, ‖signumConvolution t h x‖ₑ) ≤ E * ENNReal.ofReal (min t t⁻¹)
  rw [ENNReal.ofReal_min, mul_min]
  apply le_min
  · exact (signum_smooth_kernel_L1 (h.smooth (1 : ℕ∞)) ht).trans
      (mul_le_mul_left (le_max_left A D) _)
  · let hScaled := fun y : Domain n => t^n • h (t • y)
    have hi : Integrable hScaled := (h.integrable.comp_smul ht.ne').smul (t^n)
    have hz : ∫ y, hScaled y = 0 := by
      dsimp only [hScaled]
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume h t (hR := ht.le), he,
        auxKernel_meanZero hφ, smul_zero, smul_zero]
    have heq := signumConvolution_mass_rescale 1 h ht
    rw [mul_one] at heq
    rw [← heq]
    calc
      _ ≤ _ := mass_at_one hi hz C hC
      _ = D * ENNReal.ofReal t⁻¹ := by
        dsimp only [hScaled]
        rw [mass_moment_dilate h ht]
        dsimp only [D, M]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right A D) _

end Mazya
