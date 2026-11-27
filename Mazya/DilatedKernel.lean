module
public import Mazya.KernelEstimate
public import Mazya.SignumTranslation
public import Mazya.Negative
import Mathlib.Tactic

/-! # Scaling and normalization of the centered convolution kernel -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Mazya
variable {n : ℕ}

def signumConvolution (r : ℝ) (h : Domain n → ℂ) (x : Domain n) :
    EuclideanSpace ℂ (Fin n) := diamondAverage (fun y => h (x-y)) 0 r

theorem direction_smul_pos {R : ℝ} (hR : 0 < R) (y : Domain n) :
    direction (R • y) = direction y := by
  ext i
  simp [direction, norm_smul, Real.norm_of_nonneg hR.le, mul_div_mul_left _ _ hR.ne']

/-- Positive dilation changes radius, while the normalization of the average absorbs
the Jacobian. The factor in front is the mass normalization of the input kernel. -/
theorem signumConvolution_rescale (r : ℝ) (h : Domain n → ℂ) {R : ℝ} (hR : 0 < R)
    (x : Domain n) :
    signumConvolution r (fun y => R^n • h (R • y)) x =
      R^n • signumConvolution (R*r) h (R • x) := by
  let F (y : Domain n) := h (R • x - y) • direction y
  change (⨍ y in Metric.ball (0 : Domain n) r, (R^n • h (R • (x-y))) • direction (y-0)) = _
  have he (y : Domain n) : (R^n • h (R • (x-y))) • direction (y-0) = R^n • F (R • y) := by
    simp only [F, smul_sub, sub_zero, direction_smul_pos hR]
    exact smul_assoc _ _ _
  simp_rw [he]
  simp only [setAverage_eq', integral_smul]
  rw [← setAverage_eq' volume (fun y => F (R • y)) (Metric.ball 0 r)]
  rw [ballAverage_dilate _ hR, smul_zero]
  simp [signumConvolution, diamondAverage, F]

theorem lintegral_comp_dilate (f : Domain n → ℝ≥0∞) {R : ℝ} (hR : 0 < R) :
    (∫⁻ x, f (R • x)) = ENNReal.ofReal ((R^n)⁻¹) * ∫⁻ x, f x := by
  let e := (Homeomorph.smul (Units.mk0 R hR.ne') : Domain n ≃ₜ Domain n).toMeasurableEquiv
  change (∫⁻ x, f (e x)) = _
  rw [← lintegral_map_equiv f e]
  change (∫⁻ x, f x ∂Measure.map (fun y : Domain n => R • y) volume) = _
  rw [Measure.map_addHaar_smul _ hR.ne', finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hR _)), lintegral_smul_measure, smul_eq_mul]

/-- The two parameters (radius and input frequency) enter the L¹ mass only through
their product. This equality holds without a measurability restriction. -/
theorem signumConvolution_mass_rescale (r : ℝ) (h : Domain n → ℂ) {R : ℝ} (hR : 0 < R) :
    (∫⁻ x, ‖signumConvolution r (fun y => R^n • h (R • y)) x‖ₑ) =
      ∫⁻ x, ‖signumConvolution (R*r) h x‖ₑ := by
  simp_rw [signumConvolution_rescale r h hR, eNorm_smul]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [lintegral_comp_dilate (fun x => ‖signumConvolution (R*r) h x‖ₑ) hR]
  rw [← mul_assoc, ← ofReal_norm, Real.norm_of_nonneg (pow_nonneg hR.le _),
    ← ENNReal.ofReal_mul (pow_nonneg hR.le _), mul_inv_cancel₀ (pow_pos hR _).ne']
  simp

/-- At radius one the centered vector average is convolution with the explicit
truncated signum, divided by the volume of the Euclidean unit ball. -/
theorem signumConvolution_one (h : Domain n → ℂ) (x : Domain n) :
    signumConvolution 1 h x = (volume.real (Metric.ball (0 : Domain n) 1))⁻¹ •
      ∫ y, h y • unitSignum (x-y) := by
  rw [signumConvolution, diamondAverage, setAverage_eq]
  congr 1
  rw [← integral_indicator measurableSet_ball]
  have hme := (volume.measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding (fun z => h z • unitSignum (x-z))
  rw [← hme]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ Metric.ball (0 : Domain n) 1 <;>
    simp [hy, unitSignum]

end Mazya
