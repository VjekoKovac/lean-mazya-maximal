module

public import Mazya.LittlewoodPaley
import Mazya.KernelScaling
import Mathlib.Tactic

/-! # Cancellation against Lipschitz functions

This is the first estimate used on the modulated cutoff functions in the
proof of the uniform Besov bound for the lacunary inputs. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped FourierTransform NNReal

namespace Mazya

variable {n : ℕ} {φ : ℝ → ℝ}

/-- The high-frequency kernel has a finite absolute first moment. -/
theorem bandKernel_firstMoment_integrable (hφ : IsCutoff φ) (k : ℕ) :
    Integrable (fun y : Domain n => ‖y‖ * ‖(𝓕⁻ (bandSymbol φ k)) y‖) := by
  obtain ⟨h, hh⟩ := bandKernel_schwartz (n := n) hφ k
  rw [← hh]
  simpa using h.integrable_pow_mul volume 1

/-- The estimate for a Lipschitz representative uses `h` only through its
cancellation and its first absolute moment. -/
theorem integral_mul_meanZero_le {h g : Domain n → ℂ} {L : ℝ≥0}
    (hL : LipschitzWith L g) (hh : Integrable h) (hh₀ : ∫ y, h y = 0)
    (h₁ : Integrable (fun y => ‖y‖ * ‖h y‖)) (x : Domain n) :
    ‖∫ y, g (x-y) * h y‖ ≤ L * ∫ y, ‖y‖ * ‖h y‖ := by
  let d (y : Domain n) := (g (x-y) - g x) * h y
  have bound (y : Domain n) : ‖d y‖ ≤ (L : ℝ) * (‖y‖ * ‖h y‖) := by
    dsimp only [d]
    rw [← mul_assoc, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [dist_eq_norm] using hL.dist_le_mul (x-y) x
  have hint : Integrable d := by
    apply (h₁.const_mul (L : ℝ)).mono' _ (Eventually.of_forall bound)
    exact ((hL.continuous.comp (continuous_const.sub continuous_id)).sub
      continuous_const).aestronglyMeasurable.mul hh.aestronglyMeasurable
  have heq : (∫ y, g (x-y) * h y) = ∫ y, d y := by
    calc
      _ = ∫ y, d y + g x * h y := integral_congr_ae
        (Eventually.of_forall fun y => by dsimp [d]; ring)
      _ = _ := by rw [integral_add hint (hh.const_mul _), integral_const_mul, hh₀, mul_zero, add_zero]
  rw [heq, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (h₁.const_mul _) (Eventually.of_forall bound)

/-- The first-moment estimate applied to the paper's actual band projection.
The Lipschitz function `g` may be any representative of the L² class `f`. -/
theorem bandProjection_le_lipschitz_moment (hφ : IsCutoff φ) (k : ℕ) (f : L2 n)
    {g : Domain n → ℂ} (hfg : f =ᵐ[volume] g) {L : ℝ≥0} (hL : LipschitzWith L g)
    (x : Domain n) :
    ‖projection (bandSymbol φ k) f x‖ ≤ L * ∫ y : Domain n, ‖y‖ * ‖(𝓕⁻ (bandSymbol φ k)) y‖ := by
  have hcomp := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.tendsto_ae hfg
  have hconv : projection (bandSymbol φ k) f x = ∫ y, g (x-y) * (𝓕⁻ (bandSymbol φ k)) y := by
    apply integral_congr_ae
    filter_upwards [hcomp] with y hy
    rw [show f (x-y) = g (x-y) from hy]
  rw [hconv]
  apply integral_mul_meanZero_le hL (bandKernel_integrable hφ k) (bandKernel_integral hφ k)
    (bandKernel_firstMoment_integrable hφ k)

/-- The absolute first moment is exactly the base moment divided by `2^k`.
Here `k = j-1`, where `j` is the paper's high-frequency index. -/
theorem bandKernel_firstMoment (φ : ℝ → ℝ) (k : ℕ) :
    (∫ y : Domain n, ‖y‖ * ‖(𝓕⁻ (bandSymbol φ k)) y‖) =
      (2 ^ k : ℝ)⁻¹ * ∫ y : Domain n, ‖y‖ * ‖(𝓕⁻ (bandSymbol φ 0)) y‖ := by
  let R : ℝ := 2 ^ k
  let M (y : Domain n) := ‖y‖ * ‖(𝓕⁻ (bandSymbol φ 0)) y‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hp (y : Domain n) : ‖y‖ * ‖(𝓕⁻ (bandSymbol φ k)) y‖ =
      (R⁻¹ * R^n) * M (R • y) := by
    rw [bandKernel_rescale φ k]
    change ‖y‖ * ‖R^n • (𝓕⁻ (bandSymbol φ 0)) (R • y)‖ = _
    simp only [M, norm_smul, Real.norm_eq_abs, abs_of_pos hR, abs_of_pos (pow_pos hR n)]
    field_simp
  simp_rw [hp]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume M R (hR := hR.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  change (R⁻¹ * R^n) * ((R^n)⁻¹ * _) = R⁻¹ * _
  field_simp
  rfl

/-- The constant for the Lipschitz estimate depends only on the first band,
the cutoff and the dimension. -/
theorem bandProjection_le_lipschitz (hφ : IsCutoff φ) (k : ℕ) (f : L2 n)
    {g : Domain n → ℂ} (hfg : f =ᵐ[volume] g) {L : ℝ≥0} (hL : LipschitzWith L g)
    (x : Domain n) :
    ‖projection (bandSymbol φ k) f x‖ ≤
      (L : ℝ) * ((2 ^ k : ℝ)⁻¹ * ∫ y : Domain n, ‖y‖ * ‖(𝓕⁻ (bandSymbol φ 0)) y‖) := by
  rw [← bandKernel_firstMoment]
  exact bandProjection_le_lipschitz_moment hφ k f hfg hL x

end Mazya
