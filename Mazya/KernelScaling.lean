module

public import Mazya.Definitions
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Dyadic rescaling of the Littlewood–Paley kernels

The change of variables in the inverse Fourier integral shows that all high
bands have the same kernel L¹ norm. This uses the volume normalization of the
Fourier transform and the actual multipliers in the introduction.
-/
@[expose] public section
noncomputable section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ENNReal
namespace Mazya

variable {n : ℕ}

theorem fourierInv_rescale (a : Domain n → ℂ) {R : ℝ} (hR : 0 < R) (x : Domain n) :
    (𝓕⁻ (fun ξ : Domain n ↦ a (R⁻¹ • ξ))) x = R ^ n • (𝓕⁻ a) (R • x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g : Domain n → ℂ := fun ξ ↦ 𝐞 ⟪ξ, R • x⟫ • a ξ
  have h (v : Domain n) : 𝐞 ⟪v, x⟫ • a (R⁻¹ • v) = g (R⁻¹ • v) := by
    dsimp only [g]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ hR.ne', one_mul]
  simp_rw [h]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g hR.le, finrank_euclideanSpace_fin]

theorem bandKernel_rescale (φ : ℝ → ℝ) (k : ℕ) (x : Domain n) :
    (𝓕⁻ (@bandSymbol n φ k)) x =
      ((2 : ℝ) ^ k) ^ n • (𝓕⁻ (@bandSymbol n φ 0)) ((2 : ℝ) ^ k • x) := by
  convert fourierInv_rescale (@bandSymbol n φ 0) (R := (2 : ℝ)^k) (by positivity) x using 2
  ext ξ
  unfold bandSymbol
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  congr 2 <;> congr 1 <;> simp [pow_succ, div_eq_inv_mul] <;> ring

/-- Equality of the kernel L¹ masses across every high-frequency band. -/
theorem bandKernel_mass (φ : ℝ → ℝ) (k : ℕ) :
    (∫ x : Domain n, ‖(𝓕⁻ (@bandSymbol n φ k)) x‖) =
      ∫ x : Domain n, ‖(𝓕⁻ (@bandSymbol n φ 0)) x‖ := by
  simp_rw [bandKernel_rescale φ k, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < ((2:ℝ)^k)^n by positivity)]
  let H : Domain n → ℝ := fun x ↦ ‖(𝓕⁻ (@bandSymbol n φ 0) : Domain n → ℂ) x‖
  rw [integral_const_mul]
  change ((2:ℝ)^k)^n * (∫ x : Domain n, H ((2:ℝ)^k • x)) = ∫ x, H x
  rw [Measure.integral_comp_smul_of_nonneg volume H ((2:ℝ)^k) (hR := by positivity),
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

end Mazya
