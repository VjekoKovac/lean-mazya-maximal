module

public import Mazya.Positive
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Translation estimates for the truncated signum

The singularity at zero and the jump at the unit sphere are treated separately.
The annular volume estimate follows from the exact Haar volume of balls and
the difference-of-powers inequality.
-/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Mazya

variable {n : ℕ}

private def complexify (v : Domain n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => (↑(v i) : ℂ))

private lemma norm_complexify_sub (u v : Domain n) :
    ‖complexify u - complexify v‖ = ‖u-v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, complexify,
    ← Complex.ofReal_sub, Complex.norm_real]

private lemma norm_smul_direction (v : Domain n) : ‖v‖ • direction v = complexify v := by
  by_cases h : v = 0
  · subst v
    ext i
    simp [complexify, direction]
  · ext i
    simp [complexify, direction, Complex.real_smul, ← Complex.ofReal_mul,
      norm_ne_zero_iff.mpr h, div_eq_mul_inv, mul_left_comm]

/-- Quantitative continuity of the direction away from its singularity. -/
theorem direction_sub_mul_norm (u v : Domain n) :
    ‖u‖ * ‖direction v - direction u‖ ≤ 2 * ‖v-u‖ := by
  rw [← Real.norm_of_nonneg (norm_nonneg u), ← norm_smul, smul_sub]
  rw [norm_smul_direction]
  have he : ‖u‖ • direction v - complexify u =
      (‖u‖ - ‖v‖) • direction v + (complexify v - complexify u) := by
    rw [sub_smul, norm_smul_direction]; abel
  rw [he]
  calc
    _ ≤ ‖(‖u‖ - ‖v‖) • direction v‖ + ‖complexify v - complexify u‖ := norm_add_le _ _
    _ = |‖u‖ - ‖v‖| * ‖direction v‖ + ‖v-u‖ := by rw [norm_smul, Real.norm_eq_abs, norm_complexify_sub]
    _ ≤ |‖u‖ - ‖v‖| + ‖v-u‖ := by gcongr; exact mul_le_of_le_one_right (abs_nonneg _) (norm_direction_le_one _)
    _ ≤ 2 * ‖v-u‖ := by linarith [abs_norm_sub_norm_le v u, abs_sub_comm ‖v‖ ‖u‖]

/-- Unnormalized truncation inside the unit ball, equal a.e. to the paper's truncation
up to its constant factor. -/
def unitSignum (v : Domain n) : EuclideanSpace ℂ (Fin n) :=
  (Metric.ball (0 : Domain n) 1).indicator direction v

theorem measurable_unitSignum : Measurable (@unitSignum n) :=
  measurable_direction.indicator measurableSet_ball

theorem norm_unitSignum_le_one (v : Domain n) : ‖unitSignum v‖ ≤ 1 := by
  by_cases hv : v ∈ Metric.ball (0 : Domain n) 1
  · simpa [unitSignum, hv] using norm_direction_le_one v
  · simp [unitSignum, hv]

end Mazya
