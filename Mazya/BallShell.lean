module

public import Mazya.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic

/-! # First-order volume estimate for a unit spherical shell -/
@[expose] public noncomputable section

open MeasureTheory Metric
namespace Mazya
variable {n : ℕ}

/-- Haar scaling, after passing to real-valued volume. -/
theorem volumeReal_ball (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : Domain n) r) =
      r ^ n * volume.real (ball (0 : Domain n) 1) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [measureReal_def, Measure.addHaar_ball volume _ hr,
    ENNReal.toReal_ofReal (pow_nonneg hr n)]

/-- The boundary contribution after a translation of length `t ≤ 1`. -/
theorem unitShell_volume (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    volume.real (ball (0 : Domain n) (1+t) \ ball 0 (1-t)) ≤
      ((2 * n * 2 ^ (n-1)) * volume.real (ball (0 : Domain n) 1)) * t := by
  rw [measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball measure_ball_lt_top.ne,
    volumeReal_ball hn (r := 1+t) (by linarith), volumeReal_ball hn (r := 1-t) (by linarith), ← sub_mul]
  have h := abs_pow_sub_pow_le (1+t) (1-t) n
  rw [abs_of_nonneg (by linarith : 0 ≤ 1+t), abs_of_nonneg (by linarith : 0 ≤ 1-t),
    max_eq_left (by linarith), show 1+t-(1-t) = 2*t by ring,
    abs_of_nonneg (show 0 ≤ 2*t by positivity)] at h
  have hpow : (1+t)^n - (1-t)^n ≤ 2*t*n*2^(n-1) := by
    refine (le_abs_self _).trans (h.trans ?_)
    gcongr
    linarith
  calc
    _ ≤ (2*t*n*2^(n-1)) * volume.real (ball (0 : Domain n) 1) :=
      mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg
    _ = _ := by ring

/-- The radial singularity in the derivative of the signum vector is locally
integrable in dimension at least two. -/
theorem integrableOn_inv_norm_unit (hn : 1 < n) :
    IntegrableOn (fun x : Domain n => ‖x‖⁻¹) (ball 0 1) volume := by
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simpa using hn.le)
  · simpa [finrank_euclideanSpace_fin] using (show (1 : ℝ) < n by exact_mod_cast hn)
  · apply Filter.Eventually.of_forall
    intro x
    simp [Real.rpow_neg_one]
  · exact continuous_norm.measurable.inv.aestronglyMeasurable

end Mazya
