module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! The oddness argument from the proof of the lower bound for the sharp
maximal function in Section 3 of Kovač's paper. -/

public section

namespace Mazya

/-- On a full period of an odd real function, subtracting any constant cannot
improve its integral absolute deviation from zero. The period may start anywhere. -/
theorem odd_periodic_deviation (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f 1) (ho : ∀ x, f (-x) = -f x) (a t : ℝ) :
    (∫ x in (0 : ℝ)..1, |f x|) ≤ ∫ x in t..t + 1, |f x - a| := by
  let g (x : ℝ) := |f x - a|
  have hg : Continuous g := (hf.sub continuous_const).abs
  have hgp : Function.Periodic g 1 := fun x => by simp only [g, hp x]
  have hreflect : (∫ x in (0 : ℝ)..1, g (-x)) = ∫ x in (0 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_neg]
    simpa using hgp.intervalIntegral_add_eq (-1) 0
  have hpoint (x : ℝ) : 2 * |f x| ≤ g x + g (-x) := by
    have h := norm_sub_le (f x - a) (-f x - a)
    rw [show (f x - a) - (-f x - a) = 2 * f x by ring] at h
    simpa only [g, ho, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using h
  have h := intervalIntegral.integral_mono (μ := MeasureTheory.volume)
    (by norm_num : (0 : ℝ) ≤ 1)
    (continuous_const.mul hf.abs |>.intervalIntegrable ..)
    ((hg.add (hg.comp continuous_neg)).intervalIntegrable ..) hpoint
  change (∫ x in (0 : ℝ)..1, 2 * |f x|) ≤ ∫ x in (0 : ℝ)..1, g x + g (-x) at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (f := g) (g := fun x => g (-x))
    (hg.intervalIntegrable ..) ((hg.comp continuous_neg).intervalIntegrable ..), hreflect] at h
  have ht := hgp.intervalIntegral_add_eq t 0
  simp only [zero_add] at ht
  change _ ≤ ∫ x in t..t + 1, g x
  rw [ht]
  linarith

end Mazya
