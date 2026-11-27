module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Two separately checkable estimates used on opposite sides of Theorem 1.
The integral uses Lebesgue measure. The sine frequencies run from 2 through
2^N, with N terms; the other estimate sums over all nonnegative integers. -/

public section
open scoped BigOperators

namespace Mazya

theorem lacunary_unit_interval (N : ℕ) (a t : ℝ) :
    Real.sqrt N / 16 ≤ ∫ x in t..t + 1,
      |(∑ k ∈ Finset.range N, Real.sin (2 * Real.pi * 2 ^ (k + 1) * x)) - a| := by
  sorry

theorem dyadic_radius_sum (r : ℝ) (hr : 0 < r) :
    Summable (fun j : ℕ => min (2 ^ j * r) (2 ^ j * r)⁻¹) ∧
      (∑' j : ℕ, min (2 ^ j * r) (2 ^ j * r)⁻¹) ≤ 4 := by
  sorry

end Mazya
