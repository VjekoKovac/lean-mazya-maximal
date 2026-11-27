module
public import Mazya

/-! # Theorem 1 of Kovač, arXiv:2605.17663v2 -/
public section
namespace Mazya

/-- The Maz'ya–Shaposhnikova maximal operator is bounded on the specified
inhomogeneous Besov–L² intersection, whereas the sharp maximal operator is unbounded. -/
theorem theorem_1 (n : ℕ) (hn : 0 < n) (φ : ℝ → ℝ) (hφ : IsCutoff φ) :
    BoundedOnB φ (@diamond n) ∧ ¬ BoundedOnB φ (@sharp n) := by
  refine ⟨boundedOnB_diamond_of_endpoint hn hφ (diamond_endpoint hn hφ), ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact sharp_unbounded hφ d

end Mazya
