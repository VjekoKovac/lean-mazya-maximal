module

public import Mazya.Embedding
public import Mazya.DiamondL2
import Mathlib.Tactic

/-! # Combining the endpoint and L² estimates

The endpoint controls the Besov summand by the L∞ embedding.
The independent L² estimate controls the remaining summand. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Mazya
variable {n : ℕ} {φ : ℝ → ℝ}

theorem boundedOnB_diamond_of_endpoint (hn : 0 < n) (hφ : IsCutoff φ)
    (h : ∃ D : ℝ≥0, ∀ f ∈ @B n φ, ∀ x, diamond f x ≤ D * besovNorm φ f) :
    BoundedOnB φ (@diamond n) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := besov_embedding_constant (n := n) hφ
  let C := max (E * D) (diamondL2Constant n)
  refine ⟨C, fun f hf => ?_⟩
  obtain ⟨g, hg, h₂⟩ := diamond_l2_bound f
  have hB : besovNorm φ f ≠ ⊤ := (ENNReal.add_lt_top.mp hf).1.ne
  let M := D * (besovNorm φ f).toNNReal
  have hM : (M : ℝ≥0∞) = D * besovNorm φ f := by simp [M, ENNReal.coe_toNNReal hB]
  have hbound : ∀ᵐ x ∂volume, ‖g x‖ₑ ≤ (M : ℝ≥0∞) := by
    filter_upwards [hg] with x hx
    rw [hx.2, hM]
    exact (show ‖((diamond f x).toReal : ℂ)‖ₑ ≤ diamond f x by
      simpa [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg] using
        (ENNReal.ofReal_toReal_le (a := diamond f x))).trans (hD f hf x)
  have hbes := hE g M hbound
  rw [hM, ← mul_assoc] at hbes
  have hc : (E : ℝ≥0∞) * D ≤ (C : ℝ≥0∞) := by exact_mod_cast le_max_left (E*D) (diamondL2Constant n)
  have hc₂ : (diamondL2Constant n : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by
    exact_mod_cast le_max_right (E*D) (diamondL2Constant n)
  have htotal : bNorm φ g ≤ C * bNorm φ f := by
    rw [bNorm, bNorm, mul_add]
    exact add_le_add (hbes.trans (mul_le_mul_left hc _)) (h₂.trans (mul_le_mul_left hc₂ _))
  exact ⟨g, htotal.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf), hg, htotal⟩

end Mazya
