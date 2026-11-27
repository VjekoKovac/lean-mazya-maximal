module
public import Mazya.BandConvolution
public import Mazya.AuxiliaryEstimates

/-! # The radius-uniform frequency band estimate in Proposition 3 -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Mazya

/-- Equation (2.13): the signum average of the k-th band gains the smaller of the
small-radius and large-radius factors, uniformly over all inputs and centers. -/
theorem bandAverage_estimate {n : ℕ} (hn : 0 < n) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    ∃ C : ℝ≥0, ∀ (k : ℕ) (f : L2 n), f ∈ B φ → ∀ (x : Domain n) {r : ℝ}, 0 < r →
      ‖diamondAverage (projection (bandSymbol φ k) f) x r‖ₑ ≤
        C * ENNReal.ofReal (min ((2:ℝ)^k*r) ((2:ℝ)^k*r)⁻¹) * besovNorm φ f := by
  obtain ⟨C, hC⟩ := aux_signum_bound hn hφ
  exact ⟨C, fun k f hf x r hr => (bandAverage_le_aux_mass hφ k f hf x r).trans
    (mul_le_mul_left (hC k hr) _)⟩

end Mazya
