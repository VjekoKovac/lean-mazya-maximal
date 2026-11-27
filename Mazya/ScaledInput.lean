module
public import Mazya.BesovExpansion
public import Mazya.TestBesov

/-! # Uniform input bounds on the subsequence N = 4ᵏ

For this subsequence the paper's choice m = ⌊log₂ N⌋ is exactly 2k. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal
namespace Mazya

theorem scaled_test_uniform {φ : ℝ → ℝ} (hφ : IsCutoff φ) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ k : ℕ, ∃ f : L2 (n+1), f ∈ B φ ∧ bNorm φ f ≤ C ∧
      ((f : Domain (n+1) → ℂ) =ᵐ[volume] fun x ↦ testFunction n (4^k) (((2:ℝ)^(2*k)) • x)) := by
  obtain ⟨A,hA⟩ := testFunction_besov_uniform hφ n
  let S : ℝ := Real.sqrt (3 * volume.real (Metric.closedBall (0 : Domain n) 3))
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  let S' : ℝ≥0 := ⟨S, hs⟩
  refine ⟨expansionConstant φ (n+1) * A + S', fun k ↦ ?_⟩
  let R : ℝ := 2^(2*k)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  let u := testFunction n (4^k)
  let f := dilateL2 (u.toLp 2 volume) R hR
  have hN : ((4^k : ℕ):ℝ) = R := by
    dsimp [R]
    rw [pow_mul, Nat.cast_pow]
    norm_num
  have hU := testFunction_l2 n (4^k)
  change ‖u.toLp 2 volume‖ ≤ S * Real.sqrt ((4^k : ℕ):ℝ) at hU
  rw [hN] at hU
  have hpow : R ≤ R^(n+1) := by simpa using pow_le_pow_right₀ hR1 (show 1 ≤ n+1 by omega)
  have hL : ‖f‖ ≤ S := by
    rw [show f = dilateL2 (u.toLp 2 volume) R hR from rfl, norm_dilateL2]
    rw [← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos.2 (pow_pos hR _))]
    exact hU.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpow) hs)
  have hBes : besovNorm φ f ≤ (expansionConstant φ (n+1) : ℝ≥0∞) * A := by
    apply (besovNorm_dilate_up hφ (2*k) (u.toLp 2 volume) ((hA _).trans_lt ENNReal.coe_lt_top)).trans
    exact mul_le_mul_of_nonneg_left (hA _) zero_le
  have hfull : bNorm φ f ≤ ((expansionConstant φ (n+1) * A + S' : ℝ≥0):ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_mul]
    apply add_le_add hBes
    have he : ENNReal.ofReal (S' : ℝ) = (S' : ℝ≥0∞) := by simp
    rw [← he, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hL
  refine ⟨f, hfull.trans_lt ENNReal.coe_lt_top, hfull, (dilateL2_ae _ hR).trans ?_⟩
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure (Domain (n+1))) hR.ne').ae
    (u.coeFn_toLp 2 volume)

end Mazya
