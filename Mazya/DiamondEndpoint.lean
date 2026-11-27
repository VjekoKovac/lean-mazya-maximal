module
public import Mazya.BandEndpoint
public import Mazya.DiamondEval
public import Mazya.Reconstruction
import Mathlib.Tactic

/-! # Summation of the band estimates for the centered diamond maximal operator

For each center and radius the signum average is a bounded linear evaluation on
L². Apply it to the finite Littlewood–Paley sums and take their L² limit.
-/
@[expose] public noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Mazya

theorem diamond_endpoint {n : ℕ} (hn : 0 < n) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    ∃ D : ℝ≥0, ∀ f ∈ B φ, ∀ x, diamond (n := n) f x ≤ D * besovNorm φ f := by
  obtain ⟨C,hC⟩ := bandAverage_estimate hn hφ
  refine ⟨1 + C * 4, ?_⟩
  intro f hf x
  apply iSup_le
  intro r
  have hr : 0 < r.val := r.property
  let W (k : ℕ) : ℝ := min (2^k * r.val) (2^k * r.val)⁻¹
  have hW (k : ℕ) : 0 ≤ W k := le_min (by positivity) (by positivity)
  obtain ⟨hs,hw⟩ := dyadic_cancellation_sum r.property
  have hsum (m : ℕ) : (∑ k ∈ range m, ENNReal.ofReal (W k)) ≤ 4 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hW k)]
    exact (ENNReal.ofReal_le_ofReal ((hs.sum_le_tsum _ (fun k _ ↦ hW k)).trans hw)).trans_eq
      (by norm_num)
  let V := diamondEval x r.val
  have hband (k : ℕ) : ‖V (multiplier (bandPass hφ k) f)‖ₑ ≤
      C * ENNReal.ofReal (W k) * besovNorm φ f := by
    have hae := multiplier_ae_projection (bandPass hφ k) f
    rw [bandPass_coe] at hae
    have he : V (multiplier (bandPass hφ k) f) =
        diamondAverage (projection (bandSymbol φ k) f) x r.val := by
      rw [show V = diamondEval x r.val from rfl, diamondEval_apply]
      apply average_congr
      filter_upwards [ae_restrict_of_ae (s := Metric.ball x r.val) hae] with y hy
      rw [hy]
    rw [he]
    exact hC k f hf x r.property
  have hlo := diamondEval_low_le φ (lowPass hφ 0) (lowPass_zero_coe hφ) f x r.property
  have hu (m : ℕ) : ‖V (multiplier (lowPass hφ m) f)‖ₑ ≤
      (↑(1 + C*4 : ℝ≥0) : ℝ≥0∞) * besovNorm φ f := by
    rw [multiplier_partial, map_add, map_sum]
    calc
      _ ≤ besovNorm φ f + ∑ k ∈ range m, ‖V (multiplier (bandPass hφ k) f)‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add hlo (eNorm_sum_le _ _))
      _ ≤ besovNorm φ f + ∑ k ∈ range m, C * ENNReal.ofReal (W k) * besovNorm φ f :=
        add_le_add_right (sum_le_sum (fun k _ ↦ hband k)) _
      _ = besovNorm φ f + (C * ∑ k ∈ range m, ENNReal.ofReal (W k)) * besovNorm φ f := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ besovNorm φ f + ((C : ℝ≥0∞) * 4) * besovNorm φ f := by gcongr; exact hsum m
      _ = _ := by push_cast; rw [add_mul, one_mul]
  change ‖diamondAverage f x r.val‖ₑ ≤ _
  rw [← diamondEval_apply]
  have ht : Tendsto (fun m : ℕ ↦ ‖V (multiplier (lowPass hφ m) f)‖ₑ) atTop (𝓝 ‖V f‖ₑ) :=
    ((V.continuous.tendsto f).comp (lowPass_tendsto hφ f)).eNorm
  exact le_of_tendsto ht (.of_forall hu)

end Mazya
