module

public import Mazya.Positive
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Cancellation and the first moment

The low-`2^j r` half of the kernel estimate in Lemma 2 uses the fundamental
theorem of calculus on line segments and translation invariance of volume.
We use Lebesgue integrals with values in `ℝ≥0∞` so Tonelli applies before
one knows the left-hand side is finite.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mazya

variable {n : ℕ}

private theorem segment_difference {h : Domain n → ℂ} (hh : ContDiff ℝ 1 h) (x y : Domain n) :
    ‖h (x-y) - h x‖ₑ ≤ ∫⁻ t in Ioc (0:ℝ) 1, ‖(fderiv ℝ h) (x - t • y)‖ₑ * ‖y‖ₑ := by
  have hD := hh.continuous_fderiv (by norm_num)
  let D := fun t : ℝ => (fderiv ℝ h (x - t • y)) (-y)
  have hDc : Continuous D := by
    exact (hD.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hpath (t : ℝ) : HasDerivAt (fun t : ℝ => h (x - t • y)) (D t) t := by
    apply (hh.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    simpa only [Pi.sub_def, one_smul, zero_sub] using
      ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).smul_const y))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hpath t) (hDc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at heq
  simp only [one_smul, zero_smul, sub_zero] at heq
  rw [← heq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa [D] using (fderiv ℝ h (x - t • y)).le_opNorm (-y))

/-- The translation inequality for each smooth auxiliary Littlewood–Paley kernel.
The derivative norm is the operator norm of its real Fréchet derivative. -/
theorem smooth_translation_L1 {h : Domain n → ℂ} (hh : ContDiff ℝ 1 h) (y : Domain n) :
    (∫⁻ x, ‖h (x-y) - h x‖ₑ) ≤ (∫⁻ x, ‖(fderiv ℝ h) x‖ₑ) * ‖y‖ₑ := by
  have hm := hh.continuous_fderiv (by norm_num)
  refine (lintegral_mono (fun x => segment_difference hh x y)).trans ?_
  rw [lintegral_lintegral_swap]
  · have htr (t : ℝ) : (∫⁻ x : Domain n, ‖(fderiv ℝ h) (x - t • y)‖ₑ * ‖y‖ₑ) =
        (∫⁻ x, ‖(fderiv ℝ h) x‖ₑ) * ‖y‖ₑ := by
      rw [lintegral_mul_const' _ _ (by finiteness)]
      simp only [sub_eq_add_neg]
      rw [lintegral_add_right_eq_self (fun x => ‖(fderiv ℝ h) x‖ₑ)]
    simp_rw [htr]
    simp
  · exact ((hm.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).eNorm.measurable.mul
      measurable_const).aemeasurable


/-- The small-scale half of the kernel estimate, specialized to the actual ball signum
kernel. No compact-support or Schwartz assumption is needed beyond the smoothness stated:
the integral of the derivative may take the value infinity. -/
theorem signum_smooth_kernel_L1 {h : Domain n → ℂ} (hh : ContDiff ℝ 1 h) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, ‖diamondAverage (fun y => h (x-y)) 0 r‖ₑ) ≤
      (∫⁻ x, ‖(fderiv ℝ h) x‖ₑ) * ENNReal.ofReal r := by
  let s := Metric.ball (0 : Domain n) r
  let m := (volume s)⁻¹ • volume.restrict s
  have hspos : volume s ≠ 0 := (Metric.measure_ball_pos volume 0 hr).ne'
  have hsfin : volume s ≠ ⊤ := measure_ball_lt_top.ne
  have hm : m Set.univ = 1 := by
    simp [m, ENNReal.inv_mul_cancel hspos hsfin]
  have he (x : Domain n) :
      ‖diamondAverage (fun y => h (x-y)) 0 r‖ₑ ≤ ∫⁻ y, ‖h (x-y) - h x‖ₑ ∂m := by
    have hi : IntegrableOn (fun y => h (x-y)) s := by
      apply IntegrableOn.mono_set _ Metric.ball_subset_closedBall
      exact (hh.continuous.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    rw [← diamondAverage_sub_const hi (h x)]
    unfold diamondAverage
    rw [setAverage_eq']
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [← ofReal_norm, ← ofReal_norm, norm_smul]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (norm_nonneg _) (norm_direction_le_one _))
  have hmem : ∀ᵐ y ∂m, ‖y‖ₑ ≤ ENNReal.ofReal r := by
    apply Measure.ae_smul_measure (μ := volume.restrict s)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hy).le
  refine (lintegral_mono he).trans ?_
  rw [lintegral_lintegral_swap]
  · calc
      _ ≤ ∫⁻ _ : Domain n, ((∫⁻ x, ‖(fderiv ℝ h) x‖ₑ) * ENNReal.ofReal r) ∂m := by
        apply lintegral_mono_ae
        filter_upwards [hmem] with y hy
        exact (smooth_translation_L1 hh y).trans (mul_le_mul_right hy _)
      _ = _ := by simp [hm]
  · exact ((hh.continuous.comp (continuous_fst.sub continuous_snd)).sub
      (hh.continuous.comp continuous_fst)).eNorm.measurable.aemeasurable


/-- The complementary cancellation argument from Lemma 2. A mean-zero band kernel
tests only translation differences of the other kernel. The right side retains
the full translation modulus; a BV bound can then be inserted under the integral. -/
theorem meanZero_convolution_L1 {m : ℕ} {h : Domain n → ℂ}
    (hh : Integrable h) (hzero : ∫ x, h x = 0)
    {K : Domain n → EuclideanSpace ℂ (Fin m)} (hK : Measurable K)
    (hKb : ∀ x, ‖K x‖ ≤ 1) :
    (∫⁻ x, ‖∫ y, h y • K (x-y)‖ₑ) ≤
      ∫⁻ y, ‖h y‖ₑ * ∫⁻ x, ‖K (x-y) - K x‖ₑ := by
  have hdiff (x : Domain n) : (∫ y, h y • K (x-y)) = ∫ y, h y • (K (x-y) - K x) := by
    simp only [smul_sub]
    rw [integral_sub _ (hh.smul_const _), integral_smul_const, hzero, zero_smul, sub_zero]
    refine hh.norm.mono' (hh.1.smul (hK.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hKb _)
  simp_rw [hdiff]
  refine (lintegral_mono (fun x => eNorm_integral_le_lintegral_eNorm _)).trans ?_
  simp_rw [eNorm_smul]
  rw [lintegral_lintegral_swap]
  · apply le_of_eq
    apply lintegral_congr
    intro y
    exact lintegral_const_mul' _ _ (by finiteness)
  · have hhy := (hh.1.aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Domain n))) (ν := volume))).eNorm
    exact hhy.mul ((hK.comp (measurable_fst.sub measurable_snd)).sub
      (hK.comp measurable_fst)).eNorm.aemeasurable

end Mazya
