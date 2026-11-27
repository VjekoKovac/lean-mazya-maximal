module

public import Mazya.Definitions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The dyadic summation in Proposition 3

The weights in the two cancellation estimates for a frequency band have the
form `min t t⁻¹`, with `t = 2^j r`. The following argument sums both tails with
a uniform constant. The function `tailBound` bounds the remaining sum starting
at scale `t`. Its one-step inequality telescopes along a dyadic progression.
-/

@[expose] public noncomputable section

open Finset Filter Topology

namespace Mazya

private def tailBound (t : ℝ) : ℝ := if t ≤ 1 then 4 - t else 2 / t

private lemma tailBound_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ tailBound t := by
  unfold tailBound
  split_ifs with h
  · linarith
  · positivity

private lemma tailBound_step {t : ℝ} (ht : 0 < t) :
    min t t⁻¹ + tailBound (2 * t) ≤ tailBound t := by
  unfold tailBound
  by_cases h : t ≤ 1
  · rw [ite_eq_left h]
    by_cases h' : 2 * t ≤ 1
    · rw [ite_eq_left h']
      linarith [min_le_left t t⁻¹]
    · rw [ite_eq_right h']
      have hinv : 2 / (2 * t) ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
      linarith [min_le_left t t⁻¹]
  · rw [ite_eq_right h, ite_eq_right (by linarith : ¬ 2 * t ≤ 1)]
    calc
      min t t⁻¹ + 2 / (2 * t) ≤ t⁻¹ + 2 / (2 * t) := by gcongr; exact min_le_right _ _
      _ = 2 / t := by field_simp; ring

private lemma dyadic_partial_le (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∑ j ∈ range m, min (2 ^ j * r) (2 ^ j * r)⁻¹ ≤ tailBound r := by
  induction m generalizing r with
  | zero => simpa using tailBound_nonneg hr
  | succ m ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ, mul_assoc]
    simpa [add_comm] using (add_le_add_right (ih (mul_pos (by norm_num) hr))
      (min r r⁻¹)).trans (tailBound_step hr)

/-- Absolute summability of the scale factors from the two cancellation estimates,
uniformly in the radius, including the band with index zero. -/
theorem dyadic_cancellation_sum {r : ℝ} (hr : 0 < r) :
    Summable (fun j : ℕ ↦ min (2 ^ j * r) (2 ^ j * r)⁻¹) ∧
      (∑' j : ℕ, min (2 ^ j * r) (2 ^ j * r)⁻¹) ≤ 4 := by
  have hb : ∀ m, ∑ j ∈ range m, min (2 ^ j * r) (2 ^ j * r)⁻¹ ≤ (4 : ℝ) := by
    intro m
    refine (dyadic_partial_le m hr).trans ?_
    unfold tailBound
    split_ifs with h
    · linarith
    · exact (div_le_iff₀ hr).2 (by linarith)
  have hsum := summable_of_sum_range_le (f := fun j : ℕ ↦ min (2 ^ j * r) (2 ^ j * r)⁻¹)
    (by intro j; exact le_min (by positivity) (by positivity)) hb
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hb)⟩


open MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- The complex Euclidean norm of the signum vector is at most one, including the origin. -/
theorem norm_direction_le_one (v : Domain n) : ‖direction v‖ ≤ 1 := by
  have hs : ‖direction v‖ ^ 2 = ‖v‖ ^ 2 / ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [direction, div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  rcases eq_or_ne v 0 with rfl | h
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero] at hs
    nlinarith [norm_nonneg (@direction n 0)]
  · rw [div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr h))] at hs
    nlinarith [norm_nonneg (direction v)]

theorem direction_neg (v : Domain n) : direction (-v) = -direction v := by
  ext i
  simp [direction, neg_div]

theorem measurable_direction : Measurable (@direction n) := by
  apply (WithLp.measurable_toLp 2 _).comp
  refine Measurable.of_eval fun i => ?_
  exact Complex.continuous_ofReal.measurable.comp
    (((PiLp.continuous_apply 2 _ i).measurable).div continuous_norm.measurable)

/-- Cancellation of the centered signum kernel on every ball, by reflection in the center. -/
theorem integral_direction_ball (x : Domain n) (r : ℝ) :
    ∫ y in Metric.ball x r, direction (y - x) = 0 := by
  let R : Domain n → Domain n := fun y => (x + x) - y
  have hR : R ⁻¹' Metric.ball x r = Metric.ball x r := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, R]
    rw [show x + x - y - x = -(y - x) by abel, norm_neg]
  have he : MeasurableEmbedding R := (Homeomorph.subLeft (x + x)).measurableEmbedding
  have hs := (volume.measurePreserving_sub_left (x + x)).setIntegral_preimage_emb he
    (fun y => direction (y - x)) (Metric.ball x r)
  change ∫ y in R ⁻¹' Metric.ball x r, direction (R y - x) = _ at hs
  rw [hR] at hs
  have hdir (y) : direction (R y - x) = -direction (y - x) := by
    rw [show R y - x = -(y - x) by dsimp [R]; abel, direction_neg]
  simp_rw [hdir] at hs
  rw [integral_neg] at hs
  ext i
  have hi := congrArg (fun z : EuclideanSpace ℂ (Fin n) => z i) hs
  change -_ = _ at hi
  exact neg_eq_self.mp hi

private theorem integrableOn_direction_smul {f : Domain n → ℂ} {x : Domain n} {r : ℝ}
    (hf : IntegrableOn f (Metric.ball x r)) :
    IntegrableOn (fun y => f y • direction (y - x)) (Metric.ball x r) := by
  refine hf.norm.mono' (hf.1.smul ((measurable_direction.comp
    (measurable_id.sub measurable_const)).aestronglyMeasurable)) ?_
  exact Filter.Eventually.of_forall fun y => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_direction_le_one _)

/-- Subtracting any scalar constant does not affect a centered signum average. -/
theorem diamondAverage_sub_const {f : Domain n → ℂ} {x : Domain n} {r : ℝ}
    (hf : IntegrableOn f (Metric.ball x r)) (c : ℂ) :
    diamondAverage (fun y => f y - c) x r = diamondAverage f x r := by
  have hc : IntegrableOn (fun _ : Domain n => c) (Metric.ball x r) :=
    integrableOn_const (measure_ball_lt_top.ne)
  simp only [diamondAverage, setAverage_eq, sub_smul]
  rw [integral_sub (integrableOn_direction_smul hf) (integrableOn_direction_smul hc),
    integral_smul, integral_direction_ball, smul_zero, sub_zero]

theorem norm_diamondAverage_le {f : Domain n → ℂ} {x : Domain n} {r : ℝ}
    (hf : IntegrableOn f (Metric.ball x r)) :
    ‖diamondAverage f x r‖ ≤ ⨍ y in Metric.ball x r, ‖f y‖ := by
  simp only [diamondAverage, setAverage_eq, norm_smul, Real.norm_eq_abs, smul_eq_mul,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  gcongr
  apply norm_integral_le_of_norm_le hf.norm
  exact Filter.Eventually.of_forall fun y => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_direction_le_one _)

/-- At each radius the norm of the signum average is controlled by mean oscillation. -/
theorem norm_diamondAverage_le_sharpAverage {f : Domain n → ℂ} {x : Domain n} {r : ℝ}
    (hf : IntegrableOn f (Metric.ball x r)) :
    ‖diamondAverage f x r‖ ≤ sharpAverage f x r := by
  let c := ⨍ y in Metric.ball x r, f y
  rw [← diamondAverage_sub_const hf c]
  apply norm_diamondAverage_le
  exact hf.sub (integrableOn_const measure_ball_lt_top.ne)

/-- The first pointwise comparison in equation (1.4) of the introduction. -/
theorem diamond_le_sharp {f : Domain n → ℂ} (hf : LocallyIntegrable f volume) (x : Domain n) :
    diamond f x ≤ sharp f x := by
  apply iSup_mono
  intro r
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_diamondAverage_le_sharpAverage
    ((hf.integrableOn_isCompact (isCompact_closedBall x r.val)).mono_set Metric.ball_subset_closedBall))


/-- Centered Hardy–Littlewood maximal function, with the same positive radii and measure. -/
def hardyLittlewood (f : Domain n → ℂ) (x : Domain n) : ℝ≥0∞ :=
  ⨆ r : {s : ℝ // 0 < s}, ENNReal.ofReal (⨍ y in Metric.ball x r.val, ‖f y‖)

theorem sharpAverage_le_twice {f : Domain n → ℂ} {x : Domain n} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (Metric.ball x r)) :
    sharpAverage f x r ≤ 2 * (⨍ y in Metric.ball x r, ‖f y‖) := by
  let s := Metric.ball x r
  let c := ⨍ y in s, f y
  have hc : IntegrableOn (fun _ : Domain n => c) s :=
    integrableOn_const measure_ball_lt_top.ne
  have hmean : ‖c‖ ≤ ⨍ y in s, ‖f y‖ := by
    simp only [c, setAverage_eq, norm_smul, Real.norm_eq_abs, smul_eq_mul,
      abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    gcongr
    exact norm_integral_le_integral_norm _
  have hadd : (⨍ y in s, ‖f y‖ + ‖c‖) = (⨍ y in s, ‖f y‖) + ‖c‖ := by
    conv_rhs => rw [← setAverage_const (Metric.measure_ball_pos volume x hr).ne'
      measure_ball_lt_top.ne ‖c‖]
    unfold s
    simp only [setAverage_eq, smul_eq_mul]
    rw [integral_add hf.norm hc.norm, mul_add]
  calc
    sharpAverage f x r ≤ ⨍ y in s, ‖f y‖ + ‖c‖ := by
      change (⨍ y in s, ‖f y - c‖) ≤ ⨍ y in s, ‖f y‖ + ‖c‖
      rw [setAverage_eq, setAverage_eq]
      simp only [smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
      exact integral_mono (hf.sub hc).norm (hf.norm.add hc.norm) (fun y => norm_sub_le _ _)
    _ ≤ _ := by rw [hadd]; linarith

/-- The second pointwise inequality in (1.4): the sharp function is dominated by twice HL. -/
theorem sharp_le_two_mul_hardyLittlewood {f : Domain n → ℂ} (hf : LocallyIntegrable f volume)
    (x : Domain n) : sharp f x ≤ 2 * hardyLittlewood f x := by
  refine iSup_le fun r => ?_
  have hb := sharpAverage_le_twice r.property ((hf.integrableOn_isCompact
    (isCompact_closedBall x r.val)).mono_set Metric.ball_subset_closedBall)
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (le_iSup (fun r : {s : ℝ // 0 < s} =>
    ENNReal.ofReal (⨍ y in Metric.ball x r.val, ‖f y‖)) r) _

end Mazya
