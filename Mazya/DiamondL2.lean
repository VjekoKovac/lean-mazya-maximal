module

public import Mazya.Positive
public import Mazya.HardyLittlewood
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The L² estimate for the Maz'ya–Shaposhnikova operator

Each fixed-radius vector average is continuous in the center. Consequently
the norm supremum over all positive real radii is lower semicontinuous. The
strong L² estimate follows by domination by the uncentered maximal function.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Filter Set
open scoped ENNReal NNReal Topology

namespace Mazya

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem continuousAt_direction {v : Domain n} (hv : v ≠ 0) :
    ContinuousAt direction v := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  exact Complex.continuous_ofReal.continuousAt.comp
    ((PiLp.continuous_apply 2 _ i).continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hv))

/-- Every fixed-radius signum average is continuous in the center on complex L². -/
theorem continuous_diamondAverage (f : L2 n) (r : ℝ) :
    Continuous (fun x => diamondAverage f x r) := by
  let F (x y : Domain n) := (ball x r).indicator (fun y => f y • direction (y - x)) y
  have hform (x : Domain n) : diamondAverage f x r =
      (volume.real (ball (0 : Domain n) r))⁻¹ • ∫ y, F x y := by
    rw [diamondAverage, setAverage_eq, addHaar_real_ball_center volume x r,
      ← integral_indicator measurableSet_ball]
  simp_rw [hform]
  suffices hh : Continuous (fun x : Domain n => ∫ y, F x y) from
    hh.const_smul ((volume.real (ball (0 : Domain n) r))⁻¹ : ℝ)
  rw [continuous_iff_continuousAt]
  intro a
  let S := closedBall a (r+1)
  have hS : IntegrableOn (fun y => ‖f y‖) S :=
    (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall a _)).norm
  apply continuousAt_of_dominated (bound := S.indicator fun y => ‖f y‖)
  · apply Eventually.of_forall
    intro x
    exact ((Lp.stronglyMeasurable f).measurable.smul (measurable_direction.comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable.indicator measurableSet_ball
  · filter_upwards [ball_mem_nhds a (by norm_num : (0 : ℝ) < 1)] with x hx
    apply Eventually.of_forall
    intro y
    by_cases h : y ∈ ball x r
    · have hya : y ∈ S := (dist_triangle y x a).trans (add_le_add (mem_ball.mp h).le (mem_ball.mp hx).le)
      simp only [F, indicator_of_mem h, indicator_of_mem hya, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_direction_le_one _)
    · simp [F, h, indicator_nonneg (fun z _ => norm_nonneg (f z)) y]
  · exact hS.integrable_indicator isClosed_closedBall.measurableSet
  · have hsp : ∀ᵐ y : Domain n ∂volume, y ∉ sphere a r :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using addHaar_sphere (volume : Measure (Domain n)) a r)
    filter_upwards [hsp, ae_ne volume a] with y hys hya
    have hn : dist y a ≠ r := hys
    rcases lt_or_gt_of_ne hn with hin|hout
    · have hnbr : ∀ᶠ x in 𝓝 a, dist y x < r :=
        ((continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const hin)
      have hdir := (continuousAt_direction (sub_ne_zero.mpr hya)).comp
        (continuous_const.sub continuous_id).continuousAt
      have hh : ContinuousAt (fun x : Domain n => f y • direction (y-x)) a :=
        hdir.const_smul (f y)
      apply hh.congr_of_eventuallyEq
      filter_upwards [hnbr] with x hx using indicator_of_mem (mem_ball.mpr hx) _
    · have hnbr : ∀ᶠ x in 𝓝 a, r < dist y x :=
        continuousAt_const.eventually_lt (continuous_const.dist continuous_id).continuousAt hout
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [hnbr] with x hx using indicator_of_notMem (fun hy => hx.not_ge (mem_ball.mp hy).le) _

/-- Measurability of the supremum over *all* positive real radii. -/
theorem measurable_diamond (f : L2 n) : Measurable (diamond f) :=
  (lowerSemicontinuous_iSup (fun (r : {s : ℝ // 0 < s}) =>
    (continuous_diamondAverage f r).eNorm.lowerSemicontinuous)).measurable

/-- Explicit finite L² constant from the Vitali and layer-cake proof. -/
def diamondL2Constant (n : ℕ) : ℝ≥0 := (8 * 4 ^ n : ℝ≥0) ^ (1 / 2 : ℝ)

private theorem diamond_second_moment (f : L2 n) :
    (∫⁻ x, (diamond f x)^2) ≤ (8 * 4^n) * ∫⁻ x, ‖f x‖ₑ^2 := by
  let u (x : Domain n) := ENNReal.ofReal ‖f x‖
  have hcomp (x : Domain n) : diamond f x ≤ HardyLittlewood.uncentered u x := by
    refine iSup_le fun r => ?_
    have hb := (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall x r.val)).mono_set ball_subset_closedBall
    calc
      _ = ENNReal.ofReal ‖diamondAverage f x r.val‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (⨍ y in ball x r.val, ‖f y‖) :=
        ENNReal.ofReal_le_ofReal (norm_diamondAverage_le hb)
      _ = ⨍⁻ y in ball x r.val, u y :=
        by simpa only [u, setLAverage_eq] using ofReal_setAverage hb.norm
             (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ _ := HardyLittlewood.average_le_uncentered u r.property
  refine (lintegral_mono (fun x => pow_le_pow_left' (hcomp x) 2)).trans ?_
  simpa [u, ofReal_norm] using HardyLittlewood.uncentered_second_moment (fun x => ‖f x‖)
    (Lp.stronglyMeasurable f).measurable.norm

/-- For each L² equivalence class there is an L² representative of the all-radii
diamond maximal function, with the same finite constant for all inputs. -/
theorem diamond_l2_bound (f : L2 n) : ∃ g : L2 n, Represents g (diamond f) ∧
    ‖g‖ₑ ≤ (diamondL2Constant n : ℝ≥0∞) * ‖f‖ₑ := by
  let d := diamond f
  let G (x : Domain n) : ℂ := (d x).toReal
  have hmeas : Measurable d := measurable_diamond f
  have hmG : Measurable G := Complex.continuous_ofReal.measurable.comp hmeas.ennreal_toReal
  have h2 := diamond_second_moment f
  have he : ∫⁻ x, ‖f x‖ₑ^2 < ⊤ := by
    have hi := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (μ := volume) (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (Lp.memLp f).eLpNorm_lt_top
    simpa using hi
  have hd2 : ∫⁻ x, (d x)^2 < ⊤ := h2.trans_lt (ENNReal.mul_lt_top (by finiteness) he)
  have hfinit : ∀ᵐ x ∂volume, d x ≠ ⊤ := by
    filter_upwards [ae_lt_top' ((hmeas.pow_const 2).aemeasurable) hd2.ne] with x hx
    intro ht
    simp [ht] at hx
  have enG (x : Domain n) : ‖G x‖ₑ ≤ d x := by
    simpa [G, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      using ENNReal.ofReal_toReal_le (a := d x)
  have hG2 := (lintegral_mono fun x => pow_le_pow_left' (enG x) 2).trans h2
  have hb : eLpNorm G 2 volume ≤ (diamondL2Constant n : ℝ≥0∞) * ‖f‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hmG.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
      (by norm_num) (Lp.aestronglyMeasurable f)]
    have hp := ENNReal.rpow_le_rpow hG2 (by norm_num : 0 ≤ (1/2:ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hp
    rw [diamondL2Constant, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    simpa using hp
  have hG : MemLp G 2 volume := hb.trans_lt (by finiteness)
  refine ⟨hG.toLp G, ?_, (Lp.eNorm_toLp hG).le.trans hb⟩
  filter_upwards [hfinit, hG.coeFn_toLp] with x hx hx' using ⟨hx, hx'⟩

end Mazya
