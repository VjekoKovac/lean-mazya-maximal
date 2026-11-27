module
public import Mazya.Positive
public import Mazya.Multipliers

/-! # Pairing the input with a fixed-radius signum kernel

The signum vector times the characteristic function of a ball lies in L².
Its pairing with an L² input yields a continuous linear map. On an essentially
bounded input the average is dominated by the input's essential supremum.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal SchwartzMap
namespace Mazya
variable {n : ℕ}

def directionOnBall (x : Domain n) (r : ℝ) (y : Domain n) :=
  (ball x r).indicator (fun z => direction (z - x)) y

theorem directionOnBall_memLp (x : Domain n) (r : ℝ) :
    MemLp (directionOnBall x r) 2 volume := by
  have hc := memLp_indicator_const (μ := (volume : Measure (Domain n))) 2
    measurableSet_ball.nullMeasurableSet (1:ℝ)
    (Or.inr (measure_ball_lt_top (x := x) (r := r)).ne)
  refine hc.of_le ((measurable_direction.comp (measurable_id.sub measurable_const)).indicator
    measurableSet_ball).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro y
  by_cases h : y ∈ ball x r
  · simpa [directionOnBall, h] using norm_direction_le_one (y-x)
  · simp [directionOnBall, h]

/-- The fixed-radius, fixed-center signum average as a continuous linear map on L². -/
def diamondEval (x : Domain n) (r : ℝ) : L2 n →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (volume.real (ball x r))⁻¹ • (((ContinuousLinearMap.lsmul ℂ ℂ
    (E := EuclideanSpace ℂ (Fin n))).lpPairing volume 2 2).flip
    ((directionOnBall_memLp x r).toLp _))

theorem diamondEval_apply (x : Domain n) (r : ℝ) (f : L2 n) :
    diamondEval x r f = diamondAverage f x r := by
  rw [diamondEval, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral, diamondAverage, setAverage_eq,
    ← integral_indicator measurableSet_ball]
  congr 1
  apply integral_congr_ae
  filter_upwards [(directionOnBall_memLp x r).coeFn_toLp] with y hy
  simp only [hy, ContinuousLinearMap.lsmul_apply]
  by_cases h : y ∈ ball x r <;> simp [directionOnBall, h]

/-- The estimate for the low-frequency term in the positive proof. -/
theorem diamondEval_eNorm_le (x : Domain n) {r : ℝ} (hr : 0 < r) (f : L2 n) :
    ‖diamondEval x r f‖ₑ ≤ eLpNorm f ∞ volume := by
  have hb := (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  rw [diamondEval_apply, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_diamondAverage_le hb)).trans ?_
  rw [ofReal_setAverage hb.norm (Eventually.of_forall fun _ => norm_nonneg _), ← setLAverage_eq,
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  calc
    _ ≤ ⨍⁻ _ in ball x r, eLpNormEssSup f volume := by
      apply laverage_mono_ae
      filter_upwards [ae_restrict_of_ae (eNorm_ae_le_eLpNormEssSup f volume)] with z h
      simpa only [ofReal_norm] using h
    _ = _ := setLAverage_const (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne _

theorem diamondEval_low_le (φ : ℝ → ℝ) (m : 𝓢(Domain n, ℂ))
    (hm : (m : Domain n → ℂ) = lowSymbol φ) (f : L2 n) (x : Domain n)
    {r : ℝ} (hr : 0 < r) :
    ‖diamondEval x r (multiplier m f)‖ₑ ≤ besovNorm φ f := by
  refine (diamondEval_eNorm_le x hr (multiplier m f)).trans ?_
  rw [eLpNorm_congr_ae (multiplier_ae_projection m f), hm]
  exact le_self_add

end Mazya
