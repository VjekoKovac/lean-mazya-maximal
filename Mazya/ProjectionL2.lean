module

public import Mazya.Definitions
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

/-! Translation-reflection is an L² isometry. Pairing the reflected input
with the kernel gives a continuous linear evaluation of each convolution. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped FourierTransform ENNReal
namespace Mazya

variable {n : ℕ} {a : Domain n → ℂ}

/-- Evaluation of the projection at a specified point as a bounded linear functional on L². -/
def projectionEvalCLM (ha : MemLp (𝓕⁻ a) 2 volume) (x : Domain n) : L2 n →L[ℂ] ℂ :=
  (((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip (ha.toLp _)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (fun y => x-y)
      (volume.measurePreserving_sub_left x)).toContinuousLinearMap

theorem projectionEvalCLM_apply (ha : MemLp (𝓕⁻ a) 2 volume) (x : Domain n) (f : L2 n) :
    projectionEvalCLM ha x f = projection a f x := by
  unfold projectionEvalCLM
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (volume.measurePreserving_sub_left x),
    ha.coeFn_toLp] with y hy hy'
  change Lp.compMeasurePreserving _ _ f y * ha.toLp _ y = f (x-y) * (𝓕⁻ a) y
  rw [hy, hy']
  rfl

theorem continuous_projection_eval (ha : MemLp (𝓕⁻ a) 2 volume) (x : Domain n) :
    Continuous (fun f : L2 n => projection a f x) := by
  simpa only [← projectionEvalCLM_apply ha] using (projectionEvalCLM ha x).continuous

/-- A uniform pointwise evaluation bound, with a constant depending only on the kernel. -/
theorem projection_eval_norm_le (ha : MemLp (𝓕⁻ a) 2 volume) (x : Domain n) (f : L2 n) :
    ‖projection a f x‖ ≤ ‖((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip
      (ha.toLp _)‖ * ‖f‖ := by
  rw [← projectionEvalCLM_apply ha]
  let L := ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip (ha.toLp _)
  change ‖L (Lp.compMeasurePreserving _ (volume.measurePreserving_sub_left x) f)‖ ≤ ‖L‖ * ‖f‖
  simpa only [Lp.norm_compMeasurePreserving] using L.le_opNorm
    (Lp.compMeasurePreserving _ (volume.measurePreserving_sub_left x) f)

end Mazya
