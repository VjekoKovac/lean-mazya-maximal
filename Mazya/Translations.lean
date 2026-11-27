module

public import Mazya.Definitions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! Translation invariance of the specific function space in Theorem 1. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
namespace Mazya

variable {n : ℕ}

/-- Translation by `a` on the paper's ambient space of a.e. classes. -/
def translateL2 (a : Domain n) (f : L2 n) : L2 n :=
  Lp.compMeasurePreserving (fun x => x - a) (measurePreserving_sub_right volume a) f

/-- Projection commutes with translation even at each individual center. -/
theorem projection_translate (s : Domain n → ℂ) (a : Domain n) (f : L2 n) (x : Domain n) :
    projection s (translateL2 a f) x = projection s f (x-a) := by
  apply integral_congr_ae
  have h := Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae h] with y hy
  change translateL2 a f (x-y) = f ((x-y) - a) at hy
  change translateL2 a f (x-y) * _ = f ((x-a)-y) * _
  rw [hy, show x - y - a = x - a - y by abel]

theorem projection_translate_eLpNorm (s : Domain n → ℂ) (a : Domain n) (f : L2 n) :
    eLpNorm (projection s (translateL2 a f)) ∞ volume = eLpNorm (projection s f) ∞ volume := by
  have h := (MeasurableEquiv.subRight a).measurableEmbedding.eLpNorm_map_measure
    (g := projection s f) (p := ∞) (μ := volume)
  change eLpNorm (projection s f) ∞ (volume.map (fun x => x-a)) =
    eLpNorm (fun x => projection s f (x-a)) ∞ volume at h
  rw [(measurePreserving_sub_right volume a).map_eq] at h
  rw [show projection s (translateL2 a f) = fun x => projection s f (x-a) from
    funext (projection_translate s a f)]
  exact h.symm

/-- The full inhomogeneous norm, including the L² summand, is translation invariant. -/
theorem bNorm_translate (φ : ℝ → ℝ) (a : Domain n) (f : L2 n) :
    bNorm φ (translateL2 a f) = bNorm φ f := by
  simp only [bNorm, besovNorm, projection_translate_eLpNorm]
  rw [← ofReal_norm, ← ofReal_norm, translateL2, Lp.norm_compMeasurePreserving]

/-- Every translation preserves membership in B in both directions. -/
theorem translate_mem_B_iff (φ : ℝ → ℝ) (a : Domain n) (f : L2 n) :
    translateL2 a f ∈ B φ ↔ f ∈ B φ := by
  change bNorm φ (translateL2 a f) < ⊤ ↔ bNorm φ f < ⊤
  rw [bNorm_translate]

/-- The two pointwise maximal operators depend only on the a.e. class of the input. -/
theorem maximal_congr_ae {f g : Domain n → ℂ} (h : f =ᵐ[volume] g) :
    diamond f = diamond g ∧ sharp f = sharp g := by
  have hr (x : Domain n) (r : ℝ) :
      f =ᵐ[volume.restrict (Metric.ball x r)] g := ae_restrict_of_ae h
  constructor
  · funext x
    unfold diamond
    congr 1
    funext r
    congr 1
    apply average_congr
    filter_upwards [hr x r] with y hy
    rw [hy]
  · funext x
    unfold sharp
    congr 1
    funext r
    congr 1
    unfold sharpAverage
    rw [average_congr (hr x r)]
    apply average_congr
    filter_upwards [hr x r] with y hy
    rw [hy]

end Mazya
