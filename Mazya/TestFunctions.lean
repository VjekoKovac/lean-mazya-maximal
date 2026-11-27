module

public import Mazya.Negative
public import Mazya.Embedding
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Tactic

/-! # The compactly supported inputs in Section 3

Choose a smooth cutoff equal to one on the closed ball of radius two and
zero outside the open ball of radius three. The paper's test inputs then
give actual Schwartz functions, actual elements of B, and an unbounded
sequence of pointwise sharp-function values on the unit ball.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped SchwartzMap ENNReal
namespace Mazya

/-- A single cutoff, independent of the number of lacunary summands. -/
def testCutoff (n : ℕ) : ContDiffBump (0 : Domain n) :=
  ⟨2, 3, by norm_num, by norm_num⟩

theorem smooth_sineSum (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Lacunary.sineSum N) := by
  induction N with
  | zero => exact contDiff_const
  | succ N ih =>
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).add
      (ih.comp (contDiff_const.mul contDiff_id))

/-- F_N with real values included in the canonical complex L² space. -/
def testFunction (n N : ℕ) : 𝓢(Domain (n+1), ℂ) := by
  let F := fun x : Domain (n+1) ↦
    (((testCutoff (n+1)) x : ℂ) * (Lacunary.sineSum N (x 0) : ℂ))
  have compact : HasCompactSupport F :=
    ((testCutoff (n+1)).hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have D : ContDiff ℝ (⊤ : ℕ∞) F := (Complex.ofRealCLM.contDiff.comp
    (testCutoff (n+1)).contDiff).mul (Complex.ofRealCLM.contDiff.comp
    ((smooth_sineSum N).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))).contDiff))
  exact compact.toSchwartzMap D

theorem testFunction_apply (n N : ℕ) (x : Domain (n+1)) :
    testFunction n N x = ((testCutoff (n+1)) x : ℂ) * (Lacunary.sineSum N (x 0) : ℂ) := rfl

set_option maxHeartbeats 2000000 in
theorem testFunction_mem_B {φ : ℝ → ℝ} (hφ : IsCutoff φ) (n N : ℕ) :
    (testFunction n N).toLp 2 volume ∈ B φ := by
  let f := testFunction n N
  apply mem_B_of_ae_bound hφ (f.toLp 2 volume) (M := (SchwartzMap.seminorm ℝ 0 0) f)
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  rw [hx]
  exact SchwartzMap.norm_le_seminorm ℝ f x

/-- The definition using a chosen representative of L² gives the same sharp
function at every center as any a.e. equal function. -/
theorem sharp_congr_ae {n : ℕ} {f g : Domain n → ℂ} (hfg : f =ᵐ[volume] g) :
    sharp f = sharp g := by
  funext x
  unfold sharp
  congr 1
  funext r
  congr 1
  unfold sharpAverage
  have h := ae_restrict_of_ae (s := ball x (r:ℝ)) hfg
  rw [average_congr h]
  apply average_congr
  filter_upwards [h] with y hy
  rw [hy]

/-- The lower bound holds for the actual input in B, at every point in the
open unit ball, with the same positive constant for every N. -/
theorem testFunction_sharp_lower (n N : ℕ) (x : Domain (n+1)) (hx : x ∈ ball 0 1) :
    ENNReal.ofReal (sliceConstant n * Real.sqrt N) ≤ sharp ((testFunction n N).toLp 2) x := by
  rw [sharp_congr_ae ((testFunction n N).coeFn_toLp 2 volume)]
  apply sharp_lacunary_lower N _ _ x hx
  intro y hy
  rw [testFunction_apply, (testCutoff (n+1)).one_of_mem_closedBall (ball_subset_closedBall hy)]
  simp

/-- The L² term of the unscaled test function, with a constant independent of N.
The cutoff is supported in the ball of radius three, hence six unit periods
suffice in the oscillatory coordinate. -/
theorem testFunction_l2 (n N : ℕ) :
    ‖(testFunction n N).toLp 2 volume‖ ≤
      Real.sqrt (3 * volume.real (closedBall (0 : Domain n) 3)) * Real.sqrt N := by
  let f := testFunction n N
  let w := fun t ↦ Lacunary.sineSum N t ^ 2
  have hw : Continuous w := (Lacunary.continuous_sineSum N).pow 2
  have hp : Function.Periodic w 1 := fun t ↦ congrArg (· ^ 2) (Lacunary.sineSum_periodic N t)
  have six := hp.intervalIntegral_add_zsmul_eq 6 (-3) (hw.intervalIntegrable)
  have shift := hp.intervalIntegral_add_eq (-3) 0
  have moment := Lacunary.second_moment N
  change (∫ t in (0:ℝ)..1, w t) = (N:ℝ)/2 at moment
  norm_num at six shift
  rw [shift, moment] at six
  have hsupport : (∫ y, ‖f y‖^2) = ∫ y in ball 0 3, ‖f y‖^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hc := (testCutoff (n+1)).zero_of_le_dist (x := y) (le_of_not_gt hy)
    simp [f, testFunction_apply, hc]
  have hI (u : Domain (n+1) → ℝ) (hu : Continuous u) : IntegrableOn u (ball 0 3) :=
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall 0 3)).mono_set ball_subset_closedBall
  have hle : (∫ y, ‖f y‖^2) ≤ (3 * volume.real (closedBall (0 : Domain n) 3)) * (N:ℝ) := calc
    _ = ∫ y in ball 0 3, ‖f y‖^2 := hsupport
    _ ≤ ∫ y : Domain (n+1) in ball 0 3, w (y 0) := by
      apply setIntegral_mono_on (hI _ (f.continuous.norm.pow 2))
        (hI _ (hw.comp (PiLp.continuous_apply _ _ _))) measurableSet_ball
      intro y _
      have h := (testCutoff (n+1)).le_one (x:=y)
      have hn := (testCutoff (n+1)).nonneg (x:=y)
      change ‖testFunction n N y‖^2 ≤ Lacunary.sineSum N (y 0)^2
      rw [testFunction_apply, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, mul_pow, sq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    _ ≤ _ := by
      apply (integral_firstCoord_ball_le w hw (fun _ ↦ sq_nonneg _) (R:=3) (by norm_num)).trans
      rw [six]
      ring_nf
      rfl
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_natCast, inv_eq_one_div]
  rw [← Real.sqrt_eq_rpow]
  simpa only [f, Real.rpow_two] using (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul (by positivity) _)

end Mazya
