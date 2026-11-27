module

public import Mazya.SignumTranslation
import Mazya.BallShell
import Mathlib.Tactic

/-! # The translation estimate for the truncated signum kernel

We bound the translation inside the unit ball and the cost of moving its
boundary separately. The one-dimensional sign function changes inside the
ball only across the origin. -/
@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal
namespace Mazya
variable {n : ℕ}

private theorem signum_integrable : Integrable (@unitSignum n) := by
  unfold unitSignum
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
    measurable_direction.aestronglyMeasurable (Eventually.of_forall norm_direction_le_one)

private theorem signum_l1_le : (∫ x : Domain n, ‖unitSignum x‖) ≤ volume.real (ball 0 1 : Set (Domain n)) := by
  calc
    _ ≤ ∫ x : Domain n, (ball 0 1).indicator (fun _ => (1:ℝ)) x := by
      apply integral_mono signum_integrable.norm
        ((integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
      intro x
      by_cases hx : x ∈ ball (0 : Domain n) 1
      · simpa [hx] using norm_unitSignum_le_one x
      · simp [unitSignum, hx]
    _ = _ := by rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]

private theorem signum_large_shift (y : Domain n) : (∫ x, ‖unitSignum (x-y) - unitSignum x‖) ≤
    2 * volume.real (ball (0 : Domain n) 1) := by
  have hi := signum_integrable.comp_sub_right y
  calc
    _ ≤ ∫ x, ‖unitSignum (x-y)‖ + ‖unitSignum x‖ :=
      integral_mono (hi.sub signum_integrable).norm (hi.norm.add signum_integrable.norm)
        (fun x => norm_sub_le _ _)
    _ = 2 * ∫ x : Domain n, ‖unitSignum x‖ := by
      rw [integral_add hi.norm signum_integrable.norm]
      simp only [sub_eq_add_neg]
      rw [integral_add_right_eq_self (fun x : Domain n => ‖unitSignum x‖) (-y)]
      ring
    _ ≤ _ := by gcongr; exact signum_l1_le

private theorem decompose_translation (x y : Domain n) :
    ‖unitSignum (x-y) - unitSignum x‖ ≤
      (ball 0 1).indicator (fun z => ‖direction (z-y) - direction z‖) x +
      (ball 0 (1+‖y‖) \ ball 0 (1-‖y‖)).indicator (fun _ => (1:ℝ)) x := by
  let B := ball (0 : Domain n) 1
  let S := ball (0 : Domain n) (1+‖y‖) \ ball 0 (1-‖y‖)
  change _ ≤ B.indicator _ x + S.indicator _ x
  have hs0 : 0 ≤ S.indicator (fun _ => (1:ℝ)) x := indicator_nonneg (fun _ _ => zero_le_one) x
  have htriangle : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  have hdist := norm_sub_le x y
  by_cases hx : x ∈ B <;> by_cases hv : x-y ∈ B
  · simpa only [unitSignum, ← show B = ball 0 1 from rfl, indicator_of_mem hx,
      indicator_of_mem hv] using le_add_of_nonneg_right (a := ‖direction (x-y) - direction x‖) hs0
  · have hs : x ∈ S := by
      simp only [B, mem_ball_zero_iff] at hx hv
      simp only [S, Set.mem_sdiff, mem_ball_zero_iff]
      exact ⟨by linarith [norm_nonneg y], by linarith⟩
    simp only [unitSignum, ← show B = ball 0 1 from rfl, indicator_of_mem hx,
      indicator_of_notMem hv, zero_sub, norm_neg, indicator_of_mem hs]
    linarith [norm_direction_le_one x, norm_nonneg (direction (x-y) - direction x)]
  · have hs : x ∈ S := by
      simp only [B, mem_ball_zero_iff] at hx hv
      simp only [S, Set.mem_sdiff, mem_ball_zero_iff]
      exact ⟨by linarith, by linarith [norm_nonneg y]⟩
    simpa only [unitSignum, ← show B = ball 0 1 from rfl, indicator_of_notMem hx,
      indicator_of_mem hv, sub_zero, indicator_of_mem hs, zero_add] using norm_direction_le_one (x-y)
  · simpa only [unitSignum, ← show B = ball 0 1 from rfl, indicator_of_notMem hx,
      indicator_of_notMem hv, sub_zero, norm_zero, zero_add] using hs0

private theorem split_translation (y : Domain n) :
    (∫ x, ‖unitSignum (x-y) - unitSignum x‖) ≤
    (∫ x in ball 0 1, ‖direction (x-y) - direction x‖) +
      volume.real (ball (0 : Domain n) (1+‖y‖) \ ball 0 (1-‖y‖)) := by
  let B := ball (0 : Domain n) 1
  let S := ball (0 : Domain n) (1+‖y‖) \ ball 0 (1-‖y‖)
  have hm : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hif : IntegrableOn (fun x : Domain n => ‖direction (x-y) - direction x‖) B := by
    apply (integrableOn_const (C := (2:ℝ)) measure_ball_lt_top.ne).mono'
    · exact ((measurable_direction.comp (measurable_id.sub measurable_const)).sub
        measurable_direction).norm.aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      simp only [Real.norm_eq_abs, abs_norm]
      linarith [norm_sub_le (direction (x-y)) (direction x), norm_direction_le_one x,
        norm_direction_le_one (x-y)]
  have his : IntegrableOn (fun _ : Domain n => (1:ℝ)) S :=
    integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
  calc
    _ ≤ ∫ x, B.indicator (fun z => ‖direction (z-y) - direction z‖) x +
          S.indicator (fun _ => (1:ℝ)) x :=
      integral_mono ((signum_integrable.comp_sub_right y).sub signum_integrable).norm
        ((hif.integrable_indicator measurableSet_ball).add (his.integrable_indicator hm))
        (fun x => decompose_translation x y)
    _ = _ := by rw [integral_add (hif.integrable_indicator measurableSet_ball)
      (his.integrable_indicator hm), integral_indicator measurableSet_ball, integral_indicator hm,
      setIntegral_const, smul_eq_mul, mul_one]

private theorem interior_highDim (hn : 1 < n) (y : Domain n) :
    (∫ x in ball 0 1, ‖direction (x-y) - direction x‖) ≤
      2 * ‖y‖ * ∫ x : Domain n in ball 0 1, ‖x‖⁻¹ := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrableOn_inv_norm_unit hn).const_mul _)
  have hz : ∀ᵐ x : Domain n ∂volume, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton _)
  filter_upwards [ae_restrict_of_ae hz] with x hx
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (norm_pos_iff.mpr hx)).2
  simpa [mul_comm, sub_sub_cancel_left] using direction_sub_mul_norm x (x-y)

private theorem norm_dim_one (x : Domain 1) : ‖x‖ = |x 0| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq]

private theorem direction_constant_dim_one (x y : Domain 1) (h : ‖y‖ < ‖x‖) :
    direction (x-y) = direction x := by
  simp only [norm_dim_one] at h
  ext i
  fin_cases i
  simp only [direction, PiLp.sub_apply, norm_dim_one]
  by_cases hx : 0 < x 0
  · have hd : 0 < x 0 - y 0 := by rw [abs_of_pos hx] at h; linarith [le_abs_self (y 0)]
    simp [abs_of_pos hx, abs_of_pos hd, hx.ne', hd.ne']
  · have hx' : x 0 < 0 := by
      rw [abs_of_nonpos (le_of_not_gt hx)] at h
      linarith [abs_nonneg (y 0)]
    have hd : x 0 - y 0 < 0 := by
      rw [abs_of_neg hx'] at h; linarith [neg_abs_le (y 0)]
    simp [abs_of_neg hx', abs_of_neg hd, hx'.ne]
    have hne : (↑(y 0) : ℂ) - ↑(x 0) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (by linarith : y 0 ≠ x 0)
    field_simp
    ring

private theorem interior_dim_one (y : Domain 1) :
    (∫ x in ball 0 1, ‖direction (x-y) - direction x‖) ≤
      (4 * volume.real (ball (0 : Domain 1) 1)) * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  have ht := norm_pos_iff.mpr hy
  let B := ball (0 : Domain 1) (2*‖y‖)
  let w := B.indicator (fun _ => (2:ℝ))
  have hw : Integrable w :=
    (integrableOn_const (C := (2 : ℝ)) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hw0 : ∀ x, 0 ≤ w x := indicator_nonneg (fun _ _ => by norm_num)
  calc
    _ ≤ ∫ x in ball (0 : Domain 1) 1, w x := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hw.integrableOn
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ B
      · change _ ≤ B.indicator _ x
        rw [indicator_of_mem hx]
        linarith [norm_sub_le (direction (x-y)) (direction x), norm_direction_le_one x,
          norm_direction_le_one (x-y)]
      · have hxy : ‖y‖ < ‖x‖ := by
          have := not_lt.mp (mt mem_ball_zero_iff.mpr hx)
          linarith
        simp [direction_constant_dim_one x y hxy, hw0]
    _ ≤ ∫ x, w x := setIntegral_le_integral hw (Eventually.of_forall hw0)
    _ = _ := by
      change (∫ x, B.indicator (fun _ => (2:ℝ)) x) = _
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      rw [volumeReal_ball (by decide) (r := 2*‖y‖) (by positivity), pow_one]
      ring

/-- An explicit finite constant controls the L¹ translation differences of
the actual (unnormalized) signum kernel in every positive dimension. -/
theorem signum_translation (hn : 0 < n) : ∃ C : ℝ≥0, ∀ y : Domain n,
    (∫⁻ x, ‖unitSignum (x-y) - unitSignum x‖ₑ) ≤ C * ‖y‖ₑ := by
  let V := volume.real (ball (0 : Domain n) 1)
  let S := (2*n*2^(n-1) : ℝ) * V
  have hI : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : Domain n,
      (∫ x in ball 0 1, ‖direction (x-y) - direction x‖) ≤ A * ‖y‖ := by
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h | h
    · subst n
      exact ⟨4 * _, mul_nonneg (by norm_num) ENNReal.toReal_nonneg, interior_dim_one⟩
    · refine ⟨2 * ∫ x : Domain n in ball 0 1, ‖x‖⁻¹, by positivity, fun y => ?_⟩
      exact (interior_highDim h y).trans_eq (by ring)
  obtain ⟨A, hA, hI⟩ := hI
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let C : ℝ≥0 := ⟨max (2*V) (A+S), le_max_of_le_left (by positivity)⟩
  refine ⟨C, fun y => ?_⟩
  have h : (∫ x, ‖unitSignum (x-y) - unitSignum x‖) ≤ (C : ℝ) * ‖y‖ := by
    by_cases ht : ‖y‖ ≤ 1
    · refine (split_translation y).trans ?_
      calc
        _ ≤ A * ‖y‖ + S * ‖y‖ :=
          add_le_add (hI y) (unitShell_volume hn (norm_nonneg _) ht)
        _ ≤ _ := by rw [← add_mul]; gcongr; exact le_max_right _ _
    · refine (signum_large_shift y).trans ?_
      calc
        2 * V ≤ 2 * V * ‖y‖ := le_mul_of_one_le_right (by positivity) (le_of_not_ge ht)
        _ ≤ _ := by gcongr; exact le_max_left _ _
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => ‖unitSignum (x-y) - unitSignum x‖)
      ((signum_integrable.comp_sub_right y).sub signum_integrable).norm
      (Eventually.of_forall fun _ => norm_nonneg _), ENNReal.ofReal_mul C.coe_nonneg] at h'
  simpa using h'

end Mazya
