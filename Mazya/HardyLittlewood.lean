module

public import Mazya.Covering
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # The Hardy–Littlewood estimate used in §2

A Vitali covering bounds the distribution of the uncentered maximal function
at height 2t by the L¹ mass of the input above t. Integrating that estimate
in t gives the L² bound. The uncentered averages dominate centered averages.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

namespace Mazya.HardyLittlewood

variable {n : ℕ}

/-- Uncentered ball maximal function of a nonnegative input. -/
def uncentered (u : Domain n → ℝ≥0∞) (x : Domain n) : ℝ≥0∞ :=
  ⨆ b : Domain n × ℝ, (ball b.1 b.2).indicator (fun _ => ⨍⁻ y in ball b.1 b.2, u y) x

theorem average_le_uncentered (u : Domain n → ℝ≥0∞) {x : Domain n} {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in ball x r, u y) ≤ uncentered u x := by
  simpa [uncentered, mem_ball_self hr] using (le_iSup (f := fun b : Domain n × ℝ =>
    (ball b.1 b.2).indicator (fun _ => ⨍⁻ y in ball b.1 b.2, u y) x) (x, r))

/-- Lower semicontinuity follows from using open balls in the uncentered supremum.
This argument follows the Carleson project's HardyLittlewood module. -/
theorem lsc_uncentered (u : Domain n → ℝ≥0∞) : LowerSemicontinuous (uncentered u) := by
  intro x s hs
  obtain ⟨b, hb⟩ := lt_iSup_iff.mp hs
  have hx : x ∈ ball b.1 b.2 := mem_of_indicator_ne_zero (bot_le.trans_lt hb).ne'
  rw [indicator_of_mem hx] at hb
  apply eventually_of_mem (isOpen_ball.mem_nhds hx)
  intro y hy
  apply hb.trans_le (le_trans _ (le_iSup (f := fun b : Domain n × ℝ =>
    (ball b.1 b.2).indicator (fun _ => ⨍⁻ z in ball b.1 b.2, u z) y) b))
  simp [hy]

/-- The tail of the input used in the strong-type proof. -/
def tail (u : Domain n → ℝ≥0∞) (t : ℝ≥0∞) (x : Domain n) : ℝ≥0∞ :=
  if t < u x then u x else 0

/-- Uniform distribution estimate at twice a threshold, localized to large input values. -/
theorem weak_tail [NeZero n] (u : Domain n → ℝ≥0∞) (t : ℝ≥0∞) :
    t * volume {x | t + t < uncentered u x} ≤
      4 ^ n * ∫⁻ x, tail u t x := by
  classical
  let good : Set (Domain n × ℝ) := {b | t * volume (ball b.1 b.2) ≤ ∫⁻ x in ball b.1 b.2, tail u t x}
  refine le_trans (mul_right_mono (measure_mono (t := ⋃ b ∈ good, ball b.1 b.2) ?_))
    (measure_biUnion_le_lintegral good t (tail u t) (fun _ h => h))
  intro x hx
  change t + t < ⨆ b : Domain n × ℝ, (ball b.1 b.2).indicator (fun _ => ⨍⁻ y in ball b.1 b.2, u y) x at hx
  obtain ⟨b, hb⟩ := lt_iSup_iff.mp hx
  have hx : x ∈ ball b.1 b.2 := mem_of_indicator_ne_zero (bot_le.trans_lt hb).ne'
  rw [indicator_of_mem hx] at hb
  refine mem_iUnion₂.mpr ⟨b, ?_, hx⟩
  have hball := (measure_ball_pos volume b.1 (nonempty_ball.mp ⟨x, hx⟩)).ne'
  have hle : (⨍⁻ z in ball b.1 b.2, u z) ≤ t + (⨍⁻ z in ball b.1 b.2, tail u t z) := by
    calc
      _ ≤ ⨍⁻ z in ball b.1 b.2, t + tail u t z := by
        apply laverage_mono_ae
        exact Eventually.of_forall fun z => by by_cases h : t < u z <;> simp [tail, not_lt.mp, *]
      _ = _ := by
        simp only [setLAverage_eq, lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
        rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hball measure_ball_lt_top.ne]
  have h : t ≤ ⨍⁻ z in ball b.1 b.2, tail u t z := by
    by_contra! h
    exact (not_lt_of_ge (hle.trans (add_le_add_right h.le _))) hb
  exact ENNReal.mul_le_of_le_div (by simpa [setLAverage_eq] using h)

/-- Integrating the truncated L¹ mass of the input over thresholds gives its second moment. -/
theorem layer_tail (u : Domain n → ℝ) (hu : Measurable u) :
    (∫⁻ t : ℝ in Ioi 0, ∫⁻ x, tail (fun z => ENNReal.ofReal (u z)) (ENNReal.ofReal t) x) =
      ∫⁻ x, (ENNReal.ofReal (u x)) ^ 2 := by
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro x
    calc
      _ = ∫⁻ t : ℝ, (Ioo 0 (u x)).indicator (fun _ => ENNReal.ofReal (u x)) t := by
        rw [← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr
        intro t
        by_cases ht : 0 < t
        · simp [indicator, ht, tail, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
        · simp [indicator, ht, mem_Ioi, mem_Ioo]
      _ = _ := by
        rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero, sq]
  · apply Measurable.aemeasurable
    apply Measurable.ite
    · exact measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
        (ENNReal.measurable_ofReal.comp (hu.comp measurable_snd))
    · exact ENNReal.measurable_ofReal.comp (hu.comp measurable_snd)
    · exact measurable_const

/-- If twice a nonnegative function g is dominated by the maximal function of u,
then its second moment is bounded by 2·4ⁿ times the second moment of u. -/
theorem second_moment_of_le [NeZero n] (u g : Domain n → ℝ) (hu : Measurable u) (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x)
    (hle : ∀ x, ENNReal.ofReal (g x) + ENNReal.ofReal (g x) ≤
      uncentered (fun z => ENNReal.ofReal (u z)) x) :
    (∫⁻ x, (ENNReal.ofReal (g x))^2) ≤
    2 * 4^n * ∫⁻ x, (ENNReal.ofReal (u x))^2 := by
  have hc := lintegral_rpow_eq_lintegral_meas_lt_mul volume (Eventually.of_forall hg0)
    hg.aemeasurable (p := 2) (by norm_num)
  simp only [Real.rpow_two, ENNReal.ofReal_pow (hg0 _), ENNReal.ofReal_ofNat,
    show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hc
  rw [hc, mul_assoc, ← layer_tail u hu]
  apply mul_right_mono
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  rw [mul_comm]
  refine le_trans (mul_right_mono (measure_mono ?_)) (weak_tail _ _)
  intro x hx
  have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)).2 hx
  exact (ENNReal.add_lt_add h h).trans_le (hle x)

/-- Strong L² estimate in second-moment form, valid even if an intermediate
supremum is infinite at exceptional points. -/
theorem uncentered_second_moment [NeZero n] (u : Domain n → ℝ) (hu : Measurable u) :
    (∫⁻ x, (uncentered (fun z => ENNReal.ofReal (u z)) x)^2) ≤
      (8 * 4^n) * ∫⁻ x, (ENNReal.ofReal (u x))^2 := by
  let H := uncentered (fun z => ENNReal.ofReal (u z))
  have hH : Measurable H := (lsc_uncentered _).measurable
  let cap (k : ℕ) (x : Domain n) : ℝ≥0∞ := min (H x) k
  have hcap (k : ℕ) : Measurable (cap k) := hH.min measurable_const
  have hfinite (k : ℕ) (x : Domain n) : cap k x ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (min_le_right (H x) k)
  have hsup (x : Domain n) : (H x)^2 = ⨆ k, (cap k x)^2 := by
    have he : H x = ⨆ k, cap k x := by
      change H x = ⨆ k : ℕ, H x ⊓ (k : ℝ≥0∞)
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [← ENNReal.rpow_natCast, he, ENNReal.iSup_rpow_of_pos (by norm_num)]
    simp
  change (∫⁻ x, (H x)^2) ≤ _
  simp_rw [hsup]
  rw [lintegral_iSup (fun k => (hcap k).pow_const _) (fun i j hij x =>
    pow_le_pow_left' (min_le_min_left _ (Nat.cast_le.mpr hij)) _)]
  apply iSup_le
  intro k
  let g (x : Domain n) := (cap k x).toReal / 2
  have he (x : Domain n) : ENNReal.ofReal (g x) + ENNReal.ofReal (g x) = cap k x := by
    rw [← ENNReal.ofReal_add (by dsimp [g]; positivity) (by dsimp [g]; positivity)]
    simp [g, ENNReal.ofReal_toReal (hfinite k x)]
  have hsq (x : Domain n) : (cap k x)^2 = 4 * (ENNReal.ofReal (g x))^2 := by
    rw [← he, ← two_mul, mul_pow]
    norm_num
  simp_rw [hsq]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  calc
    _ ≤ 4 * ((2 * 4^n) * ∫⁻ x, (ENNReal.ofReal (u x))^2) := by
      apply mul_right_mono
      exact second_moment_of_le u g hu ((hcap k).ennreal_toReal.div_const _) (fun x => by dsimp [g]; positivity)
        fun x => (he x).trans_le (min_le_left _ _)
    _ = _ := by ring

end Mazya.HardyLittlewood
