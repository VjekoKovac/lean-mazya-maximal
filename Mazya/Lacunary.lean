module

public import Mazya.Oscillation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# The lacunary sine polynomial

In the lower bound for the sharp maximal function, Kovač invokes a theorem on
lacunary series from Zygmund. For the particular frequencies in this paper the
needed lower bound follows directly from second and fourth moments. Translation
by a quarter period reverses the sign of the first sine and leaves all the
higher frequencies unchanged. This gives short recursions for both moments.
-/

open MeasureTheory Real
open scoped Interval BigOperators

@[expose] public section
noncomputable section

namespace Mazya.Lacunary

/-- The first sine in the paper's lacunary series has frequency two. -/
def wave (x : ℝ) : ℝ := sin (4 * π * x)

/-- Removing the lowest frequency gives the previous polynomial at twice the argument. -/
def sineSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | N + 1, x => wave x + sineSum N (2*x)

theorem sineSum_eq_sum (N : ℕ) (x : ℝ) :
    sineSum N x = ∑ k ∈ Finset.range N, sin (2*π * 2^(k+1) * x) := by
  induction N generalizing x with
  | zero => simp [sineSum]
  | succ N ih =>
    rw [sineSum, ih, Finset.sum_range_succ']
    rw [add_comm (wave x)]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro k hk
      congr 1
      ring
    · unfold wave
      congr 1
      ring

@[continuity, fun_prop] theorem continuous_wave : Continuous wave := by unfold wave; fun_prop

@[continuity, fun_prop] theorem continuous_sineSum (N : ℕ) : Continuous (sineSum N) := by
  induction N with
  | zero => exact continuous_const
  | succ N ih => exact continuous_wave.add (ih.comp (continuous_const.mul continuous_id))

theorem sineSum_neg (N : ℕ) (x : ℝ) : sineSum N (-x) = -sineSum N x := by
  induction N generalizing x with
  | zero => simp [sineSum]
  | succ N ih => simp [sineSum, wave, mul_neg, ih, add_comm]

private theorem wave_quarter (x : ℝ) : wave (x + 1/4) = -wave x := by
  unfold wave
  rw [show 4 * π * (x + 1/4) = 4 * π * x + π by ring, sin_add_pi]

theorem sineSum_halfPeriodic (N : ℕ) : Function.Periodic (sineSum N) (1/2 : ℝ) := by
  induction N with
  | zero => exact fun _ => rfl
  | succ N ih =>
    intro x
    have h := ih.nat_mul 2 (2*x)
    change wave (x+1/2) + sineSum N (2*(x+1/2)) = wave x + sineSum N (2*x)
    rw [show 2*(x+1/2) = 2*x+↑(2:ℕ)*(1/2) by norm_num; ring, h]
    unfold wave
    rw [show 4*π*(x+1/2) = 4*π*x + 2*π by ring, sin_add_two_pi]

theorem sineSum_periodic (N : ℕ) : Function.Periodic (sineSum N) 1 := by
  convert (sineSum_halfPeriodic N).nat_mul 2 using 1; norm_num

/-- Integral over a full period, whose length is one. -/
private def avg (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x

private theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g :=
  intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

private theorem avg_mul (c : ℝ) (f : ℝ → ℝ) :
    avg (fun x => c*f x) = c*avg f := intervalIntegral.integral_const_mul _ _

private theorem avg_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  intervalIntegral.integral_mono (by norm_num) (hf.intervalIntegrable ..) (hg.intervalIntegrable ..) h

private theorem avg_translate {f : ℝ → ℝ} (hp : Function.Periodic f 1) (t : ℝ) :
    avg (fun x => f (x+t)) = avg f := by
  unfold avg
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hp.intervalIntegral_add_eq t 0

private theorem avg_double {f : ℝ → ℝ} (hp : Function.Periodic f 1) (hf : Continuous f) :
    avg (fun x => f (2*x)) = avg f := by
  have h := hp.intervalIntegral_add_zsmul_eq 2 0 (fun a b => hf.intervalIntegrable a b)
  have h' := intervalIntegral.mul_integral_comp_mul_left (a:=0) (b:=1) (f:=f) 2
  norm_num at h
  simp only [mul_zero, mul_one] at h'
  unfold avg
  linarith

private theorem avg_wave_sq : avg (fun x => wave x ^ 2) = 1/2 := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (a:=0) (b:=1) (f:=fun u => sin u ^ 2) (4*π)
  have hs : sin (4*π) = 0 := by simpa using sin_nat_mul_pi 4
  simp [integral_sin_sq, hs] at h
  unfold avg wave
  apply (mul_left_cancel₀ (a:=4*π) (by positivity : 4*π ≠ 0))
  linarith

private theorem avg_pair (N k : ℕ) :
    2*avg (fun x => sineSum (N+1) x ^ k) =
    avg (fun x => (wave x + sineSum N (2*x))^k + (-wave x + sineSum N (2*x))^k) := by
  let f := fun x => sineSum (N+1) x ^ k
  have hcont : Continuous f := (continuous_sineSum _).pow _
  have hp : Function.Periodic f 1 := fun x => congrArg (· ^ k) (sineSum_periodic _ x)
  have hshift := avg_translate hp (1/4)
  have hpoint (x : ℝ) :
      f (x+1/4) = (-wave x + sineSum N (2*x))^k := by
    dsimp [f, sineSum]
    rw [wave_quarter, show 2*(x+1/4) = 2*x+1/2 by ring, sineSum_halfPeriodic N]
  calc
    2 * avg f = avg f + avg (fun x => f (x+1/4)) := by rw [hshift]; ring
    _ = avg (fun x => f x + f (x+1/4)) :=
      (avg_add hcont (hcont.comp (continuous_id.add continuous_const))).symm
    _ = _ := by
      apply congrArg avg
      funext x
      rw [hpoint]
      rfl

private theorem avg_double_pow (N k : ℕ) :
    avg (fun x => sineSum N (2*x)^k) = avg (fun x => sineSum N x^k) :=
  avg_double (f := fun x => sineSum N x ^ k)
    (fun x => congrArg (· ^ k) (sineSum_periodic N x)) ((continuous_sineSum N).pow k)

/-- Exact second moment, corresponding to the orthogonality calculation in Section 3. -/
theorem second_moment (N : ℕ) : (∫ x in (0:ℝ)..1, sineSum N x ^ 2) = (N:ℝ)/2 := by
  change avg _ = _
  induction N with
  | zero => simp [avg, sineSum]
  | succ N ih =>
    have h := avg_pair N 2
    have hp (x : ℝ) : (wave x + sineSum N (2*x))^2 + (-wave x + sineSum N (2*x))^2 =
        2 * (wave x^2 + sineSum N (2*x)^2) := by ring
    simp_rw [hp] at h
    rw [avg_mul, avg_add (f:=fun x => wave x^2) (g:=fun x => sineSum N (2*x)^2) (by fun_prop) (by fun_prop),
      avg_wave_sq, avg_double_pow, ih] at h
    push_cast
    linarith

/-- The fourth moment grows at most quadratically. -/
theorem fourth_moment (N : ℕ) : (∫ x in (0:ℝ)..1, sineSum N x ^ 4) ≤ 2*(N:ℝ)^2 := by
  change avg _ ≤ _
  induction N with
  | zero => simp [avg, sineSum]
  | succ N ih =>
    have h := avg_pair N 4
    have hc : Continuous (fun x : ℝ => sineSum N (2*x)) :=
      (continuous_sineSum N).comp (continuous_const.mul continuous_id)
    have hw : ∀ x, (wave x)^2 ≤ 1 := by
      intro x
      exact (sq_le_one_iff_abs_le_one _).mpr (abs_sin_le_one _)
    have bound := avg_le
      (f := fun x => (wave x + sineSum N (2*x))^4 + (-wave x + sineSum N (2*x))^4)
      (g := fun x => 2*(sineSum N (2*x)^4 + (6*sineSum N (2*x)^2 + 1)))
      (by fun_prop) (by fun_prop) (fun x => by
        have h1 := hw x
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (sineSum N (2*x)))
        have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (wave x))
        nlinarith)
    rw [← h, avg_mul, avg_add (f:=fun x => sineSum N (2*x)^4) (g:=fun x => 6*sineSum N (2*x)^2 + 1) (by fun_prop) (by fun_prop),
        avg_add (f:=fun x => 6*sineSum N (2*x)^2) (g:=fun _ => 1) (by fun_prop) continuous_const,
        avg_mul, avg_double_pow, avg_double_pow] at bound
    have h2 : avg (fun x => sineSum N x ^ 2) = (N:ℝ)/2 := second_moment N
    have h1 : avg (fun _ => 1) = 1 := by simp [avg]
    rw [h1, h2] at bound
    push_cast
    nlinarith only [bound, ih, (show 0 ≤ (N:ℝ) by positivity)]

private theorem truncate_sq (s y : ℝ) (hs : 0 ≤ s) :
    16*s^2*y^2 ≤ 64*s^3*|y| + y^4 := by
  by_cases h : |y| ≤ 4*s
  · have h1 := mul_le_mul_of_nonneg_right h (abs_nonneg y)
    rw [← sq, sq_abs] at h1
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16*s^2 by positivity),
      sq_nonneg (y^2)]
  · have h1 := mul_self_le_mul_self (show 0 ≤ 4*s by positivity) (le_of_not_ge h)
    rw [← sq |y|, sq_abs] at h1
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg y),
      show 0 ≤ 64*s^3*|y| by positivity]

/-- A quantitative substitute for the cited lacunary series theorem on these frequencies. -/
theorem first_moment_lower (N : ℕ) :
    sqrt N / 16 ≤ ∫ x in (0:ℝ)..1, |sineSum N x| := by
  change sqrt N / 16 ≤ avg _
  rcases N.eq_zero_or_pos with rfl | hn
  · simp [avg, sineSum]
  let s := sqrt N
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : (N:ℝ) = s^2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
  have h := avg_le
    (f:=fun x => (16*s^2) * (sineSum N x)^2)
    (g:=fun x => (64*s^3) * |sineSum N x| + (sineSum N x)^4)
    (by fun_prop) (by fun_prop) (fun x => truncate_sq s _ hs.le)
  have h2 : avg (fun x => sineSum N x ^ 2) = (N:ℝ)/2 := second_moment N
  have h4 : avg (fun x => sineSum N x ^ 4) ≤ 2*(N:ℝ)^2 := fourth_moment N
  rw [avg_mul, avg_add (f:=fun x => (64*s^3)*|sineSum N x|) (g:=fun x => sineSum N x^4) (by fun_prop) (by fun_prop), avg_mul, h2, hsq] at h
  rw [hsq] at h4
  change s/16 ≤ _
  by_contra! hlt
  nlinarith only [h, h4, mul_lt_mul_of_pos_left hlt (show 0 < 64*s^3 by positivity),
    sq_nonneg (s^2)]

/-- Subtracting any constant and translating the unit interval preserves the lower estimate.
This is the one-dimensional oscillation estimate used on a cylinder in a unit ball. -/
theorem osc_lower (N : ℕ) (a t : ℝ) :
    sqrt N / 16 ≤ ∫ x in t..t+1, |sineSum N x-a| := by
  exact (first_moment_lower N).trans (Mazya.odd_periodic_deviation _ (continuous_sineSum N)
    (sineSum_periodic N) (sineSum_neg N) a t)

end Mazya.Lacunary
