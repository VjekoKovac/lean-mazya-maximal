module

public import Mazya.Definitions
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic

/-! A nonnegative Schwartz test with frequency support inside the low band.
It is the inverse transform of the convolution of a real even frequency bump
with itself. Its value at zero is the square of the bump's positive integral. -/

@[expose] public noncomputable section

open MeasureTheory Complex Set
open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
namespace Mazya

theorem exists_positive_bandlimited_test (n : ℕ) :
    ∃ w : 𝓢(Domain n, ℂ), (∀ x, w x = (‖w x‖ : ℂ)) ∧
      (∀ ξ, 1 < ‖ξ‖ → (𝓕 w) ξ = 0) ∧ 0 < ∫ x in Metric.ball (0 : Domain n) 1, ‖w x‖ := by
  let b : ContDiffBump (0 : Domain n) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let h : 𝓢(Domain n, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let H := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) h h
  let w := 𝓕⁻ H
  have hr (x : Domain n) : conj ((𝓕 h) x) = (𝓕 h) x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
    let F (y : Domain n) : ℂ := 𝐞 (-inner ℝ y x) • h y
    change (∫ y, conj (F y)) = ∫ y, F y
    refine (integral_congr_ae <| Filter.Eventually.of_forall (fun y => ?_)).trans
      (integral_neg_eq_self F volume)
    change conj (𝐞 (-inner ℝ y x) • (b y : ℂ)) = 𝐞 (-inner ℝ (-y) x) • (b (-y) : ℂ)
    simp only [b.neg, inner_neg_left, neg_neg, Circle.smul_def, smul_eq_mul, map_mul,
      Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv, inv_inv]
  have hform (x : Domain n) : w x = (‖(𝓕 h) (-x)‖^2 : ℝ) := by
    change (𝓕 H) (-x) = _
    rw [show H = SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) h h from rfl,
      SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply', Complex.sq_norm, ← Complex.mul_conj, hr]
  refine ⟨w, fun x => ?_, fun ξ hξ => ?_, ?_⟩
  · rw [hform, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  · change 𝓕 (𝓕⁻ H) ξ = 0
    rw [FourierTransform.fourier_fourierInv_eq]
    change SchwartzMap.convolution _ h h ξ = 0
    rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    have hfar : 1 / 4 ≤ ‖y‖ ∨ 1 / 4 ≤ ‖ξ-y‖ := by
      by_contra! h'
      have htri := norm_add_le (ξ-y) y
      rw [sub_add_cancel] at htri
      linarith
    have hz (z : Domain n) (hz : 1/4 ≤ ‖z‖) : h z = 0 := by
      change (b z : ℂ) = 0
      rw [b.zero_of_le_dist (by simpa [b] using hz), Complex.ofReal_zero]
    rcases hfar with hleft|hright
    · simp [hz y hleft]
    · simp [hz (ξ-y) hright]
  · have hh0 : (𝓕 h) 0 ≠ 0 := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
      change (∫ y : Domain n, (b y : ℂ)) ≠ 0
      rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
      exact b.integral_pos.ne'
    have h0 : ‖w 0‖ ≠ 0 := by simpa [hform] using hh0
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (.of_forall fun _ => norm_nonneg _) w.integrable.norm.integrableOn).2
    apply IsOpen.measure_pos volume (w.continuous.norm.isOpen_support.inter Metric.isOpen_ball)
    exact ⟨0, h0, Metric.mem_ball_self one_pos⟩

end Mazya
