module
public import Mazya.Reconstruction
public import Mazya.PositiveTest
public import Mazya.Embedding
import Mathlib.Tactic

/-! # A bandlimited test for nonnegative functions

The inner product against a test supported in the unit frequency ball
only sees the low projection. Positivity turns a lower bound on a spatial
ball into a lower bound for the inhomogeneous Besov seminorm.
-/
@[expose] public noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter
open scoped SchwartzMap ENNReal FourierTransform ComplexInnerProductSpace
namespace Mazya
variable {n : ℕ} {φ : ℝ → ℝ}

theorem inner_lowPass (hφ : IsCutoff φ) (w : 𝓢(Domain n, ℂ))
    (hw : ∀ ξ, 1 < ‖ξ‖ → (𝓕 w) ξ = 0) (g : L2 n) :
    ⟪w.toLp 2 volume, g⟫ = ⟪w.toLp 2 volume, multiplier (lowPass hφ 0) g⟫ := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq (w.toLp 2 volume) (multiplier _ g),
    SchwartzMap.toLp_fourier_eq, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(𝓕 w).coeFn_toLp 2 volume, fourier_multiplier_ae (lowPass hφ 0) g] with ξ h₁ h₂
  rw [h₁, h₂]
  by_cases hξ : ‖ξ‖ ≤ 1
  · simp [lowPass_apply, hφ.one _ hξ]
  · simp [hw _ (lt_of_not_ge hξ)]

private theorem weighted_inner_ae (w : 𝓢(Domain n, ℂ)) (g : L2 n)
    (hw : ∀ x, w x = (‖w x‖ : ℂ)) :
    (fun x ↦ RCLike.re (⟪(w.toLp 2 volume) x, g x⟫ : ℂ)) =ᵐ[volume]
      fun x ↦ ‖w x‖ * (g x).re := by
  filter_upwards [w.coeFn_toLp 2 volume] with x hx
  rw [hx, hw x]
  simp [mul_comm]

theorem test_lower_le_besov (hφ : IsCutoff φ) (g : L2 n) (hg : besovNorm φ g < ⊤)
    (w : 𝓢(Domain n, ℂ)) (hw : ∀ x, w x = (‖w x‖ : ℂ))
    (hs : ∀ ξ, 1 < ‖ξ‖ → (𝓕 w) ξ = 0) {L : ℝ}
    (hp : ∀ᵐ x ∂volume, 0 ≤ (g x).re)
    (hball : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Domain n) 1 → L ≤ (g x).re) :
    L * (∫ x in Metric.ball (0 : Domain n) 1, ‖w x‖) ≤
      (besovNorm φ g).toReal * (∫ x, ‖w x‖) := by
  let P := multiplier (lowPass hφ 0) g
  have hweight (u : L2 n) : Integrable (fun x ↦ ‖w x‖ * (u x).re) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (w.toLp 2 volume) u).re.congr (weighted_inner_ae w u hw)
  have hid (u : L2 n) : RCLike.re (⟪w.toLp 2 volume, u⟫ : ℂ) =
      ∫ x, ‖w x‖ * (u x).re := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (weighted_inner_ae w u hw)
  have hproj : (P : Domain n → ℂ) =ᵐ[volume] projection (lowSymbol φ) g := by
    convert multiplier_ae_projection (lowPass hφ 0) g using 2
    funext ξ
    simp [lowPass_apply, lowSymbol]
  have hess : ∀ᵐ x ∂volume, ‖P x‖ₑ ≤ besovNorm φ g := by
    filter_upwards [hproj, ae_le_eLpNormEssSup (f := projection (lowSymbol φ) g) (μ := volume)]
      with x hx hle
    rw [hx]
    exact (hle.trans eLpNormEssSup_le_eLpNorm_top).trans le_self_add
  calc
    _ = ∫ x in Metric.ball (0 : Domain n) 1, ‖w x‖ * L := by rw [integral_mul_const, mul_comm]
    _ ≤ ∫ x in Metric.ball (0 : Domain n) 1, ‖w x‖ * (g x).re := by
      apply setIntegral_mono_on_ae (w.integrable.norm.mul_const L).integrableOn (hweight g).integrableOn
        Metric.isOpen_ball.measurableSet
      filter_upwards [hball] with x hx hmem
      exact mul_le_mul_of_nonneg_left (hx hmem) (norm_nonneg _)
    _ ≤ ∫ x, ‖w x‖ * (g x).re := setIntegral_le_integral (hweight g)
      (hp.mono fun x hx ↦ mul_nonneg (norm_nonneg _) hx)
    _ = ∫ x, ‖w x‖ * (P x).re := by rw [← hid, ← hid, inner_lowPass hφ w hs g]
    _ ≤ ∫ x, ‖w x‖ * (besovNorm φ g).toReal := by
      apply integral_mono_ae (hweight P) (w.integrable.norm.mul_const _)
      filter_upwards [hess] with x hx
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (Complex.re_le_norm _).trans (by simpa using ENNReal.toReal_mono hg.ne hx)
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- A uniform bound for all nonnegative outputs which dominate a constant on
the unit ball. Only the dimension enters the choice of the averaging test. -/
theorem ball_lower_le_besov (hφ : IsCutoff φ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (g : L2 n) (L : ℝ), besovNorm φ g < ⊤ →
      (∀ᵐ x ∂volume, 0 ≤ (g x).re) →
      (∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Domain n) 1 → L ≤ (g x).re) →
      L ≤ A * (besovNorm φ g).toReal := by
  obtain ⟨w,hw,hs,hpos⟩ := exists_positive_bandlimited_test n
  let a := ∫ x in Metric.ball (0 : Domain n) 1, ‖w x‖
  let b := ∫ x, ‖w x‖
  have ha : 0 < a := hpos
  have hab : a ≤ b := setIntegral_le_integral w.integrable.norm
    (.of_forall fun _ ↦ norm_nonneg _)
  refine ⟨b/a, div_pos (ha.trans_le hab) ha, ?_⟩
  intro g L hg hp hb
  have h : L*a ≤ (besovNorm φ g).toReal * b := test_lower_le_besov hφ g hg w hw hs hp hb
  calc
    L ≤ ((besovNorm φ g).toReal * b)/a := (le_div_iff₀ ha).2 h
    _ = _ := by ring

end Mazya
