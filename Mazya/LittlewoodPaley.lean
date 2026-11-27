module

public import Mazya.Definitions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # The Littlewood–Paley multipliers in the introduction

The plateau at the origin makes the radial multipliers smooth even there.
We apply Mathlib's compact-support embedding into Schwartz space and its
inverse Fourier transform on Schwartz space to obtain the kernels. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology

namespace Mazya

variable {n : ℕ} {φ : ℝ → ℝ}

/-- The cutoff hypotheses in the introduction can all be met simultaneously. -/
theorem exists_cutoff : ∃ φ : ℝ → ℝ, IsCutoff φ := by
  refine ⟨fun t => Real.smoothTransition (2 - t), ?_⟩
  constructor
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  · intro s t hst
    exact Real.smoothTransition.monotone (sub_le_sub_left hst _)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The partial sum of the multiplier partition telescopes exactly. -/
theorem symbol_telescoping (φ : ℝ → ℝ) (m : ℕ) (ξ : Domain n) :
    lowSymbol φ ξ + ∑ k ∈ Finset.range m, bandSymbol φ k ξ =
      (φ (‖ξ‖ / 2 ^ m) : ℂ) := by
  induction m with
  | zero => simp [lowSymbol]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    simp [bandSymbol]

/-- For each frequency the finite partition is eventually identically one. -/
theorem symbol_partition (hφ : IsCutoff φ) (ξ : Domain n) :
    ∀ᶠ m : ℕ in atTop, lowSymbol φ ξ + ∑ k ∈ Finset.range m, bandSymbol φ k ξ = 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖ξ‖ (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [symbol_telescoping, hφ.one]
  · simp
  · apply (div_le_one (by positivity)).2
    exact hm.le.trans (pow_le_pow_right₀ (by norm_num) hj)

/-- A positive rescaling of the cutoff defines a Schwartz multiplier. -/
theorem scaledSymbol_schwartz (hφ : IsCutoff φ) {a : ℝ} (ha : 0 < a) :
    ∃ m : 𝓢(Domain n, ℂ), (m : Domain n → ℂ) = fun ξ => (φ (‖ξ‖ / a) : ℂ) := by
  have hC : HasCompactSupport (fun ξ : Domain n => (φ (‖ξ‖ / a) : ℂ)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Domain n) (2 * a))
    intro ξ hξ
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    simp [hφ.zero _ ((le_div_iff₀ ha).2 hξ.le)]
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Domain n => (φ (‖ξ‖ / a) : ℂ)) := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Domain n) ha] with ξ hξ
      simp only [Metric.mem_ball, dist_zero_right] at hξ
      simp [hφ.one _ ((div_le_one ha).2 hξ.le)]
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (hφ.smooth.contDiffAt.comp x ((contDiffAt_norm ℝ hx).div_const a))
  exact ⟨hC.toSchwartzMap hD, rfl⟩

theorem lowSymbol_schwartz (hφ : IsCutoff φ) :
    ∃ m : 𝓢(Domain n, ℂ), (m : Domain n → ℂ) = lowSymbol φ := by
  obtain ⟨m, hm⟩ := scaledSymbol_schwartz (n := n) hφ (a := 1) zero_lt_one
  refine ⟨m, ?_⟩
  funext ξ
  simpa [lowSymbol] using congrFun hm ξ

theorem bandSymbol_schwartz (hφ : IsCutoff φ) (k : ℕ) :
    ∃ m : 𝓢(Domain n, ℂ), (m : Domain n → ℂ) = bandSymbol φ k := by
  obtain ⟨hi, hhi⟩ := scaledSymbol_schwartz (n := n) hφ (a := 2^(k+1)) (by positivity)
  obtain ⟨lo, hlo⟩ := scaledSymbol_schwartz (n := n) hφ (a := 2^k) (by positivity)
  refine ⟨hi - lo, ?_⟩
  funext ξ
  change hi ξ - lo ξ = _
  rw [congrFun hhi, congrFun hlo]
  simp [bandSymbol]

/-- The inverse transform defining the low-frequency kernel is a Schwartz function. -/
theorem lowKernel_schwartz (hφ : IsCutoff φ) :
    ∃ H : 𝓢(Domain n, ℂ), (H : Domain n → ℂ) = 𝓕⁻ (lowSymbol φ) := by
  obtain ⟨m, hm⟩ := lowSymbol_schwartz (n := n) hφ
  exact ⟨𝓕⁻ m, hm ▸ SchwartzMap.fourierInv_coe m⟩

/-- Every high-frequency kernel is a Schwartz function. -/
theorem bandKernel_schwartz (hφ : IsCutoff φ) (k : ℕ) :
    ∃ H : 𝓢(Domain n, ℂ), (H : Domain n → ℂ) = 𝓕⁻ (bandSymbol φ k) := by
  obtain ⟨m, hm⟩ := bandSymbol_schwartz (n := n) hφ k
  exact ⟨𝓕⁻ m, hm ▸ SchwartzMap.fourierInv_coe m⟩

theorem lowKernel_integrable (hφ : IsCutoff φ) : Integrable (𝓕⁻ (@lowSymbol n φ)) := by
  obtain ⟨H, hH⟩ := lowKernel_schwartz (n := n) hφ
  rw [← hH]
  exact H.integrable

theorem bandKernel_integrable (hφ : IsCutoff φ) (k : ℕ) :
    Integrable (𝓕⁻ (@bandSymbol n φ k)) := by
  obtain ⟨H, hH⟩ := bandKernel_schwartz (n := n) hφ k
  rw [← hH]
  exact H.integrable

/-- Evaluating Fourier inversion at zero identifies the integral of a kernel. -/
private theorem integral_inverseSymbol (m : 𝓢(Domain n, ℂ)) :
    (∫ x, (𝓕⁻ (m : Domain n → ℂ)) x) = m 0 := by
  have hinv : 𝓕 (𝓕⁻ m : 𝓢(Domain n, ℂ)) = m := by simp
  have h := congrArg (fun g : 𝓢(Domain n, ℂ) => g 0) hinv
  change (𝓕 (𝓕⁻ m)) 0 = m 0 at h
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq] at h
  simpa using h

/-- The low-frequency kernel has integral one. -/
theorem lowKernel_integral (hφ : IsCutoff φ) :
    (∫ x, (𝓕⁻ (@lowSymbol n φ)) x) = 1 := by
  obtain ⟨m, hm⟩ := lowSymbol_schwartz (n := n) hφ
  have h := integral_inverseSymbol m
  rw [hm] at h
  simpa [lowSymbol, hφ.one 0 (by norm_num)] using h

/-- The high-frequency kernels have mean zero, as in (2.4). -/
theorem bandKernel_integral (hφ : IsCutoff φ) (k : ℕ) :
    (∫ x, (𝓕⁻ (@bandSymbol n φ k)) x) = 0 := by
  obtain ⟨m, hm⟩ := bandSymbol_schwartz (n := n) hφ k
  have h := integral_inverseSymbol m
  rw [hm] at h
  simpa [bandSymbol] using h

end Mazya
