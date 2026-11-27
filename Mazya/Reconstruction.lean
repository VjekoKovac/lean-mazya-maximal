module
public import Mazya.Multipliers
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # L² convergence of the inhomogeneous Littlewood–Paley decomposition -/
@[expose] public noncomputable section
open MeasureTheory SchwartzMap Filter FourierTransform
open scoped FourierTransform SchwartzMap ENNReal Topology ComplexInnerProductSpace
namespace Mazya
variable {n : ℕ} {φ : ℝ → ℝ}

def lowPass (hφ : IsCutoff φ) (m : ℕ) : 𝓢(Domain n, ℂ) :=
  (scaledSymbol_schwartz (n := n) hφ (a := 2^m) (by positivity)).choose

theorem lowPass_apply (hφ : IsCutoff φ) (m : ℕ) (ξ : Domain n) :
    lowPass hφ m ξ = (φ (‖ξ‖ / 2 ^ m) : ℂ) :=
  congrFun (scaledSymbol_schwartz hφ (a := 2^m) (by positivity)).choose_spec ξ

theorem L2_norm_sq (f : L2 n) : ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  simp only [inner_self_eq_norm_sq]

/-- Plancherel reduces reconstruction to dominated convergence with frequency
majorant |𝓕 f|². At each frequency the cutoff is eventually exactly one. -/
theorem lowPass_tendsto (hφ : IsCutoff φ) (f : L2 n) :
    Tendsto (fun m ↦ multiplier (lowPass hφ m) f) atTop (𝓝 f) := by
  let F : L2 n := 𝓕 f
  let W (m : ℕ) (x : Domain n) := ‖(lowPass hφ m x - 1) * F x‖^2
  have hmajor (t : ℝ) : |φ t - 1| ≤ 1 := by
    have h₁ : φ t ≤ 1 := by
      rcases le_total t 1 with h|h
      · rw [hφ.one t h]
      · simpa [hφ.one 1 le_rfl] using hφ.antitone h
    have h₂ : 0 ≤ φ t := by
      rcases le_total 2 t with h|h
      · rw [hφ.zero t h]
      · simpa [hφ.zero 2 le_rfl] using hφ.antitone h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hconv : Tendsto (fun m ↦ ∫ x, W m x) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (Domain n)))
      (F := W) (f := fun _ ↦ (0:ℝ)) (fun x ↦ ‖F x‖^2)
      (fun m ↦ ((((lowPass hφ m).continuous.measurable.sub_const 1).mul
        (Lp.stronglyMeasurable F).measurable).norm.pow_const 2).aestronglyMeasurable)
      ((Lp.memLp F).norm.integrable_sq) (fun m ↦ ?_) ?_
    · simpa using h
    · filter_upwards with x
      have hsym : ‖lowPass hφ m x - 1‖ ≤ 1 := by
        rw [lowPass_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hmajor _
      simp only [W, Real.norm_eq_abs, abs_pow, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (by simpa using mul_le_mul_of_nonneg_right hsym (norm_nonneg (F x))) 2
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [symbol_partition hφ x] with m hm
      rw [symbol_telescoping] at hm
      simp [W, lowPass_apply, hm]
  have hsq (m : ℕ) : ‖multiplier (lowPass hφ m) f - f‖^2 = ∫ x, W m x := by
    rw [← Lp.norm_fourier_eq, fourier_sub, L2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (𝓕 (multiplier (lowPass hφ m) f) : L2 n) F,
      fourier_multiplier_ae (lowPass hφ m) f] with x hx₁ hx₂
    change ‖(𝓕 (multiplier (lowPass hφ m) f) - F : L2 n) x‖^2 = _
    rw [hx₁]
    change ‖(𝓕 (multiplier (lowPass hφ m) f) : L2 n) x - F x‖^2 = _
    rw [hx₂]
    simp only [W, F, sub_mul, one_mul]
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  simpa only [Function.comp_def, ← hsq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using ht

/-- The Schwartz representative of the high-frequency multiplier with index k+1. -/
def bandPass (hφ : IsCutoff φ) (k : ℕ) : 𝓢(Domain n, ℂ) :=
  (bandSymbol_schwartz (n := n) hφ k).choose

theorem bandPass_coe (hφ : IsCutoff φ) (k : ℕ) :
    (bandPass hφ k : Domain n → ℂ) = bandSymbol φ k :=
  (bandSymbol_schwartz hφ k).choose_spec

theorem lowPass_zero_coe (hφ : IsCutoff φ) :
    (lowPass hφ 0 : Domain n → ℂ) = lowSymbol φ := by
  funext ξ
  simp [lowPass_apply, lowSymbol]

theorem multiplier_add_apply (a b : 𝓢(Domain n, ℂ)) (f : L2 n) :
    multiplier (a+b) f = multiplier a f + multiplier b f := by
  apply (Lp.fourierTransformₗᵢ (Domain n) ℂ).injective
  change (𝓕 (multiplier (a+b) f) : L2 n) = 𝓕 (multiplier a f + multiplier b f)
  rw [FourierTransform.fourier_add]
  apply Lp.ext
  filter_upwards [fourier_multiplier_ae (a+b) f, fourier_multiplier_ae a f,
      fourier_multiplier_ae b f, Lp.coeFn_add (𝓕 (multiplier a f) : L2 n)
      (𝓕 (multiplier b f) : L2 n)] with x hx hy hz ht
  rw [hx, ht]
  change (a x + b x) * _ = (𝓕 (multiplier a f) : L2 n) x + (𝓕 (multiplier b f) : L2 n) x
  rw [hy, hz, add_mul]

theorem multiplier_partial (hφ : IsCutoff φ) (m : ℕ) (f : L2 n) :
    multiplier (lowPass hφ m) f = multiplier (lowPass hφ 0) f +
      ∑ k ∈ Finset.range m, multiplier (bandPass hφ k) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (lowPass hφ (m+1) : 𝓢(Domain n, ℂ)) = lowPass hφ m + bandPass hφ m := by
      ext ξ
      change lowPass hφ _ ξ = lowPass hφ _ ξ + (bandPass hφ m : Domain n → ℂ) ξ
      rw [bandPass_coe]
      simp [lowPass_apply, bandSymbol]
    rw [h, multiplier_add_apply, ih, Finset.sum_range_succ, add_assoc]

end Mazya
