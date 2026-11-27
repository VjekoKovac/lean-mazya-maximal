module
public import Mazya.LittlewoodPaley
public import Mazya.KernelScaling
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic

/-! # The auxiliary band in Lemma 2

With the paper's index `j = k + 1`, the two cutoff scales are `2^(k+2)`
and `2^k/2`. Their difference is identically one on the support of the
ordinary band multiplier.
-/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped SchwartzMap FourierTransform ENNReal
namespace Mazya

variable {n : ℕ} {φ : ℝ → ℝ}

def auxSymbol (φ : ℝ → ℝ) (k : ℕ) (ξ : Domain n) : ℂ :=
  (φ (‖ξ‖ / (4 * 2 ^ k)) : ℂ) - (φ (‖ξ‖ / (2 ^ k / 2)) : ℂ)

/-- The reproducing multiplier identity from equation (2.7). -/
theorem auxSymbol_mul_band (hφ : IsCutoff φ) (k : ℕ) (ξ : Domain n) :
    auxSymbol φ k ξ * bandSymbol φ k ξ = bandSymbol φ k ξ := by
  let R : ℝ := 2 ^ k
  have hR : 0 < R := by dsimp [R]; positivity
  unfold auxSymbol bandSymbol
  rw [pow_succ]
  change (Complex.ofReal (φ (‖ξ‖ / (4 * R))) - Complex.ofReal (φ (‖ξ‖ / (R/2)))) *
      (Complex.ofReal (φ (‖ξ‖ / (R*2)) - φ (‖ξ‖ / R))) = Complex.ofReal (φ (‖ξ‖ / (R*2)) - φ (‖ξ‖ / R))
  by_cases hlo : ‖ξ‖ ≤ R
  · rw [hφ.one (‖ξ‖ / R) ((div_le_one hR).2 hlo),
      hφ.one (‖ξ‖ / (R*2)) ((div_le_one (by positivity)).2 (by linarith))]
    simp
  by_cases hhi : 4*R ≤ ‖ξ‖
  · rw [hφ.zero (‖ξ‖ / (R*2)) ((le_div_iff₀ (by positivity)).2 (by linarith)),
      hφ.zero (‖ξ‖ / R) ((le_div_iff₀ hR).2 (by linarith))]
    simp
  rw [hφ.one (‖ξ‖ / (4*R)) ((div_le_one (by positivity)).2 (by linarith)),
      hφ.zero (‖ξ‖ / (R/2)) ((le_div_iff₀ (by positivity)).2 (by linarith))]
  simp

theorem auxSymbol_schwartz (hφ : IsCutoff φ) (k : ℕ) :
    ∃ a : 𝓢(Domain n, ℂ), (a : Domain n → ℂ) = auxSymbol φ k := by
  obtain ⟨hi, hhi⟩ := scaledSymbol_schwartz (n := n) hφ (a := 4 * 2 ^ k) (by positivity)
  obtain ⟨lo, hlo⟩ := scaledSymbol_schwartz (n := n) hφ (a := 2 ^ k / 2) (by positivity)
  refine ⟨hi-lo, ?_⟩
  funext ξ
  exact congrArg₂ (· - ·) (congrFun hhi ξ) (congrFun hlo ξ)

theorem auxKernel_schwartz (hφ : IsCutoff φ) (k : ℕ) :
    ∃ H : 𝓢(Domain n, ℂ), (H : Domain n → ℂ) = 𝓕⁻ (auxSymbol φ k) := by
  obtain ⟨a, ha⟩ := auxSymbol_schwartz (n := n) hφ k
  exact ⟨𝓕⁻ a, ha ▸ SchwartzMap.fourierInv_coe a⟩

theorem auxKernel_meanZero (hφ : IsCutoff φ) (k : ℕ) :
    ∫ x : Domain n, (𝓕⁻ (auxSymbol φ k)) x = 0 := by
  obtain ⟨a, ha⟩ := auxSymbol_schwartz (n := n) hφ k
  have h := congrArg (fun g : 𝓢(Domain n, ℂ) => g 0)
    (show 𝓕 (𝓕⁻ a : 𝓢(Domain n, ℂ)) = a by simp)
  change (𝓕 (𝓕⁻ a)) 0 = a 0 at h
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq, ha] at h
  simpa [auxSymbol] using h

/-- All auxiliary kernels are normalized dyadic dilates of the first. -/
theorem auxKernel_rescale (φ : ℝ → ℝ) (k : ℕ) (x : Domain n) :
    (𝓕⁻ (@auxSymbol n φ k)) x =
      ((2 : ℝ) ^ k) ^ n • (𝓕⁻ (@auxSymbol n φ 0)) ((2 : ℝ) ^ k • x) := by
  rw [← fourierInv_rescale (@auxSymbol n φ 0) (R := (2:ℝ)^k) (by positivity)]
  have hsymbol : (@auxSymbol n φ k) = fun ξ => auxSymbol φ 0 (((2:ℝ)^k)⁻¹ • ξ) := by
    funext ξ
    simp only [auxSymbol, pow_zero, mul_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos (by norm_num : (0:ℝ)<2) k))]
    have hR : (2:ℝ)^k ≠ 0 := by positivity
    congr 3 <;> field_simp
  rw [hsymbol]

end Mazya
