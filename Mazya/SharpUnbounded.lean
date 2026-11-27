module

public import Mazya.ScaledInput
public import Mazya.DualTest
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # The sharp operator is unbounded

We take the subsequence N=4ᵏ, so m=floor(log₂ N)=2k exactly. Undo the dilation
on the alleged bounded output. Its Besov norm grows at most linearly in k,
whereas a fixed positive test on the unit ball gives a lower bound of order 2ᵏ.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
namespace Mazya

private theorem exponential_exceeds_linear {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    ¬ ∀ k : ℕ, c*2^k ≤ D*(2*k+1) := by
  intro h
  have hlim : Tendsto (fun k : ℕ => (k:ℝ)/2^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (r:=2) (by norm_num)
  have he := hlim.eventually (gt_mem_nhds (show 0 < c/(3*D+3) by positivity))
  obtain ⟨k,hk,hk'⟩ := (he.and (eventually_ge_atTop 1)).exists
  change (k:ℝ)/2^k < c/(3*D+3) at hk
  have hmul := (div_lt_div_iff₀ (by positivity) (by positivity)).1 hk
  have hkR : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
  nlinarith only [h k, hmul, hkR, mul_nonneg hD (sub_nonneg.mpr hkR)]

/-- Unboundedness of the Fefferman–Stein sharp maximal operator on the paper's B. -/
theorem sharp_unbounded {φ : ℝ → ℝ} (hφ : IsCutoff φ) (n : ℕ) :
    ¬ BoundedOnB φ (@sharp (n+1)) := by
  rintro ⟨C, hC⟩
  obtain ⟨U, hU⟩ := scaled_test_uniform hφ n
  obtain ⟨A, hA, htest⟩ := ball_lower_le_besov (n:=n+1) hφ
  apply exponential_exceeds_linear (c:=sliceConstant n) (D:=A*(↑C:ℝ)*↑U)
    (sliceConstant_pos n) (by positivity)
  intro k
  obtain ⟨f, hf, hfB, hf_rep⟩ := hU k
  obtain ⟨g, hg, hg_rep, hgB⟩ := hC f hf
  let R := (2:ℝ)^(2*k)
  have hR : 0 < R := by positivity
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  let z := dilateL2 g R⁻¹ hRi
  have hz := dilateL2_ae g hRi
  have hdown := besovNorm_dilate_down hφ (2*k) g z hz
  have hexp : besovNorm φ z ≤ ((2*k:ℕ)+1 : ℝ≥0∞) * ((C:ℝ≥0∞) * U) := by
    refine hdown.trans (mul_le_mul_right ?_ _)
    have h1 : besovNorm φ g ≤ bNorm φ g := le_self_add
    exact h1.trans (hgB.trans (mul_le_mul_right hfB _))
  have hfin : ((2*k:ℕ)+1 : ℝ≥0∞) * ((C:ℝ≥0∞) * U) ≠ ⊤ := by finiteness
  have hzfin := lt_of_le_of_lt hexp (lt_top_iff_ne_top.2 hfin)
  have hg_scaled : ∀ᵐ x ∂volume, sharp f (R⁻¹ • x) ≠ ⊤ ∧
      g (R⁻¹ • x) = ((sharp f (R⁻¹ • x)).toReal : ℂ) :=
    (volume.quasiMeasurePreserving_smul hRi.ne').ae hg_rep
  have hnonneg : ∀ᵐ x ∂volume, 0 ≤ (z x).re := by
    filter_upwards [hz, hg_scaled] with x hx hrep
    rw [hx]
    change 0 ≤ (g (R⁻¹ • x)).re
    rw [hrep.2, Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  have hball : ∀ᵐ x ∂volume, x ∈ ball (0:Domain (n+1)) 1 →
      sliceConstant n * Real.sqrt (4^k:ℕ) ≤ (z x).re := by
    filter_upwards [hz, hg_scaled] with x hx hrep
    intro hxin
    have hpoint := testFunction_sharp_lower n (4^k) x hxin
    rw [sharp_congr_ae ((testFunction n (4^k)).coeFn_toLp 2 volume)] at hpoint
    have heq : sharp f (R⁻¹ • x) = sharp (testFunction n (4^k)) x := by
      rw [sharp_congr_ae hf_rep]
      change sharp (fun y => testFunction n (4^k) (R • y)) (R⁻¹ • x) = _
      rw [sharp_dilate _ hR, smul_inv_smul₀ hR.ne']
    rw [← heq] at hpoint
    have hpoint' := ENNReal.toReal_mono hrep.1 hpoint
    rw [ENNReal.toReal_ofReal (mul_nonneg (sliceConstant_pos n).le (Real.sqrt_nonneg _))] at hpoint'
    rw [hx]
    change _ ≤ (g (R⁻¹ • x)).re
    rw [hrep.2, Complex.ofReal_re]
    exact hpoint'
  have hlow := htest z _ hzfin hnonneg hball
  have hbound := ENNReal.toReal_mono hfin hexp
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.coe_toReal,
    ENNReal.coe_toReal] at hbound
  have hs : Real.sqrt (4^k:ℕ) = (2:ℝ)^k := by
    push_cast
    rw [show (4:ℝ)^k = ((2:ℝ)^k)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hs] at hlow
  push_cast at hbound
  calc
    _ ≤ A * (besovNorm φ z).toReal := hlow
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hbound hA.le]

end Mazya
