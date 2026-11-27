module

public import Mazya.KernelScaling
public import Mazya.LittlewoodPaley
public import Mazya.Negative
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Tactic

/-! # Dyadic compression of the inhomogeneous Besov norm

The proof identifies the rescaled low block with a finite sum and the high
blocks with a tail of the original decomposition. These are the multiplier
identities used in the negative-dilation half of the dilation lemma. -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped FourierTransform ENNReal SchwartzMap
namespace Mazya

variable {n : ℕ}

/-- Exact change of scale in a convolution projection. The a.e. hypothesis
identifies the two canonical L² representatives after dilation. -/
theorem projection_rescale (a : Domain n → ℂ) (f g : L2 n) {R : ℝ} (hR : 0 < R)
    (hg : (g : Domain n → ℂ) =ᵐ[volume] fun y ↦ f (R⁻¹ • y)) (x : Domain n) :
    projection a g x = projection (fun ξ ↦ a (R⁻¹ • ξ)) f (R⁻¹ • x) := by
  unfold projection
  have hrep := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hg
  calc
    _ = ∫ y : Domain n, f (R⁻¹ • (x-y)) * (𝓕⁻ a) y := by
      apply integral_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy]
    _ = _ := by
      simp_rw [fourierInv_rescale a hR]
      let F := fun y : Domain n ↦ f (R⁻¹ • (x-y)) * (𝓕⁻ a) y
      have heq (y : Domain n) :
          f (R⁻¹ • x - y) * (R ^ n • (𝓕⁻ a) (R • y)) = R ^ n • F (R • y) := by
        simp [F, smul_sub, inv_smul_smul₀ hR.ne']
        ring
      simp_rw [heq]
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume F R (hR := hR.le),
        finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_smul]

/-- The finite sum of the low block and the first m band kernels is the
inverse transform of the low cutoff at scale 2^m. -/
private theorem kernel_telescoping {φ : ℝ → ℝ} (hφ : IsCutoff φ) (m : ℕ) (x : Domain n) :
    (𝓕⁻ (fun ξ : Domain n ↦ (φ (‖ξ‖ / 2^m) : ℂ))) x =
      (𝓕⁻ (lowSymbol φ)) x + ∑ k ∈ Finset.range m, (𝓕⁻ (bandSymbol φ k)) x := by
  obtain ⟨L,hL⟩ := lowSymbol_schwartz (n := n) hφ
  choose H hH using (bandSymbol_schwartz (n := n) hφ)
  let T : 𝓢(Domain n, ℂ) := L + ∑ k ∈ Finset.range m, H k
  have hT : (T : Domain n → ℂ) = fun ξ ↦ (φ (‖ξ‖ / 2^m) : ℂ) := by
    funext ξ
    simpa [T, hL, sum_apply, hH] using symbol_telescoping φ m ξ
  rw [← hT, ← SchwartzMap.fourierInv_coe]
  simp [T, SchwartzMap.fourierInv_coe, hH, hL]

private theorem projected_kernel_integrable (f : L2 n) (H : 𝓢(Domain n, ℂ)) (x : Domain n) :
    Integrable (fun y ↦ f (x-y) * H y) := by
  exact ((Lp.memLp f).comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul
    (H.memLp 2)

theorem projection_low_telescoping {φ : ℝ → ℝ} (hφ : IsCutoff φ) (m : ℕ) (f : L2 n) (x : Domain n) :
    projection (fun ξ ↦ (φ (‖ξ‖ / 2^m) : ℂ)) f x =
      projection (lowSymbol φ) f x + ∑ k ∈ Finset.range m, projection (bandSymbol φ k) f x := by
  obtain ⟨L,hL⟩ := lowKernel_schwartz (n := n) hφ
  choose H hH using (bandKernel_schwartz (n := n) hφ)
  simp_rw [projection, kernel_telescoping hφ, mul_add, Finset.mul_sum]
  have hli : Integrable (fun y ↦ f (x-y) * (𝓕⁻ (@lowSymbol n φ)) y) := hL ▸ projected_kernel_integrable f L x
  have hhi (k : ℕ) : Integrable (fun y ↦ f (x-y) * (𝓕⁻ (@bandSymbol n φ k)) y) :=
    hH k ▸ projected_kernel_integrable f (H k) x
  rw [integral_add hli (integrable_finsetSum _ fun i _ ↦ hhi i), integral_finsetSum _ fun i _ ↦ hhi i]

/-- The logarithmic loss in the paper's dilation lemma. Compress the
frequencies by 2⁻ᵐ. The first m+1 original blocks enter the new low block
and the remaining blocks are just reindexed. The constant here is exactly 1. -/
theorem besovNorm_dilate_down {φ : ℝ → ℝ} (hφ : IsCutoff φ) (m : ℕ) (f g : L2 n)
    (hg : (g : Domain n → ℂ) =ᵐ[volume] fun y ↦ f (((2:ℝ)^m)⁻¹ • y)) :
    besovNorm φ g ≤ ((m:ℝ≥0∞) + 1) * besovNorm φ f := by
  let c : ℝ := ((2:ℝ)^m)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let L := projection (lowSymbol φ) f
  let H := fun i ↦ projection (bandSymbol φ i) f
  let B := ⨆ i : ℕ, eLpNorm (H i) ∞ volume
  have hlo : projection (lowSymbol φ) g = fun x ↦
      (L + ∑ i ∈ Finset.range m, H i) (c • x) := by
    funext x
    rw [projection_rescale _ _ _ (R := (2:ℝ)^m) (by positivity) hg]
    have hid : (fun ξ : Domain n ↦ lowSymbol φ (c • ξ)) =
        fun ξ ↦ (φ (‖ξ‖ / 2^m) : ℂ) := by
      ext ξ
      simp [lowSymbol, norm_smul, Real.norm_of_nonneg hc.le, c, div_eq_inv_mul]
    change projection (fun ξ ↦ lowSymbol φ (c • ξ)) f (c • x) = _
    rw [hid, projection_low_telescoping hφ]
    simp [L, H, Finset.sum_apply]
  have hhi (i : ℕ) : projection (bandSymbol φ i) g = fun x ↦ H (i+m) (c • x) := by
    funext x
    rw [projection_rescale _ _ _ (R := (2:ℝ)^m) (by positivity) hg]
    have hid : (fun ξ : Domain n ↦ bandSymbol φ i (c • ξ)) = bandSymbol φ (i+m) := by
      funext ξ
      simp only [bandSymbol, norm_smul, Real.norm_of_nonneg hc.le, c, ← div_eq_inv_mul,
        div_div, ← pow_add, Nat.add_assoc, Nat.add_comm]
    change projection (fun ξ ↦ bandSymbol φ i (c • ξ)) f (c • x) = _
    rw [hid]
  have hlow : eLpNorm (L + ∑ i ∈ Finset.range m, H i) ∞ volume ≤
      eLpNorm L ∞ volume + (m : ℝ≥0∞)*B := by
    apply (eLpNorm_add_le (by simp)).trans
    apply add_le_add_right
    apply (eLpNorm_sum_le (by simp)).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range m, B := Finset.sum_le_sum fun i _ ↦ le_iSup (fun k ↦ eLpNorm (H k) ∞ volume) i
      _ = _ := by simp [nsmul_eq_mul]
  change eLpNorm (projection (lowSymbol φ) g) ∞ volume +
    (⨆ i : ℕ, eLpNorm (projection (bandSymbol φ i) g) ∞ volume) ≤
    ((m:ℝ≥0∞)+1) * (eLpNorm L ∞ volume + B)
  rw [hlo, eLpNorm_top_dilate _ hc]
  have htail : (⨆ i : ℕ, eLpNorm (projection (bandSymbol φ i) g) ∞ volume) ≤ B := by
    refine iSup_le fun i ↦ ?_
    rw [hhi, eLpNorm_top_dilate _ hc]
    exact le_iSup (fun k ↦ eLpNorm (H k) ∞ volume) (i+m)
  calc
    _ ≤ (eLpNorm L ∞ volume + (m : ℝ≥0∞)*B) + B := add_le_add hlow htail
    _ ≤ _ := by
      rw [add_mul, one_mul, mul_add]
      calc
        _ = 0 + (m : ℝ≥0∞)*B + (eLpNorm L ∞ volume + B) := by ac_rfl
        _ ≤ _ := by gcongr; exact zero_le


end Mazya
