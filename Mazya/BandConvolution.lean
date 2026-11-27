module
public import Mazya.DilatedKernel
public import Mazya.AuxiliaryBand
public import Mazya.Multipliers
import Mathlib.Analysis.Convolution
import Mathlib.Tactic

/-! # Applying the widened band to a single projected input
We use Mathlib's Bochner convolution associativity and Hölder convolution
existence. The inverse transform of the auxiliary symbol acts as the identity
on the range of the ordinary band projection. -/
@[expose] public noncomputable section
open MeasureTheory Filter Function Set ContinuousLinearMap
open scoped ENNReal Convolution FourierTransform SchwartzMap
namespace Mazya
variable {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "vs" => ContinuousLinearMap.flip (ContinuousLinearMap.lsmul ℂ ℂ (E := V))
local notation "cc" => (ContinuousLinearMap.mul ℂ ℂ)

private def ballSignum (r : ℝ) (y : Domain n) : V :=
  (volume.real (Metric.ball (0 : Domain n) r))⁻¹ • (Metric.ball (0 : Domain n) r).indicator direction y

private theorem ballSignum_integrable (r : ℝ) : Integrable (@ballSignum n r) := by
  change Integrable ((volume.real (Metric.ball (0 : Domain n) r))⁻¹ •
    (Metric.ball (0 : Domain n) r).indicator direction)
  apply Integrable.smul
  apply (integrable_indicator_iff measurableSet_ball).2
  apply (integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).mono'
    measurable_direction.aestronglyMeasurable
  exact Eventually.of_forall norm_direction_le_one

private theorem signumConvolution_eq (r : ℝ) (h : Domain n → ℂ) (x : Domain n) :
    signumConvolution r h x = (ballSignum r ⋆[vs] h) x := by
  rw [signumConvolution, diamondAverage, setAverage_eq, ← integral_indicator measurableSet_ball]
  change _ = ∫ y, h (x-y) • ballSignum r y
  rw [← integral_smul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ Metric.ball (0 : Domain n) r
  · simp only [ballSignum, Set.indicator_of_mem hy, sub_zero]
    exact smul_comm _ _ _
  · simp [ballSignum, hy]

private theorem diamondAverage_eq_neg (r : ℝ) (h : Domain n → ℂ) (x : Domain n) :
    diamondAverage h x r = -signumConvolution r h x := by
  let R := fun y : Domain n => x-y
  have hs : R ⁻¹' Metric.ball x r = Metric.ball (0 : Domain n) r := by
    ext y
    simp [R, Metric.mem_ball, dist_eq_norm]
  have he := (volume.measurePreserving_sub_left x).setIntegral_preimage_emb
    (Homeomorph.subLeft x).measurableEmbedding (fun y => h y • direction (y-x)) (Metric.ball x r)
  change ∫ y in R ⁻¹' Metric.ball x r, h (x-y) • direction (x-y-x) = _ at he
  rw [hs] at he
  simp only [sub_sub_cancel_left, direction_neg, smul_neg, integral_neg] at he
  simp only [diamondAverage, signumConvolution, setAverage_eq, sub_zero, ← he,
    Measure.addHaar_real_ball_center volume x, smul_neg]

private theorem convolution_assoc_L1_L1_Linfty {K : Domain n → V} {h u : Domain n → ℂ}
    (hK : Integrable K) (hh : Integrable h) (hu : MemLp u ⊤ volume)
    {B : ℝ} (hB : ∀ᵐ y ∂volume, ‖u y‖ ≤ B) (x : Domain n) :
    ((K ⋆[vs] h) ⋆[vs] u) x = (K ⋆[vs] (h ⋆[cc] u)) x := by
  apply convolution_assoc' vs vs vs cc
  · intro a b c
    change c • b • a = (b*c) • a
    rw [← mul_smul, mul_comm]
  · exact hK.ae_convolution_exists vs hh
  · exact Eventually.of_forall (ConvolutionExists.of_memLp_memLp cc
      (memLp_one_iff_integrable.mpr hh) hu)
  · have hI := (hK.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hh.norm).mul_const B
    change Integrable (fun p : Domain n × Domain n => (h (p.1-p.2) * u (x-p.1)) • K p.2) _
    apply hI.mono'
    · exact ((hh.1.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)).mul
        ((hu.aestronglyMeasurable.comp_measurePreserving (volume.measurePreserving_sub_left x)).comp_fst)).smul hK.1.comp_snd
    · have hBu := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hB
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure (Domain n)))).ae hBu] with p hp
      change _ ≤ (‖K p.2‖ * ‖h (p.1-p.2)‖) * B
      rw [norm_smul, norm_mul, mul_comm _ ‖K p.2‖, ← mul_assoc]
      gcongr

private theorem aux_reproduces {a b : 𝓢(Domain n, ℂ)} (hab : ∀ ξ, a ξ * b ξ = b ξ)
    (f : L2 n) : multiplier a (multiplier b f) = multiplier b f := by
  apply (Lp.fourierTransformₗᵢ (Domain n) ℂ).injective
  apply Lp.ext
  filter_upwards [fourier_multiplier_ae a (multiplier b f), fourier_multiplier_ae b f] with ξ h₁ h₂
  change (𝓕 (multiplier a (multiplier b f)) : L2 n) ξ = (𝓕 (multiplier b f) : L2 n) ξ
  rw [h₁, h₂, ← mul_assoc, hab]

/-- After reproducing a frequency band, the maximal average is bounded by the L¹ mass
of the signum convolution with the widened band, times the band's L∞ norm. -/
theorem bandAverage_le_aux_mass {φ : ℝ → ℝ} (hφ : IsCutoff φ) (k : ℕ) (f : L2 n)
    (hf : f ∈ B φ) (x : Domain n) (r : ℝ) :
    ‖diamondAverage (projection (bandSymbol φ k) f) x r‖ₑ ≤
      (∫⁻ y : Domain n, ‖signumConvolution r (𝓕⁻ (@auxSymbol n φ k)) y‖ₑ) * besovNorm φ f := by
  obtain ⟨a, ha⟩ := auxSymbol_schwartz (n := n) hφ k
  obtain ⟨b, hb⟩ := bandSymbol_schwartz (n := n) hφ k
  let u := multiplier b f
  let H : Domain n → ℂ := 𝓕⁻ (a : Domain n → ℂ)
  have hHi : Integrable H := by
    change Integrable (𝓕⁻ (a : Domain n → ℂ))
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ a).integrable
  have hu : (u : Domain n → ℂ) =ᵐ[volume] projection (bandSymbol φ k) f := by
    simpa only [← hb] using multiplier_ae_projection b f
  have hproj : (H ⋆[cc] (u : Domain n → ℂ)) =ᵐ[volume] (u : Domain n → ℂ) := by
    have hmu := (multiplier_ae_projection a u).symm
    have heu : multiplier a u = u := aux_reproduces (fun ξ => by
      rw [congrFun ha, congrFun hb]; exact auxSymbol_mul_band hφ k ξ) f
    rw [heu] at hmu
    filter_upwards [hmu] with y hy
    rw [← hy]
    apply integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  have hbB : eLpNorm (u : Domain n → ℂ) ⊤ volume ≤ besovNorm φ f := by
    rw [eLpNorm_congr_ae hu]
    exact (le_iSup (fun j => eLpNorm (projection (bandSymbol φ j) f) ⊤ volume) k).trans
      (le_add_self)
  have hfin : besovNorm φ f < ⊤ := (ENNReal.add_lt_top.mp hf).1
  have huTop : MemLp (u : Domain n → ℂ) ⊤ volume :=
    hbB.trans_lt hfin
  have hub : ∀ᵐ y ∂volume, ‖u y‖ₑ ≤ besovNorm φ f := by
    have h := eNorm_ae_le_eLpNormEssSup (u : Domain n → ℂ) volume
    rw [← eLpNorm_exponent_top huTop.aestronglyMeasurable] at h
    exact h.mono (fun _ hy => hy.trans hbB)
  have hubR : ∀ᵐ y ∂volume, ‖u y‖ ≤ (besovNorm φ f).toReal := by
    filter_upwards [hub] with y hy
    simpa using ENNReal.toReal_mono hfin.ne hy
  have heq (g h : Domain n → ℂ) (he : g =ᵐ[volume] h) :
      (ballSignum r ⋆[vs] g) x = (ballSignum r ⋆[vs] h) x := by
    apply integral_congr_ae
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae he] with t ht
    rw [show g (x-t) = h (x-t) from ht]
  rw [diamondAverage_eq_neg, eNorm_neg, signumConvolution_eq, ← heq _ _ (hproj.trans hu),
    ← convolution_assoc_L1_L1_Linfty (ballSignum_integrable r) hHi huTop hubR]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp_rw [← signumConvolution_eq]
  change (∫⁻ y, ‖u (x-y) • signumConvolution r H y‖ₑ) ≤ _
  simp_rw [eNorm_smul]
  rw [← ha, ← lintegral_mul_const' _ _ hfin.ne]
  apply lintegral_mono_ae
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hub] with t ht
  rw [mul_comm]
  exact mul_le_mul_right ht _

end Mazya
