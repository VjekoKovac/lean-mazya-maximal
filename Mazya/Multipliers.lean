module
public import Mazya.LittlewoodPaley
public import Mazya.ProjectionL2
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Convolution and Fourier multipliers on L²

We use Plancherel and multiplication by a bounded frequency symbol. On
Schwartz inputs the multiplication formula is Mathlib's convolution theorem.
-/
@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap Filter FourierTransform
open scoped FourierTransform SchwartzMap ENNReal Topology Convolution
namespace Mazya
variable {n : ℕ}

local notation "prodC" => ContinuousLinearMap.mul ℂ ℂ

/-- Multiplication by a Schwartz symbol on the frequency side, transported
to physical space by the unitary L² Fourier transform. -/
def multiplier (a : 𝓢(Domain n, ℂ)) : L2 n →L[ℂ] L2 n :=
  (Lp.fourierTransformₗᵢ (Domain n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ((prodC).holderL volume ∞ 2 2 (a.toLp ∞ volume)) ∘L
    (Lp.fourierTransformₗᵢ (Domain n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap

theorem fourier_multiplier_ae (a : 𝓢(Domain n, ℂ)) (f : L2 n) :
    (𝓕 (multiplier a f) : L2 n) =ᵐ[volume] fun ξ => a ξ * (𝓕 f : L2 n) ξ := by
  change (𝓕 (𝓕⁻ ((prodC).holder 2 (a.toLp ∞ volume) (𝓕 f))) : L2 n) =ᵐ[volume] _
  rw [fourier_fourierInv_eq]
  filter_upwards [(prodC).coeFn_holder (r := 2) (a.toLp ∞ volume) (𝓕 f : L2 n),
    a.coeFn_toLp ∞ volume] with ξ h₁ h₂
  simpa [h₂] using h₁

theorem multiplier_schwartz (a f : 𝓢(Domain n, ℂ)) :
    multiplier a (f.toLp 2 volume) = (SchwartzMap.convolution prodC (𝓕⁻ a) f).toLp 2 volume := by
  apply (Lp.fourierTransformₗᵢ (Domain n) ℂ).injective
  change (𝓕 (multiplier a (f.toLp 2 volume)) : L2 n) = 𝓕 ((SchwartzMap.convolution prodC (𝓕⁻ a) f).toLp 2 volume)
  rw [toLp_fourier_eq, SchwartzMap.fourier_convolution, fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [fourier_multiplier_ae a (f.toLp 2 volume),
      (pairing prodC a (𝓕 f)).coeFn_toLp 2 volume, (𝓕 f).coeFn_toLp 2 volume] with ξ h₁ h₂ h₃
  rw [h₁, h₂, toLp_fourier_eq, h₃, pairing_apply_apply]
  rfl

theorem projection_schwartz (a f : 𝓢(Domain n, ℂ)) (x : Domain n) :
    projection a (f.toLp 2 volume) x = (SchwartzMap.convolution prodC (𝓕⁻ a) f) x := by
  rw [SchwartzMap.convolution_apply]
  apply integral_congr_ae
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (f.coeFn_toLp 2 volume)] with y hy
  change (f.toLp 2 volume) (x-y) * (𝓕⁻ (a : Domain n → ℂ)) y = (𝓕⁻ a) y * f (x-y)
  rw [hy, ← SchwartzMap.fourierInv_coe]
  exact mul_comm _ _


/-- For every L² input, the literal projection integral represents the L²
Fourier multiplier. The proof passes from Schwartz inputs by density,
pointwise continuity of evaluation, and a subsequence converging a.e. -/
theorem multiplier_ae_projection (a : 𝓢(Domain n, ℂ)) (f : L2 n) :
    multiplier a f =ᵐ[volume] projection a f := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := Domain n) (F := ℂ)
    (μ := volume) (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose u hu using hv
  have hlim : Tendsto (fun i ↦ (u i).toLp 2 volume) atTop (𝓝 f) := by
    convert hvlim using 1
    exact funext hu
  have hmlim := ((multiplier a).continuous.tendsto f).comp hlim
  obtain ⟨σ, hσ, hσlim⟩ := (tendstoInMeasure_of_tendsto_Lp hmlim).exists_seq_tendsto_ae
  have heq (i : ℕ) : multiplier a ((u (σ i)).toLp 2 volume) =ᵐ[volume]
      projection a ((u (σ i)).toLp 2 volume) := by
    rw [multiplier_schwartz]
    filter_upwards [(SchwartzMap.convolution prodC (𝓕⁻ a) (u (σ i))).coeFn_toLp 2 volume] with x hx
    exact hx.trans (projection_schwartz a _ x).symm
  have ha : MemLp (𝓕⁻ (a : Domain n → ℂ)) 2 volume := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ a).memLp 2 volume
  filter_upwards [hσlim, ae_all_iff.2 heq] with x hx hxeq
  apply tendsto_nhds_unique hx
  change Tendsto (fun i ↦ multiplier a ((u (σ i)).toLp 2 volume) x) _ _
  have ht := ((continuous_projection_eval ha x).tendsto f).comp (hlim.comp hσ.tendsto_atTop)
  change Tendsto (fun i ↦ projection a ((u (σ i)).toLp 2 volume) x) atTop (𝓝 _) at ht
  exact ht.congr (fun i ↦ (hxeq i).symm)

end Mazya
