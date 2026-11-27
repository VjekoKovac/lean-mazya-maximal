module

public import Mazya.KernelScaling
public import Mazya.LittlewoodPaley
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The L∞ estimate for the Besov seminorm (the elementary embedding in Section 2) -/
@[expose] public section
noncomputable section

open MeasureTheory
open scoped FourierTransform ENNReal NNReal
namespace Mazya

variable {n : ℕ} {φ : ℝ → ℝ}

/-- Strong measurability of the convolution formula for a measurable kernel. -/
theorem projection_measurable (a : Domain n → ℂ) (f : L2 n)
    (ha : Measurable (𝓕⁻ a : Domain n → ℂ)) :
    StronglyMeasurable (projection a f) := by
  let b : Domain n × Domain n → ℂ := fun p ↦ f (p.1 - p.2) * (𝓕⁻ a) p.2
  have hb : Measurable b :=
    ((Lp.stronglyMeasurable f).measurable.comp (measurable_fst.sub measurable_snd)).mul
      (ha.comp measurable_snd)
  exact hb.stronglyMeasurable.integral_prod_right'

/-- The pointwise L¹–L∞ convolution estimate for the L² representative
used in the definition of the projections. -/
theorem projection_le_mass (a : Domain n → ℂ) (f : L2 n) {M : ℝ}
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ M) (ha : Integrable (𝓕⁻ a : Domain n → ℂ))
    (x : Domain n) :
    ‖projection a f x‖ ≤ M * ∫ y : Domain n, ‖(𝓕⁻ a : Domain n → ℂ) y‖ := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (ha.norm.const_mul M)
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf] with y hy
  exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

/-- Any essentially bounded square-integrable input obeys the embedding
estimate. The constant is the sum of the two kernel L¹ masses. -/
theorem besovNorm_le_of_ae_bound (hφ : IsCutoff φ) (f : L2 n) {M : ℝ}
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ M) :
    besovNorm φ f ≤
      ENNReal.ofReal (M * ∫ x : Domain n, ‖(𝓕⁻ (@lowSymbol n φ) : Domain n → ℂ) x‖) +
      ENNReal.ofReal (M * ∫ x : Domain n, ‖(𝓕⁻ (@bandSymbol n φ 0) : Domain n → ℂ) x‖) := by
  have hb (a : Domain n → ℂ) (hi : Integrable (𝓕⁻ a : Domain n → ℂ))
      (hm : Measurable (𝓕⁻ a : Domain n → ℂ)) :
      eLpNorm (projection a f) ∞ volume ≤
        ENNReal.ofReal (M * ∫ x : Domain n, ‖(𝓕⁻ a : Domain n → ℂ) x‖) := by
    rw [eLpNorm_exponent_top (projection_measurable a f hm).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (projection_le_mass a f hf hi))
  apply add_le_add
  · obtain ⟨H, hH⟩ := @lowKernel_schwartz n φ hφ
    exact hb _ (lowKernel_integrable hφ) (hH ▸ H.continuous.measurable)
  · apply iSup_le
    intro k
    obtain ⟨H, hH⟩ := @bandKernel_schwartz n φ hφ k
    simpa only [bandKernel_mass φ k] using
      hb (bandSymbol φ k) (bandKernel_integrable hφ k) (hH ▸ H.continuous.measurable)

theorem mem_B_of_ae_bound (hφ : IsCutoff φ) (f : L2 n) {M : ℝ}
    (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ M) : f ∈ B φ := by
  change besovNorm φ f + ‖f‖ₑ < ⊤
  exact ENNReal.add_lt_top.mpr ⟨(besovNorm_le_of_ae_bound hφ f hf).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩), eNorm_lt_top⟩

theorem locallyIntegrable_L2 (f : L2 n) : LocallyIntegrable (fun x ↦ f x) volume :=
  (Lp.memLp f).locallyIntegrable (by norm_num)


/-- Finite constant for the embedding into the Besov seminorm. -/
theorem besov_embedding_constant (hφ : IsCutoff φ) :
    ∃ E : ℝ≥0, ∀ (g : L2 n) (M : ℝ≥0),
      (∀ᵐ x ∂volume, ‖g x‖ₑ ≤ (M : ℝ≥0∞)) → besovNorm φ g ≤ E * M := by
  let L := ∫ x : Domain n, ‖(𝓕⁻ (@lowSymbol n φ) : Domain n → ℂ) x‖
  let H := ∫ x : Domain n, ‖(𝓕⁻ (@bandSymbol n φ 0) : Domain n → ℂ) x‖
  have hL : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
  have hH : 0 ≤ H := integral_nonneg fun _ ↦ norm_nonneg _
  let E : ℝ≥0 := Real.toNNReal (L+H)
  refine ⟨E, ?_⟩
  intro g M hM
  have h := besovNorm_le_of_ae_bound hφ g (M := (M:ℝ)) (hM.mono fun x hx ↦
    by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hx)
  refine h.trans_eq ?_
  change ENNReal.ofReal (M*L) + ENNReal.ofReal (M*H) = _
  change ENNReal.ofReal ((M:ℝ)*L) + ENNReal.ofReal ((M:ℝ)*H) = ENNReal.ofReal (L+H) * (M:ℝ≥0∞)
  simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg M), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add hL hH,
    add_mul]
  ac_rfl

end Mazya
