module

public import Mazya.Definitions
public import Mazya.Lacunary
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic

/-! # Dilations and the sharp maximal operator

These lemmas implement the change of scale in Section 3 of Kovač's paper.
The Lebesgue measure in both the integral and the normalizing ball volume is
rescaled explicitly. The eLpNorm calculation uses Mathlib's Haar Jacobian.
-/
@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise
namespace Mazya

/-- Rescaling the integration variable in a Lebesgue average rescales its ball.
The Jacobian cancels against the volume in the denominator. -/
theorem ballAverage_dilate {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : Domain n → V) {c : ℝ} (hc : 0 < c) (x : Domain n) (r : ℝ) :
    (⨍ y in ball x r, f (c • y)) = ⨍ y in ball (c • x) (c*r), f y := by
  have hset : ball (c • x) (c*r) = c • ball x r := by
    rw [_root_.smul_ball hc.ne', Real.norm_of_nonneg hc.le]
  rw [hset, setAverage_eq, setAverage_eq, Measure.setIntegral_comp_smul_of_pos _ _ _ hc,
    smul_smul, measureReal_def, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hc.le _), mul_inv_rev]

/-- Mean oscillation commutes with every positive real dilation. -/
theorem sharpAverage_dilate {n : ℕ} (f : Domain n → ℂ) {c : ℝ} (hc : 0 < c)
    (x : Domain n) (r : ℝ) :
    sharpAverage (fun y ↦ f (c • y)) x r = sharpAverage f (c • x) (c*r) := by
  simp only [sharpAverage, ballAverage_dilate f hc x r]
  exact ballAverage_dilate (fun y ↦ ‖f y - ⨍ z in ball (c • x) (c*r), f z‖) hc x r

/-- The change of radius is a bijection on all positive real radii. This proves
the dilation identity for the sharp maximal operator used in the last proof of Section 3. -/
theorem sharp_dilate {n : ℕ} (f : Domain n → ℂ) {c : ℝ} (hc : 0 < c) (x : Domain n) :
    sharp (fun y ↦ f (c • y)) x = sharp f (c • x) := by
  apply le_antisymm <;> refine iSup_le fun r ↦ ?_
  · rw [sharpAverage_dilate f hc x r]
    exact le_iSup (fun s : {s : ℝ // 0 < s} ↦ ENNReal.ofReal (sharpAverage f (c • x) s))
      ⟨c*r, mul_pos hc r.property⟩
  · refine le_iSup_of_le ⟨r/c, div_pos r.property hc⟩ ?_
    simp [sharpAverage_dilate f hc x, hc.ne', mul_div_cancel₀]


/-- Lebesgue Lᵖ scaling under positive homotheties, including p=∞. -/
theorem eLpNorm_dilate {n : ℕ} (f : Domain n → ℂ) {c : ℝ} (hc : 0 < c)
    (p : ℝ≥0∞) :
    eLpNorm (fun y ↦ f (c • y)) p volume =
      (ENNReal.ofReal ((c ^ n)⁻¹)) ^ (1 / p).toReal * eLpNorm f p volume := by
  let e := (Homeomorph.smul (Units.mk0 c hc.ne') : Domain n ≃ₜ Domain n).toMeasurableEquiv
  change eLpNorm (f ∘ e) p volume = _
  rw [← e.measurableEmbedding.eLpNorm_map_measure]
  change eLpNorm f p (Measure.map (fun y ↦ c • y) volume) = _
  rw [Measure.map_addHaar_smul _ hc.ne', finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hc _)),
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]
  rfl

/-- For p=∞ there is no Jacobian factor in the norm. -/
theorem eLpNorm_top_dilate {n : ℕ} (f : Domain n → ℂ) {c : ℝ} (hc : 0 < c) :
    eLpNorm (fun y ↦ f (c • y)) ∞ volume = eLpNorm f ∞ volume := by
  simp [eLpNorm_dilate f hc]

/-- For p=2 the factor is the inverse square root of the Jacobian. -/
theorem eLpNorm_two_dilate {n : ℕ} (f : Domain n → ℂ) {c : ℝ} (hc : 0 < c) :
    eLpNorm (fun y ↦ f (c • y)) 2 volume =
      (ENNReal.ofReal ((c ^ n)⁻¹)) ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  rw [eLpNorm_dilate f hc]
  norm_num

/-- Split off the coordinate carrying the trigonometric oscillation. -/
private noncomputable def splitCoord (n : ℕ) : Domain (n+1) ≃ᵐ ℝ × Domain n :=
  ((MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

private theorem splitCoord_preserving (n : ℕ) : MeasurePreserving (splitCoord n) := by
  unfold splitCoord
  apply ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0)).trans
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))

private theorem splitCoord_dist {n : ℕ} (x y : Domain (n+1)) :
    dist x y ^ 2 = dist (x 0) (y 0) ^ 2 +
      dist ((splitCoord n x).2) ((splitCoord n y).2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, EuclideanSpace.dist_sq_eq]
  rfl

/-- A unit ball contains the product of a length-one interval in the first
coordinate with a transverse ball of radius 1/2. Integrating over this
cylinder gives an explicit dimension-dependent lower bound. -/
theorem integral_firstCoord_le_ball {n : ℕ} (w : ℝ → ℝ) (hw : Continuous w)
    (hn : ∀ t, 0 ≤ w t) (x : Domain (n+1)) :
    volume.real (ball (0 : Domain n) (1/2)) *
      (∫ t in (x 0 - 1/2)..(x 0 + 1/2), w t) ≤
    ∫ y in ball x 1, w (y 0) := by
  let e := splitCoord n
  let I := Ioc (x 0 - 1/2) (x 0 + 1/2)
  let b := ball (e x).2 (1/2)
  have hi : x 0 - 1/2 ≤ x 0 + 1/2 := by linarith
  have hsub : e ⁻¹' (I ×ˢ b) ⊆ ball x 1 := by
    intro y hy
    rcases hy with ⟨⟨hl,hr⟩,ht⟩
    change x 0 - 1/2 < y 0 at hl
    change y 0 ≤ x 0 + 1/2 at hr
    change dist (e y).2 (e x).2 < 1/2 at ht
    have h1 : dist (y 0) (x 0) ≤ 1/2 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    have h2 := splitCoord_dist y x
    change dist y x ^ 2 = _ + dist (e y).2 (e x).2 ^ 2 at h2
    have h1sq := sq_le_sq₀ (dist_nonneg : 0 ≤ dist (y 0) (x 0)) (by norm_num : (0:ℝ) ≤ 1/2) |>.mpr h1
    have htsq := sq_le_sq₀ (dist_nonneg : 0 ≤ dist (e y).2 (e x).2) (by norm_num : (0:ℝ) ≤ 1/2) |>.mpr ht.le
    change dist y x < 1
    nlinarith
  have hwc : Continuous (fun y : Domain (n+1) ↦ w (y 0)) :=
    hw.comp (PiLp.continuous_apply _ _ _)
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Domain n)))
    w (fun _ ↦ (1 : ℝ)) I b
  have hchange := (splitCoord_preserving n).setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × Domain n ↦ w p.1) (I ×ˢ b)
  rw [intervalIntegral.integral_of_le hi, ← Measure.addHaar_real_ball_center volume (e x).2]
  calc
    _ = ∫ p : ℝ × Domain n in I ×ˢ b, w p.1 := by
      rw [Measure.volume_eq_prod]
      simpa [I, b, mul_comm] using hprod.symm
    _ = ∫ y in e ⁻¹' (I ×ˢ b), w (y 0) := hchange.symm
    _ ≤ _ := setIntegral_mono_set
      ((hwc.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set ball_subset_closedBall)
      (Filter.Eventually.of_forall fun y ↦ hn _) (Filter.Eventually.of_forall hsub)

/-- Enclosing a centered ball in its coordinate cylinder gives the upper
counterpart to the unit-ball slicing inequality. -/
theorem integral_firstCoord_ball_le {n : ℕ} (w : ℝ → ℝ) (hw : Continuous w)
    (hn : ∀ t, 0 ≤ w t) {R : ℝ} (hR : 0 < R) :
    (∫ y : Domain (n+1) in ball 0 R, w (y 0)) ≤
      volume.real (Metric.closedBall (0 : Domain n) R) * ∫ t in -R..R, w t := by
  let e := splitCoord n
  let I := Ioc (-R) R
  let b := Metric.closedBall (0 : Domain n) R
  have he0 : e 0 = 0 := rfl
  have hsub : ball (0 : Domain (n+1)) R ⊆ e ⁻¹' (I ×ˢ b) := by
    intro y hy
    have hdist := splitCoord_dist y 0
    change dist y 0 ^ 2 = dist (y 0) 0 ^ 2 + dist (e y).2 (e 0).2 ^ 2 at hdist
    rw [he0, Prod.snd_zero] at hdist
    have hy' := mem_ball.mp hy
    have hdsq := (sq_lt_sq₀ (dist_nonneg : 0 ≤ dist y 0) hR.le).2 hy'
    have hd1 : dist (y 0) 0 < R := by nlinarith [sq_nonneg (dist (e y).2 0)]
    have hdt : dist (e y).2 0 ≤ R := by nlinarith [sq_nonneg (dist (y 0) 0)]
    rw [Real.dist_eq, sub_zero, abs_lt] at hd1
    exact ⟨⟨hd1.1, hd1.2.le⟩, hdt⟩
  have hI : -R ≤ R := by linarith
  have hwc : Continuous (fun p : ℝ × Domain n ↦ w p.1) := hw.comp continuous_fst
  have hcompact := isCompact_Icc (α:=ℝ) (a := -R) (b := R) |>.prod (isCompact_closedBall (0:Domain n) R)
  have hInt1 : IntegrableOn (fun p : ℝ × Domain n ↦ w p.1) (I ×ˢ b) :=
    (hwc.locallyIntegrable.integrableOn_isCompact hcompact).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hInt : IntegrableOn (fun y : Domain (n+1) ↦ w (y 0)) (e ⁻¹' (I ×ˢ b)) := by
    exact (((splitCoord_preserving n).restrict_preimage_emb e.measurableEmbedding _).integrable_comp_emb
      e.measurableEmbedding).mpr hInt1
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Domain n)))
    w (fun _ ↦ (1 : ℝ)) I b
  have hchange := (splitCoord_preserving n).setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × Domain n ↦ w p.1) (I ×ˢ b)
  rw [intervalIntegral.integral_of_le hI]
  calc
    _ ≤ ∫ y in e ⁻¹' (I ×ˢ b), w (y 0) := setIntegral_mono_set hInt
      (Filter.Eventually.of_forall fun _ ↦ hn _) (Filter.Eventually.of_forall hsub)
    _ = ∫ p : ℝ × Domain n in I ×ˢ b, w p.1 := hchange
    _ = _ := by rw [Measure.volume_eq_prod]; simpa [I, b, mul_comm] using hprod

/-- Geometric constant in the unit-radius mean oscillation estimate. -/
noncomputable def sliceConstant (n : ℕ) : ℝ :=
  (volume.real (ball (0 : Domain (n+1)) 1))⁻¹ *
    volume.real (ball (0 : Domain n) (1/2)) / 16

theorem sliceConstant_pos (n : ℕ) : 0 < sliceConstant n := by
  unfold sliceConstant
  have hvol (m : ℕ) (r : ℝ) (hr : 0 < r) :
      0 < volume.real (ball (0 : Domain m) r) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  exact div_pos (mul_pos (inv_pos.mpr (hvol _ _ one_pos)) (hvol _ _ (by norm_num))) (by norm_num)

/-- Unit-radius lower bound in the sharp-function lemma. The only fact about
the compact cutoff used here is that it is one on the ball of radius two;
the input may therefore be *any* function agreeing there with the lacunary sum. -/
theorem sharp_lacunary_lower {n : ℕ} (N : ℕ) (f : Domain (n+1) → ℂ)
    (hpatch : ∀ y ∈ ball (0 : Domain (n+1)) 2, f y = (Lacunary.sineSum N (y 0) : ℂ))
    (x : Domain (n+1)) (hx : x ∈ ball 0 1) :
    ENNReal.ofReal (sliceConstant n * Real.sqrt N) ≤ sharp f x := by
  let a := ⨍ z in ball x 1, f z
  let w := fun t ↦ ‖(Lacunary.sineSum N t : ℂ) - a‖
  have hw : Continuous w := ((Complex.continuous_ofReal.comp (Lacunary.continuous_sineSum N)).sub
    continuous_const).norm
  have hI : x 0 - 1/2 ≤ x 0 + 1/2 := by linarith
  have hosc := Lacunary.osc_lower N a.re (x 0 - 1/2)
  rw [show x 0 - 1/2 + 1 = x 0 + 1/2 by ring] at hosc
  have hstep : Real.sqrt N / 16 ≤ ∫ t in (x 0 - 1/2)..(x 0 + 1/2), w t := by
    refine hosc.trans (intervalIntegral.integral_mono_on hI
      (((Lacunary.continuous_sineSum N).sub continuous_const).abs.intervalIntegrable _ _)
      (hw.intervalIntegrable _ _) ?_)
    intro t _
    simpa [w] using Complex.abs_re_le_norm ((Lacunary.sineSum N t : ℂ) - a)
  have hball := integral_firstCoord_le_ball w hw (fun t ↦ norm_nonneg _) x
  have heq : (∫ y in ball x 1, w (y 0)) = ∫ y in ball x 1, ‖f y - a‖ := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have hy' : y ∈ ball (0 : Domain (n+1)) 2 := calc
      dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ < 2 := by
        have := add_lt_add (mem_ball.mp hy) (mem_ball.mp hx)
        linarith
    simp [w, hpatch y hy']
  rw [heq] at hball
  refine le_iSup_of_le ⟨1, one_pos⟩ (ENNReal.ofReal_le_ofReal ?_)
  change _ ≤ ⨍ y in ball x 1, ‖f y - a‖
  rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_center volume x]
  calc
    _ = (volume.real (ball (0 : Domain (n+1)) 1))⁻¹ *
          (volume.real (ball (0 : Domain n) (1/2)) * (Real.sqrt N / 16)) := by
      unfold sliceConstant
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hstep measureReal_nonneg).trans hball)
      (inv_nonneg.mpr measureReal_nonneg)

end Mazya
