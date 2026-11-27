/-
The covering argument is adapted from the Carleson project, distributed under
the Apache License 2.0, commit f7487cc9da4d1e73f009dc0280cd5b958f3e2c78,
Carleson/ToMathlib/HardyLittlewood.lean, section MeasureBiUnionBall.
-/
module

public import Mazya.Definitions
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Tactic

/-! # A covering estimate for the Hardy–Littlewood maximal inequality

The Vitali subfamily selected by Mathlib is disjoint. Enlarging its balls by
a factor of four covers the original union and increases volume by 4ⁿ.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Vitali
open scoped ENNReal NNReal

namespace Mazya.HardyLittlewood

private theorem volume_quadruple_ball {n : ℕ} [NeZero n] (x : Domain n) (r : ℝ) :
    volume (ball x (4 * r)) = (4 : ℝ≥0∞) ^ n * volume (ball x r) := by
  simp_rw [InnerProductSpace.volume_ball, ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
    ENNReal.ofReal_ofNat, mul_pow, mul_assoc]
  simp

section MeasureBiUnionBall

variable {n : ℕ} [NeZero n] {ι : Type*} {𝓑 : Set ι} {c : ι → Domain n} {r : ι → ℝ}

private theorem measure_biUnion_le_lintegral_aux
    (l : ℝ≥0∞) (u : Domain n → ℝ≥0∞) (R : ℝ) (hR : ∀ a ∈ 𝓑, r a ≤ R)
    (h2u : ∀ i ∈ 𝓑, l * volume (ball (c i) (r i)) ≤ ∫⁻ x in ball (c i) (r i), u x ∂volume) :
    l * volume (⋃ i ∈ 𝓑, ball (c i) (r i)) ≤ ((4 : ℝ≥0∞) ^ n) * ∫⁻ x, u x ∂volume := by
  let 𝓑' := { a ∈ 𝓑 | 0 < r a }
  obtain ⟨B, hB𝓑, hB, h2B⟩ := exists_disjoint_subfamily_covering_enlargement_ball
    𝓑' c r R (fun a ha => hR a ha.1) (2 ^ 2) (by norm_num)
  have : Countable B := hB.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun a ha => nonempty_ball.mpr (hB𝓑 ha).right)
  have disj := fun i j hij ↦
    hB (Subtype.coe_prop i) (Subtype.coe_prop j) (Subtype.coe_ne_coe.mpr hij)
  calc
    l * volume (⋃ i ∈ 𝓑, ball (c i) (r i)) ≤ l * volume (⋃ i ∈ B, ball (c i) (2 ^ 2 * r i)) := by
      refine mul_right_mono ((volume : Measure (Domain n)).mono fun x hx ↦ ?_)
      push _ ∈ _ at hx
      rcases hx with ⟨i, i𝓑, hi⟩
      have i𝓑' : i ∈ 𝓑' := .intro i𝓑 (nonempty_ball.mp (nonempty_of_mem hi))
      obtain ⟨b, bB, hb⟩ := h2B i i𝓑'
      exact mem_iUnion₂.mpr ⟨b, bB, hb <| mem_ball.mpr hi⟩
    _ ≤ l * ∑' i : B, volume (ball (c i) (2 ^ 2 * r i)) :=
      mul_right_mono <| measure_biUnion_le volume this fun i ↦ ball (c i) (2 ^ 2 * r i)
    _ ≤ l * ∑' i : B, ((4 : ℝ≥0∞) ^ n) * volume (ball (c i) (r i)) := by
      refine mul_right_mono <| tsum_le_tsum (fun i ↦ ?_)
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, volume_quadruple_ball]
    _ = ((4 : ℝ≥0∞) ^ n) * ∑' i : B, l * volume (ball (c i) (r i)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← mul_assoc, ← mul_assoc, mul_comm l]
    _ ≤ ((4 : ℝ≥0∞) ^ n) * ∑' i : B, ∫⁻ x in ball (c i) (r i), u x ∂volume := by
      gcongr; exact h2u _ (hB𝓑 (Subtype.coe_prop _)).left
    _ = ((4 : ℝ≥0∞) ^ n) * ∫⁻ x in ⋃ i ∈ B, ball (c i) (r i), u x ∂volume := by
      congr; simpa using (lintegral_iUnion (fun i ↦ measurableSet_ball) disj u).symm
    _ ≤ ((4 : ℝ≥0∞) ^ n) * ∫⁻ x, u x ∂volume := by
      gcongr; exact Measure.restrict_le_self

variable (𝓑 r) in
def tr (k : ℕ) : Set ι := {i | i ∈ 𝓑 ∧ r i ≤ k}

lemma tr_mono : Monotone (tr 𝓑 r) := by
  intro i j hij
  rintro k ⟨hi₁, hi₂⟩
  exact ⟨hi₁, hi₂.trans (Nat.cast_le.mpr hij)⟩

lemma tr_union (𝓑) (r : ι → ℝ) : 𝓑 = ⋃ k, tr 𝓑 r k := by
  apply eq_of_subset_of_subset
  · intro i hi
    rcases exists_nat_ge (r i) with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, hi, hk⟩
  · intro i hi
    exact (mem_iUnion.mp hi).elim (fun _ p => p.left)

/-- A Vitali covering bounds the measure of a union of large-average balls. -/
theorem measure_biUnion_le_lintegral
    (𝓑 : Set ι) (l : ℝ≥0∞) (u : Domain n → ℝ≥0∞)
    (h2u : ∀ i ∈ 𝓑, l * volume (ball (c i) (r i)) ≤ ∫⁻ x in ball (c i) (r i), u x ∂volume) :
    l * volume (⋃ i ∈ 𝓑, ball (c i) (r i)) ≤ ((4 : ℝ≥0∞) ^ n) * ∫⁻ x, u x ∂volume := by
  have : volume (⋃ i ∈ 𝓑, ball (c i) (r i)) = ⨆ k, volume (⋃ i ∈ tr 𝓑 r k, ball (c i) (r i)) := by
    conv_lhs => rw [tr_union 𝓑 r, biUnion_iUnion]
    have : Monotone (⋃ x ∈ tr 𝓑 r ·, ball (c x) (r x)) :=
      fun i j hij ↦ biUnion_mono (tr_mono hij) (fun _ _ ↦ by rfl)
    rw [this.measure_iUnion]
  rw [this, ENNReal.mul_iSup]
  exact iSup_le fun R ↦
    measure_biUnion_le_lintegral_aux l u R (fun i hi ↦ hi.2) (fun i hi ↦ h2u i hi.1)

end MeasureBiUnionBall

end Mazya.HardyLittlewood
