module

public import Mazya.Embedding
public import Mazya.ProjectionL2
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic

/-! Completeness for the full sum norm in the introduction. A Cauchy sequence
first converges in L². Each fixed convolution then converges pointwise by the
L² pairing. Fatou's inequality transfers the uniform bounds on all its bands. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped FourierTransform ENNReal Topology SchwartzMap

namespace Mazya

variable {n : ℕ} {φ : ℝ → ℝ}

private def symbol (φ : ℝ → ℝ) : ℕ → Domain n → ℂ
  | 0 => lowSymbol φ
  | k + 1 => bandSymbol φ k

private theorem schwartz_kernel (hφ : IsCutoff φ) (k : ℕ) :
    ∃ h : 𝓢(Domain n, ℂ), (h : Domain n → ℂ) = 𝓕⁻ (symbol φ k) := by
  cases k with
  | zero => exact lowKernel_schwartz hφ
  | succ k => exact bandKernel_schwartz hφ k

private theorem kernel_memLp (hφ : IsCutoff φ) (k : ℕ) :
    MemLp (𝓕⁻ (@symbol n φ k)) 2 volume := by
  obtain ⟨H,hH⟩ := schwartz_kernel (n := n) hφ k
  exact hH ▸ H.memLp 2

private def piece (φ : ℝ → ℝ) (k : ℕ) (f : L2 n) : ℝ≥0∞ :=
  eLpNorm (projection (symbol φ k) f) ∞ volume

private theorem bNorm_eq_pieces (φ : ℝ → ℝ) (f : L2 n) :
    bNorm φ f = piece φ 0 f + (⨆ k, piece φ (k+1) f) + ‖f‖ₑ := rfl

private theorem piece_le (φ : ℝ → ℝ) (k : ℕ) (f : L2 n) :
    piece φ k f ≤ bNorm φ f := by
  rw [bNorm_eq_pieces]
  cases k with
  | zero => exact le_self_add.trans le_self_add
  | succ k => exact (le_iSup (fun j => piece φ (j+1) f) k).trans (le_add_self.trans le_self_add)

private theorem two_le (φ : ℝ → ℝ) (f : L2 n) : ‖f‖ₑ ≤ bNorm φ f :=
  le_add_self

private theorem piece_add_le (hφ : IsCutoff φ) (k : ℕ) (f g : L2 n) :
    piece φ k (f+g) ≤ piece φ k f + piece φ k g := by
  have he : projection (symbol φ k) (f+g) =
      projection (symbol φ k) f + projection (symbol φ k) g := by
    funext x
    simp only [Pi.add_apply, ← projectionEvalCLM_apply (kernel_memLp hφ k), map_add]
  unfold piece
  rw [he]
  exact eLpNorm_add_le (by simp)

theorem bNorm_add_le (hφ : IsCutoff φ) (f g : L2 n) :
    bNorm φ (f+g) ≤ bNorm φ f + bNorm φ g := by
  simp only [bNorm_eq_pieces]
  have hh : (⨆ k, piece φ (k+1) (f+g)) ≤ (⨆ k, piece φ (k+1) f) +
      (⨆ k, piece φ (k+1) g) :=
    iSup_le fun k => (piece_add_le hφ (k+1) f g).trans (add_le_add (le_iSup (fun j => piece φ (j+1) f) k) (le_iSup (fun j => piece φ (j+1) g) k))
  calc
    _ ≤ (piece φ 0 f + piece φ 0 g) +
        ((⨆ k, piece φ (k+1) f) + (⨆ k, piece φ (k+1) g)) + (‖f‖ₑ + ‖g‖ₑ) :=
      add_le_add (add_le_add (piece_add_le hφ 0 f g) hh) (eNorm_add_le ..)
    _ = _ := by ac_rfl

private theorem piece_closed_bound (hφ : IsCutoff φ) (k : ℕ) (u : ℕ → L2 n) (f : L2 n)
    (hu : Tendsto u atTop (𝓝 f)) {C : ℝ≥0∞} (hb : ∀ᶠ j in atTop, piece φ k (u j) ≤ C) :
    piece φ k f ≤ C := by
  obtain ⟨H,hH⟩ := schwartz_kernel (n := n) hφ k
  have hm (v : L2 n) : AEStronglyMeasurable (projection (symbol φ k) v) volume := (projection_measurable (symbol φ k) v (hH ▸ H.continuous.measurable)).aestronglyMeasurable
  exact Lp.eLpNorm_le_of_ae_tendsto hb (fun j => hm (u j)) (hm f)
    (Eventually.of_forall fun x => ((continuous_projection_eval (kernel_memLp hφ k) x).tendsto f).comp hu)

/-- Every B-Cauchy sequence converges in the very same B-norm to a member of B. -/
theorem bNorm_complete (hφ : IsCutoff φ) (u : ℕ → L2 n) (hu : ∀ j, u j ∈ B φ)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, bNorm φ (u i - u j) ≤ ENNReal.ofReal ε) :
    ∃ f ∈ B φ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, bNorm φ (f-u i) ≤ ENNReal.ofReal ε := by
  have h2 : CauchySeq u := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := hc (ε/2) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have h := (two_le φ _).trans (hN i hi j hj)
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h |>.trans_lt (by linarith)
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete h2
  have hlim (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ i ≥ N, bNorm φ (f-u i) ≤ ENNReal.ofReal ε := by
    let δ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := hc δ hδ
    refine ⟨N, fun i hi => ?_⟩
    have ht : Tendsto (fun j => u j - u i) atTop (𝓝 (f-u i)) := hf.sub tendsto_const_nhds
    have hb : ∀ᶠ j in atTop, bNorm φ (u j - u i) ≤ ENNReal.ofReal δ :=
      (eventually_ge_atTop N).mono fun j hj => hN j hj i hi
    have hk (k : ℕ) : piece φ k (f-u i) ≤ ENNReal.ofReal δ :=
      piece_closed_bound hφ k _ _ ht (hb.mono fun j hj => (piece_le φ k _).trans hj)
    have hL : ‖f-u i‖ₑ ≤ ENNReal.ofReal δ := le_of_tendsto ht.eNorm
      (hb.mono fun j hj => (two_le φ _).trans hj)
    rw [bNorm_eq_pieces]
    calc
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
        add_le_add (add_le_add (hk 0) (iSup_le fun k => hk (k+1))) hL
      _ = _ := by rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]; congr 1; dsimp [δ]; ring
  obtain ⟨N,hN⟩ := hlim 1 zero_lt_one
  refine ⟨f, ?_, hlim⟩
  have ha := bNorm_add_le hφ (f-u N) (u N)
  rw [sub_add_cancel] at ha
  exact ha.trans_lt (ENNReal.add_lt_top.mpr ⟨(hN N le_rfl).trans_lt ENNReal.ofReal_lt_top, hu N⟩)

/-- Complex homogeneity, including the zero scalar and infinite extended norms. -/
theorem bNorm_smul (hφ : IsCutoff φ) (c : ℂ) (f : L2 n) :
    bNorm φ (c • f) = ‖c‖ₑ * bNorm φ f := by
  have h (k : ℕ) : piece φ k (c • f) = ‖c‖ₑ * piece φ k f := by
    have he : projection (symbol φ k) (c • f) = c • projection (symbol φ k) f := by
      funext x
      simp only [Pi.smul_apply, ← projectionEvalCLM_apply (kernel_memLp hφ k), map_smul]
    unfold piece
    rw [he, eLpNorm_const_smul]
  simp only [bNorm_eq_pieces, h, eNorm_smul, ENNReal.mul_iSup, mul_add]

theorem bNorm_zero (hφ : IsCutoff φ) : bNorm φ (0 : L2 n) = 0 := by
  simpa using bNorm_smul hφ (0 : ℂ) (0 : L2 n)

/-- B as a vector subspace of complex L². -/
def bSubmodule (n : ℕ) {φ : ℝ → ℝ} (hφ : IsCutoff φ) : Submodule ℂ (L2 n) where
  carrier := B φ
  zero_mem' := by change bNorm _ _ < ⊤; rw [bNorm_zero hφ]; exact ENNReal.zero_lt_top
  add_mem' := fun hf hg => (bNorm_add_le hφ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hf,hg⟩)
  smul_mem' := by
    intro c f hf
    change bNorm _ _ < ⊤
    rw [bNorm_smul hφ]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

/-- The carrier of the subspace equipped below with its own Besov-plus-L² norm. -/
def BSpace (n : ℕ) {φ : ℝ → ℝ} (hφ : IsCutoff φ) := ↥(bSubmodule n hφ)

namespace BSpace

variable {hφ : IsCutoff φ}

instance : AddCommGroup (BSpace n hφ) :=
  inferInstanceAs (AddCommGroup ↥(bSubmodule n hφ))

instance : Module ℂ (BSpace n hφ) :=
  inferInstanceAs (Module ℂ ↥(bSubmodule n hφ))

/-- Inclusion in L², forgetting the Besov norm. -/
def toL2 (f : BSpace n hφ) : L2 n := f.val

instance : Norm (BSpace n hφ) where norm f := (bNorm φ f.toL2).toReal

theorem normCore : NormedSpace.Core ℂ (BSpace n hφ) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    change (bNorm φ (c • f.toL2)).toReal = ‖c‖ * (bNorm φ f.toL2).toReal
    rw [bNorm_smul hφ, ENNReal.toReal_mul, toReal_eNorm]
  norm_triangle f g := by
    change (bNorm φ (f.toL2 + g.toL2)).toReal ≤ (bNorm φ f.toL2).toReal + (bNorm φ g.toL2).toReal
    rw [← ENNReal.toReal_add (a := bNorm φ f.toL2) (b := bNorm φ g.toL2) f.property.ne g.property.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.property.ne, g.property.ne⟩)
      (bNorm_add_le hφ _ _)
  norm_eq_zero_iff f := by
    change (bNorm φ f.toL2).toReal = 0 ↔ f = 0
    constructor
    · intro hf
      have hz := ((ENNReal.toReal_eq_zero_iff _).mp hf).resolve_right f.property.ne
      have hL := (two_le φ f.toL2).trans_eq hz
      apply Subtype.ext
      exact eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp hL)
    · rintro rfl
      change (bNorm φ (0 : L2 n)).toReal = 0
      rw [bNorm_zero hφ, ENNReal.toReal_zero]

instance : NormedAddCommGroup (BSpace n hφ) := NormedAddCommGroup.ofCore normCore
instance : NormedSpace ℂ (BSpace n hφ) := NormedSpace.ofCore normCore

theorem norm_toL2 (f : BSpace n hφ) : ‖f‖ = (bNorm φ f.toL2).toReal := rfl

/-- B with the exact source norm is complete. -/
instance : CompleteSpace (BSpace n hφ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      bNorm φ ((u i).toL2 - (u j).toL2) ≤ ENNReal.ofReal ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    have hd := (hN i hi j hj).le
    rw [dist_eq_norm, norm_toL2] at hd
    exact (ENNReal.le_ofReal_iff_toReal_le ((u i - u j).property.ne) hε.le).2 hd
  obtain ⟨f,hf,hlim⟩ := bNorm_complete hφ (fun i => (u i).toL2) (fun i => (u i).property) hc
  let v : BSpace n hφ := ⟨f,hf⟩
  refine ⟨v, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hlim (ε/2) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  rw [dist_comm, dist_eq_norm, norm_toL2]
  change (bNorm φ (f-(u i).toL2)).toReal < ε
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN i hi)).trans_lt
    (by rw [ENNReal.toReal_ofReal (by positivity)]; linarith)

end BSpace
end Mazya
