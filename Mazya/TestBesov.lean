module

public import Mazya.PacketSums
public import Mazya.TestFunctions

/-! The uniform Besov bound for the paper's actual compactly supported inputs. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform
open scoped NNReal ENNReal SchwartzMap FourierTransform RealInnerProductSpace
namespace Mazya

private def testEnvelope (n : ℕ) : 𝓢(Domain (n+1), ℂ) :=
  ((testCutoff (n+1)).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (testCutoff (n+1)).contDiff)

private def testMode (n k : ℕ) : Domain (n+1) := EuclideanSpace.single 0 ((2:ℝ)^(k+1))

private theorem phase_difference (u : ℝ) :
    ((2*Complex.I : ℂ)⁻¹) * ((𝐞 u : ℂ) - (𝐞 (-u) : ℂ)) = (Real.sin (2*Real.pi*u) : ℂ) := by
  simp only [Real.fourierChar_apply, mul_neg, Complex.ofReal_neg, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  field_simp
  ring

/-- Identifies the packet construction with the paper's actual sine-polynomial input. -/
private theorem testFunction_packets (n N : ℕ) :
    testFunction n N = sinePackets (𝓕 (testEnvelope n)) (testMode n) N := by
  ext x
  rw [testFunction_apply, Lacunary.sineSum_eq_sum]
  simp only [sinePackets, smul_apply, sum_apply, sub_apply,
    smul_eq_mul, Complex.ofReal_sum, wavePacket_apply, fourierInv_fourier_eq, Circle.smul_def]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hm : inner ℝ (testMode n k) x = 2^(k+1)*x 0 := by simp [testMode, EuclideanSpace.inner_single_left]
  rw [inner_neg_left, hm]
  change ((testCutoff (n+1) x : ℂ) * _) =
    (2*Complex.I : ℂ)⁻¹ * (_ * (testCutoff (n+1) x : ℂ) - _ * (testCutoff (n+1) x : ℂ))
  rw [← sub_mul, ← mul_assoc, phase_difference]
  rw [mul_comm _ ((testCutoff (n+1) x : ℂ))]
  congr 3
  ring

/-- Kovač's first estimate in Section 3: the Besov norms of F_N are uniformly
bounded in N, for the fixed cutoff in testFunction and every admissible φ. -/
theorem testFunction_besov_uniform {φ : ℝ → ℝ} (hφ : IsCutoff φ) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ N : ℕ, besovNorm φ ((testFunction n N).toLp 2) ≤ C := by
  obtain ⟨C,hC⟩ := uniform_besov_sinePackets hφ (Nat.succ_pos n)
    (𝓕 (testEnvelope n)) (testMode n) (fun k => by simp [testMode, EuclideanSpace.single, Real.norm_of_nonneg (show 0 ≤ (2:ℝ)^(k+1) by positivity)])
  refine ⟨C, fun N => ?_⟩
  rw [testFunction_packets n N]
  exact hC N

end Mazya
