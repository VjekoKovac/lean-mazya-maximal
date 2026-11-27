# Independent AI review of proof samples

An AI reviewer who did not write the proofs below inspected the following steps against §§2–3 of [arXiv:2605.17663v2](https://arxiv.org/abs/2605.17663v2). The reviewer wrote the separate Hardy–Littlewood strong-type, diamond L² and diamond-evaluation modules, so those are outside this independent sample.

* **Cutoff and decomposition.** In `exists_cutoff`, applying the increasing smooth transition to 2 − t gives the correct nonincreasing plateau function. In `symbol_partition`, the band indexing begins at 1 in the paper and at k + 1 in Lean. The finite multipliers telescope to a single cutoff, eventually exactly one at every specified frequency. This identity alone gives pointwise stabilization of the symbol. The L² convergence argument is a separate application of Plancherel and dominated convergence in `Reconstruction.lean`.
* **Cancellation and summation.** The proof of `diamond_le_sharp` uses reflection in the center to cancel a constant before estimating a vector-valued integral by its integral of norms. In `dyadic_cancellation_sum`, the piecewise tail estimate telescopes at t and 2t and bounds the full sum by 4. The input r is strictly positive, the bound is uniform for arbitrarily large and small r, and adding the j = 0 term is harmless.
* **Lacunary moments.** The recurrence for `sineSum` spells out the frequencies 2, 4, …, 2ᴺ. Translation by 1/4 negates the first sine and preserves all higher terms, so averaging the two powers eliminates odd cross terms. The resulting second moment is N/2 and the fourth moment is at most 2N². The lower estimate in `osc_lower` is uniform in the real scalar subtracted and in the center of the interval. These moment arguments give an elementary proof for this frequency sequence in place of the paper's appeal to Zygmund.
* **Conversion to a sharp maximal lower bound.** The geometric estimate in `sharp_lacunary_lower` uses the genuine Euclidean unit ball. The proof includes a product cylinder and converts its first-coordinate interval of length one into the oscillation bound. For a complex ball average a it bounds |S − Re a| by |S − a|. The positive constant `sliceConstant n` depends on the dimension only. The variable n in this lemma is the number of transverse coordinates, so the case n = 0 supplies the one-dimensional bound. The function may be arbitrary outside the radius-two ball for this local lower bound.

The reviewer ran `lake env lean` on the commands below in a project with the pinned mathlib. Each command printed exactly the same three transitive axioms, `[propext, Classical.choice, Quot.sound]`.

```lean
import Mazya.Negative
import Mazya.LittlewoodPaley
import Mazya.Positive

#print axioms Mazya.exists_cutoff
#print axioms Mazya.symbol_partition
#print axioms Mazya.diamond_le_sharp
#print axioms Mazya.dyadic_cancellation_sum
#print axioms Mazya.Lacunary.second_moment
#print axioms Mazya.Lacunary.fourth_moment
#print axioms Mazya.Lacunary.osc_lower
#print axioms Mazya.sliceConstant_pos
#print axioms Mazya.sharp_lacunary_lower
```

These checks cover the listed declarations. The whole-Theorem-1 check uses the separate standalone challenge, solution, and verifier records.

## L² multipliers and the reverse-dilation estimate

* `multiplier_ae_projection` identifies two concrete constructions. On Schwartz input its proof uses the Fourier convolution theorem. For a general L² input it uses a sequence of approximating Schwartz functions, continuity of the Fourier multiplier into L², and an almost-everywhere convergent subsequence. At the same time the literal convolution evaluations converge at each x by an L² pairing with the kernel. Countably many null sets suffice for this subsequence. The result gives exactly the almost-everywhere equality needed to pass from the formal Fourier multiplier to the definition used in the public challenge.
* `projection_rescale` uses the positive real factor R with g(x) = f(x/R) almost everywhere; the Fourier multiplier correspondingly changes to a(ξ/R), and the evaluation point becomes x/R. The factors Rⁿ and R⁻ⁿ cancel in the integral. In `besovNorm_dilate_down`, the low projection of the dilated input is the sum of the original low projection and exactly m high projections. The other projection indices shift by m. Taking the triangle inequality and essential supremum therefore costs a factor at most m + 1. At m = 0 it reduces to a loss of 1. This is the reverse-dilation direction of the paper's argument; a uniform original-scale bound in the opposite direction requires a separate proof.

The reviewer also built `ComponentSolution` and `Mazya.BesovDilation`, then ran an additional `lake env lean` check. Its imports were `ComponentSolution`, `Mazya.Multipliers`, and `Mazya.BesovDilation`. Each of the following six declarations reported exactly `[propext, Classical.choice, Quot.sound]` under `#print axioms`: `Mazya.lacunary_unit_interval`, `Mazya.dyadic_radius_sum`, `Mazya.multiplier_ae_projection`, `Mazya.projection_rescale`, `Mazya.projection_low_telescoping`, and `Mazya.besovNorm_dilate_down`.

After assembly, the reviewer independently ran `lake env lean` on the following file.

```lean
import Solution
#print axioms Mazya.theorem_1
#check @Mazya.theorem_1
```

The command exited successfully with the following output.

```text
'Mazya.theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound]
Mazya.theorem_1 : ∀ (n : ℕ),
  0 < n → ∀ (φ : ℝ → ℝ), Mazya.IsCutoff φ → Mazya.BoundedOnB φ Mazya.diamond ∧ ¬Mazya.BoundedOnB φ Mazya.sharp
```
