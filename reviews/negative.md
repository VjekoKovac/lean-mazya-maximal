# Independent AI review of the sharp-operator argument

An AI reviewer who worked on the positive estimate read the negative proof and compared it with Section 3 of Vjekoslav Kovač's *A Banach space that distinguishes two maximal operators*, arXiv:2605.17663v2. The review covered the two operator norms, the dimensions, the actual test inputs, the dependence of the constants, the use of equivalence classes and the final contradiction.

| Question checked | Finding |
| --- | --- |
| Which sequence enters the sharp bound? | `Lacunary.sineSum_eq_sum` identifies the recursive polynomial with precisely the frequencies 2 through 2ᴺ in dyadic steps. `testFunction` multiplies this polynomial in the first coordinate by a smooth real cutoff equal to one on the radius-two ball and zero outside the radius-three ball. The test functions enter the same complex L² space as the other inputs. |
| How is the lacunary estimate justified? | Instead of importing Zygmund's general theorem, the code proves the second moment N/2 and fourth moment at most 2N² by a quarter-period translation. The resulting first absolute moment is at least √N/16. Oddness and periodicity give this same lower bound after subtracting any real constant on any unit interval. These constants do not depend on N. |
| Does the estimate apply to the actual sharp operator? | `sharp_lacunary_lower` integrates over a cylinder inside the unit ball about the evaluation point. The interval along the first axis has length one. Its transverse section has radius 1/2. Taking the real part of the complex ball mean gives a lower bound for the modulus in the sharp operator. In ambient dimension d = n + 1 the constant is the n-dimensional volume of the half-unit ball divided by 16 times the d-dimensional volume of the unit ball. It is positive also for n = 0. |
| Is the input bound uniform? | `FrequencyPackets` uses the shifted Fourier transform of the fixed Schwartz envelope, the dyadic annular support and decay of the envelope away from its center. `PacketSums` sums these bounds before taking the supremum over all bands. `TestBesov` identifies the sine inputs with the differences of the positive and negative modulation packets. The fixed-envelope constants in the final estimate are independent of N and of the tested band. |
| Why do the dilated functions have bounded full norm? | The proof uses N = 4ᵏ and dilation factor 2²ᵏ = N, an infinite subsequence of the paper's choice. Dyadic expansion has a uniform bound on the inhomogeneous Besov part. For the L² part the factor is N⁻ᵈᐟ² against the original O(√N) estimate, which is bounded in every d ≥ 1. The inverse dilation costs at most 2k + 1 in the Besov norm. These are the expansion and contraction in the directions required by the proof. |
| How is the ball lower bound detected in the Besov norm? | The formalization uses a bandlimited nonnegative Schwartz test in place of the paper's compactly supported spatial mollifier. Its Fourier transform vanishes outside the unit frequency ball and it has strictly positive mass in the unit spatial ball. The low-frequency multiplier equals one on that Fourier support. Positivity of the rescaled output on the entire space ensures that the tail of the test cannot cancel the ball contribution. |
| Does the contradiction address the full boundedness predicate? | Assuming boundedness supplies one finite bound C for all inputs, and a B-valued output representing the actual sharp function almost everywhere for each input. A positive homothety preserves null sets. The lower bound on the rescaled output grows as 2ᵏ, while its allowed Besov bound is at most a fixed multiple of 2k + 1. This contradicts boundedness. The separate single-input assertion in Proposition 7 is outside this proof. |

The source's index N denotes the number of sine frequencies. Lean uses `n` for the number of coordinates transverse to the first coordinate in these lemmas. Thus `sharp_unbounded hφ 0` is the one-dimensional assertion.

## Independent Lean check

The reviewer ran `lake build Mazya.SharpUnbounded` and checked the following declarations with `lake env lean` in the pinned project. Each output line reported the same three dependencies, `[propext, Classical.choice, Quot.sound]`.

```lean
import Mazya.SharpUnbounded
#print axioms Mazya.Lacunary.osc_lower
#print axioms Mazya.testFunction_sharp_lower
#print axioms Mazya.testFunction_l2
#print axioms Mazya.testFunction_besov_uniform
#print axioms Mazya.besovNorm_dilate_up
#print axioms Mazya.besovNorm_dilate_down
#print axioms Mazya.scaled_test_uniform
#print axioms Mazya.ball_lower_le_besov
#print axioms Mazya.sharp_unbounded
```
