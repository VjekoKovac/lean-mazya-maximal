# Independent AI review of four proof modules

An OpenAI Codex AI reviewer who did not write these four modules inspected their definitions, proof terms at source level, connection to Theorem 1, and the results of the Lean checks below. The review concerns the covering estimate, the maximal L² estimate, its application to the diamond operator, and the one-dimensional lacunary lower bound.

## Covering and Hardy–Littlewood estimates

In `Covering.lean` the measurable union estimate initially requires a uniform upper bound on radii. Mathlib's Vitali lemma gives a disjoint subfamily whose fourfold enlargements cover the union. Positivity of the selected radii makes the balls nonempty, so second countability implies the selected family is countable. Lebesgue volume grows by exactly $4^n$ on enlargement. Truncating the original radii by positive integers and taking an increasing union removes the upper bound. This argument covers arbitrary unbounded families of Euclidean balls.

In `HardyLittlewood.lean` each uncentered average contributes only at points inside its ball. Centered positive-radius averages are therefore included. I checked the threshold and constants in the distribution estimate. On a ball where the average exceeds $2t$, removing the part of the input of height at most $t$ leaves average at least $t$. Integrating the resulting weak estimate for the truncated input gives the factor $2\cdot4^n$ for half the maximal function. Squaring the factor two needed to recover the full maximal function gives $8\cdot4^n$. The monotone sequence of finite caps permits pointwise infinite suprema throughout this argument.

## Diamond operator on L²

`DiamondL2.lean` gives an L² representative of the actual extended-valued maximal function for each complex L² input in every positive dimension. For each fixed radius the proof of continuity in the center discards the center and boundary sphere, both Lebesgue null sets. An integrable majorant on a compact ball controls the nearby centers. The supremum over all positive real radii is measurable by lower semicontinuity. The norm of the vector average is bounded by the average of the complex input norm. The resulting second moment proves almost-everywhere finiteness before conversion using `ENNReal.toReal`. The representative is a.e. the nonnegative real scalar embedded in ℂ. The bound has finite constant $\sqrt{8\cdot4^n}$, independent of the input.

## Lacunary sums

`Lacunary.lean` proves the needed special case of the cited lacunary-series result directly. The explicit sum has frequencies $2^1,\ldots,2^N$. A quarter-period shift negates the first sine and preserves its higher-frequency tail, canceling the odd terms after pairing. The second moment is exactly $N/2$. Expanding the fourth power and using the preceding second moment gives an upper bound $2N^2$. I checked the pointwise truncation inequality used to obtain the first absolute moment, including the separate $N=0$ branch. Oddness and periodicity extend the lower bound $\sqrt N/16$ to the absolute deviation from every real constant on every interval of length one. These are the frequencies, normalization, and uniformity needed for the one-dimensional estimate used inside the Euclidean ball.

## Reproduction and scope

I ran the following in the project root with the pinned toolchain and dependency manifest.

```sh
lake build Mazya.Covering Mazya.HardyLittlewood Mazya.DiamondL2 Mazya.Lacunary
```

The output was `Build completed successfully (7281 jobs).` This was an incremental build. I then ran `lake env lean /tmp/mazya-independent-review.lean` with the following contents.

```lean
import Mazya.Covering
import Mazya.HardyLittlewood
import Mazya.DiamondL2
import Mazya.Lacunary
#print axioms Mazya.HardyLittlewood.measure_biUnion_le_lintegral
#print axioms Mazya.HardyLittlewood.uncentered_second_moment
#print axioms Mazya.diamond_l2_bound
#print axioms Mazya.Lacunary.second_moment
#print axioms Mazya.Lacunary.fourth_moment
#print axioms Mazya.Lacunary.first_moment_lower
#print axioms Mazya.Lacunary.osc_lower
```

Lean printed the following.

```text
'Mazya.HardyLittlewood.measure_biUnion_le_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.HardyLittlewood.uncentered_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.diamond_l2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.Lacunary.second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.Lacunary.fourth_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.Lacunary.first_moment_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.Lacunary.osc_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The sampled declarations had precisely the three permitted axioms. This review covers the four specified ingredient modules. The separate end-to-end build, comparator result and axiom audit establish the verification status of the final theorem.
