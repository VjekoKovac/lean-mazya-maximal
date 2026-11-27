# Verification record

The declaration submitted to Lean Comparator is `Mazya.theorem_1`. One proof establishes the conjunction in the introduction of arXiv:2605.17663v2 for the concrete operators and space. [Standalone specification](../Challenge.lean) · [Proof](../Solution.lean)

## Reproduce the checks

The working toolchain is Lean 4.36.0. The Mathlib commit is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Linux build host used a cache of this pinned Mathlib. A fresh checkout can fetch its compiled dependencies with `lake exe cache get`. The [toolchain record](checks/toolchain.txt) includes versions and executable hashes.

```sh
lake build Mazya Challenge Solution ComponentChallenge ComponentSolution
lake env lean Axioms.lean
lake env lean ComponentAxioms.lean
bash scripts/verify-comparator.sh comparator.json
bash scripts/verify-comparator.sh comparator.components.json
```

The local machine ran both Comparator commands under the offline namespace launcher documented in [comparator-method.md](checks/comparator-method.md). The [main build](checks/build.txt), [main axiom report](checks/axioms.txt), [main Comparator](checks/comparator.txt), [component axioms](checks/components-axioms.txt) and [component Comparator](checks/components-comparator.txt) are actual transcripts. The checked inputs have recorded [main file hashes](checks/theorem-inputs.txt) and [component file hashes](checks/components-inputs.txt).

## Trust and scope

The complete dependency report for `Mazya.theorem_1` is `[propext, Classical.choice, Quot.sound]`. The solution and proof modules contain no placeholders or custom axioms. The one hole in `Challenge.lean` and two holes in `ComponentChallenge.lean` specify the obligations in separate environments. Comparator checks the actual solution against these statements. The main comparison passed in Lean, NanoDa and con-ron. The con-ron replay accepted 55,716 declarations. The build also reports a tactic-style warning in KernelScaling.lean. The two supplementary targets check the explicit lacunary lower bound and the dyadic sum bound. The only permitted axioms for every target are the three listed above.

Exact estimates, including the second and fourth moments, the constant 1/16 in the lacunary lower bound, and the dyadic bound 4, are Lean theorems. The arithmetic tactics construct proof terms checked by the kernels. No native evaluation oracle supports the theorem.

The independent statement check and the sampled proof and clarity checks are AI reviews. These records describe their scope and the declarations each reviewer inspected. No human review is claimed. [Statement](../reviews/statement.md) · [Positive estimates](../reviews/proof.md) · [Additional proof checks](../reviews/proof-samples.md) · [Frequency bounds](../reviews/frequency-estimates.md) · [Unboundedness](../reviews/negative.md)

The stronger assertion in Proposition 7 that a single input has sharp maximal function outside the space is outside the proof scope. The checked Palomar inputs comprise the metadata schema, registry metadata minimum, Lean source checks and Comparator configurations. Acceptance by the hosted registry requires a separate submission. Local transcripts do not establish a hosted GitHub Actions run or registry acceptance. [Palomar input checks](checks/palomar-inputs.txt)

## Source and reuse

The uploaded manuscript and bibliography were compared byte for byte against the two corresponding members of the versioned arXiv source archive. The [source comparison](checks/source.txt) gives the digests. [arXiv source archive](https://arxiv.org/src/2605.17663v2)

Mathlib supplies the Schwartz and L² Fourier transforms, convolution and Hölder estimates, Bochner integration, change of variables for Haar measure, Vitali covering, and the completeness of the ambient function spaces. The proof blueprint identifies their uses. The covering argument in `Mazya/Covering.lean` adapts `MeasureBiUnionBall` from the Apache-2.0 Carleson formalization. [Upstream proof](https://github.com/fpvandoorn/carleson/blob/f7487cc9da4d1e73f009dc0280cd5b958f3e2c78/Carleson/ToMathlib/HardyLittlewood.lean)

The checking script credits its PalomarTemplate source. The Durcik–Fraccaroli–Roos project served as a repository organization example. [Verifier script](../scripts/verify-comparator.sh) · [lean-dfr](https://github.com/roos-j/lean-dfr)
