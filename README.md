# A Banach space that distinguishes two maximal operators

A Lean 4 formalization of Theorem 1 of Vjekoslav Kovač, *A Banach space that distinguishes two maximal operators*. [arXiv:2605.17663v2](https://arxiv.org/abs/2605.17663v2)

For each $n\ge 1$, the Maz'ya–Shaposhnikova operator $M^\diamond$ is bounded on the paper's translation-invariant Banach space $B$, while the Fefferman–Stein sharp maximal operator $M^\sharp$ is unbounded on $B$. The space comprises complex Lebesgue $L^2(\mathbb R^n)$ classes of finite norm

$$
\|f\|_B = \|P_{\le 0}f\|_\infty + \sup_{j\ge1}\|P_j f\|_\infty + \|f\|_2 .
$$

The proof works for every smooth nonincreasing cutoff with the two prescribed plateaux. The operators use every positive real radius. Their outputs are nonnegative and agree almost everywhere with the representatives used in the boundedness statement.

| Entry | Contents |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Independently reviewed statement, including the operators, space and boundedness predicate |
| [Solution.lean](Solution.lean) | Unconditional proof of `Mazya.theorem_1` |
| [Proof blueprint](docs/proof.md) | Mathematical argument, constants, links to the Lean lemmas and differences from the paper's proof |
| [Verification record](docs/verification.md) | Checking commands, recorded output, trust assumptions and scope |
| [Statement review](reviews/statement.md) | AI comparison of the two standalone challenges with the arXiv source |
| [formalization.yaml](formalization.yaml) | Palomar metadata with the full mathematical statement |

The GitHub workflow **Lean build** starts on push and retains the build, axiom and Comparator logs. [Workflow](.github/workflows/lean.yml)

Codex AI agents implemented the Lean proofs and conducted the separately labeled AI reviews. The project uses Mathlib and adapts a covering proof from the Carleson project. [Attribution and scope](docs/verification.md)
