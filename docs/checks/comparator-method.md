# Reproducing the Comparator checks

Run these commands from the project root on Linux with `bubblewrap`, Python 3 and the pinned Lean toolchain on PATH.

```sh
lake exe cache get
lake build Mazya Challenge Solution ComponentChallenge ComponentSolution
lake env lean Axioms.lean
lake env lean ComponentAxioms.lean
bash scripts/verify-comparator.sh comparator.components.json
bash scripts/verify-comparator.sh comparator.json
```

The primary configuration targets `Mazya.theorem_1`. The separate component comparison targets the finite-sum oscillation estimate on unit intervals and the uniform summation of the dyadic radius weights. Each challenge imports mathlib and declares its own goals. Each solution builds in a separate Lean environment. Compiler warnings about the deliberate proof holes in the challenge files are expected when generating the specifications.

The verification script writes a temporary configuration registering the two independent kernel binaries from the Lean installation. Lake exports the named declarations and their dependencies, compares the exports, checks the solution's axiom dependencies against the three names in the configuration, and submits the proof to con-ron, NanoDa and Lean. An unsuccessful kernel replay fails the command.

On the build host that generated the archived logs, the outer sandbox lacks a writable root and prevents nested loopback setup. For these local runs, prefix the final two commands with `bash scripts/offline/with-offline-namespace.sh`. This launcher creates an isolated network namespace, confirms that only the loopback device exists and that there are no routes, and runs Comparator's bubblewrap sandbox in that namespace. GitHub Actions runs the commands directly. A Palomar registration performs a separate hosted verification of the submitted snapshot.

## Metadata and source validation

The metadata checks used the v0.4 schema distributed by `mathlib-initiative/formalization.yaml` (SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`) and the Python checks in `PalomarRegistry/PalomarSubmission` at commit `046554302064b2c83c2b924bea6db87fc5900c68`. Given a checkout of that validator and the schema file, the command below reproduces the metadata, source-header and Comparator-configuration checks. The file `palomar-inputs.txt` records the input digest and observed output.

```sh
PYTHONPATH=/path/to/PalomarSubmission python3 scripts/check-palomar-inputs.py /path/to/v0.4.schema.json
```
