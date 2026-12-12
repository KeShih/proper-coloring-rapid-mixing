# Original Lean 4.33.1 release

**Comparator accepted all three targets with a version-matched Lean4Lean. The stock Lean 4.36.0 paranoid configuration rejected the 4.33.1 export.** Both results are recorded here. All checks below used Linux aarch64, an unprivileged user and bubblewrap for the checker processes. The inputs had been exported on macOS, with the original pinned Lean toolchain.

| Run | Result | Record |
| --- | --- | --- |
| Lean 4.36.0 Comparator with five explicitly configured external checkers | All six programs accepted the solution. Exit 0 | [Log](arena33/panel.log) and [configuration](arena33/panel.json) |
| Stock 4.36.0 `lake comparator --paranoid` | Bundled Lean4Lean failed while checking `Nat.mod`. The other five accepted. Exit 1 | [Log](stock/verdict.log) |
| Stock 4.36.0 `lake check --paranoid` on the same solution export | Same version conflict. Exit 1 | [Log](stock/check.log) |
| Stock Comparator against a modified question | Rejected the change to `Endpoint.theoremA`. Exit 1 | [Log](stock/control.log) |

The [minimal control](arena33/control.log) reproduced the error using only `Nat.mod` and its dependencies from Lean's standard library. [Lean 4.35](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/) introduced the constructor `Decidable.intro`. The 4.36.0 bundle's Lean4Lean expects it. The [supplementary run](arena33/README.md) used the unmodified 4.33 Arena version of that checker. All other programs came from the 4.36.0 release. The regular and hardened C++ programs share a kernel implementation.

## What was judged

The [question](challenge/v2/Challenge.lean) and [chain definitions](challenge/v2/Chain.lean) compile separately from the proof project. They were prepared after reviewing the submitted definitions. The [target list](inputs/targets.json) compares `Endpoint.polynomial_mixing`, `Endpoint.theoremA` and the auxiliary `ColoringFiveQuarters.Ω_nonempty`. The last one is a target because the question supplies its own nonemptiness proof. Definitions have no holes. The two placeholders in the question mark the main goals. The accepted solution may use only `propext`, `Quot.sound` and `Classical.choice`.

The [challenge notes](challenge/v2/README.md) explain the quantifiers and the chain. Mathematical review of these choices remains necessary. As described in the [Lake documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/), dual-export mode judges serialized declarations directly. It skips source compilation. The recorded results therefore concern these specific exports, with source files in [the checkout](../lean/) for independent reconstruction. They do not attest a sandboxed source build or independent human review.

## Check the evidence

From `endpoint/verification` run `python3 verify.py --compact`. [SHA256SUMS](SHA256SUMS) covers the compact evidence, including the small `Nat.mod` control. [SOURCE_SHA256SUMS](SOURCE_SHA256SUMS) records all 796 files under `lean/` in the original release ZIP. In the checkout, the verifier checks those files in [../lean](../lean/) and compares the additional `comparator.json` with the recorded targets. This is an offline integrity and log check. The verifier never starts a Lean process.

To include the three exported files, use `python3 verify.py --inputs /absolute/path/to/inputs`. The directory must also contain `targets.json`. [EXPORT_SHA256SUMS](inputs/EXPORT_SHA256SUMS) lists the expected fingerprints. With no flags the verifier requires all four files under `inputs/`.

## Recreate the exports

From `endpoint/verification` in a trusted isolated build environment, with elan, Lean 4.33.1, Git, Python 3 and shasum, run

```sh
sh prepare-inputs.sh /absolute/path/to/a/new/directory
```

The helper stages only the pinned files from [../lean](../lean/), downloads dependencies, reuses the Mathlib cache, builds the solution and challenge separately and checks the exports in the new directory's `inputs/` subdirectory. If you supply `coloring-endpoint.zip` next to the script, it instead verifies the original archive SHA-256 `e91aac8404fb77cedc6cfab9e3a29db161f6f993ffd9f2f9fb92b9739bcb2536` and uses `unzip`. Both paths check the staged project against the same source manifest.

For an existing build, compile [lean4export at 15f6055](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) with `ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build lean4export`. Then run

```sh
sh export-solution.sh /absolute/path/to/release/lean /absolute/path/to/lean4export/.lake/build/bin/lean4export /absolute/path/to/complete.ndjson
```

[export-solution.sh](export-solution.sh) gives the exact declaration order. Both final theorems come first. Their dependencies include the auxiliary theorem. The remaining explicit names supply the primitives and standard axioms required by Comparator. The [question build](challenge/v2/build.sh) emits `challenge.ndjson` and `negative.ndjson`, stored as `inputs/question.ndjson` and `inputs/wrong.ndjson` in the full bundle. The negative control changes the second question to `True`. A byte mismatch on a different build calls for comparing the actual inputs and replaying them.

## Reproduce the Linux judgments

Install [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0), bubblewrap, Git and `which` inside a Linux environment with working unprivileged namespaces and an existing `/run/user` directory. Run as a non-root user from the distribution root. Use a new, writable results directory. Paths supplied to the script must be absolute.

```sh
sh stock/replay.sh /absolute/path/to/the/new/directory/inputs /absolute/path/to/new-results /absolute/path/to/lean-4.36.0/bin
```

Each command writes its own log and exit code. The script records all three results even when a check fails. To reproduce the accepting configuration, follow [the separate checker build and replay instructions](arena33/README.md). The checkout includes source files and logs. Build the checker executables separately.
