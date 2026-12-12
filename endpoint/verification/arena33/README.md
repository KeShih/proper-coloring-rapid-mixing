# Comparator with a version-matched Lean4Lean

**PASS.** All six checker processes accepted the solution in 9 minutes 20.64 seconds. Comparator returned exit code 0. See [the replay log](panel.log), [the exit record](panel.exit) and [the result check](verified.log).

This supplement tests the original Lean 4.33.1 exports. It uses the unmodified Linux aarch64 Lean 4.36.0 Comparator with five programs specified in [panel.json](panel.json) in addition to its default kernel. The explicit configuration replaces the bundled Lean4Lean executable with the upstream [4.33 Arena runner](https://github.com/digama0/lean4lean/blob/f38a4509971938efcad3474120b64c9b54dcde88/Main.lean#L103-L117) built under 4.33.1. It leaves Lean's default kernel, `leanchecker-paranoid`, `nanoda_bin`, `con-leche` and `con-ron` at their official 4.36.0 versions. No proof or kernel source was patched. The two official C++ executables share the same kernel implementation.

**Scope.** This is a custom configuration of `lake comparator`. The separate stock 4.36.0 `--paranoid` run on these 4.33.1 inputs fails in bundled Lean4Lean. This supplement does not change that verdict. The dual-export mode runs the checks with Linux bubblewrap and skips source builds. Read the [official documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) for the distinction between judging an export and establishing its source provenance.

## What caused the stock rejection

[Lean 4.35.0, change #8309](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/) changed the definition of `Decidable`. The [4.33.1 version](https://github.com/leanprover/lean4/blob/v4.33.1/src/Init/Prelude.lean#L973-L977) has two constructors. The [4.36.0 version](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L1146-L1171) has one, named `Decidable.intro`. The [bundled checker](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L1046-L1053) uses a [special check for Nat.mod](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Lean4Lean/Primitive.lean#L310-L321) that uses this [new constructor](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Lean4Lean/Primitive.lean#L30-L41).

The [control](control.log) uses only the dependency closure of `Nat.mod` in `Init` from 4.33.1. The bundled Lean4Lean rejects the 296 KiB export with the same missing constructor. The 4.36.0 C++ checker and the 4.33 Arena runner accept it. The control contains no coloring declarations. [export-mod.sh](export-mod.sh) regenerates it given the absolute path of [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) built for Lean 4.33.1.

## Scope of the target checks

[make-config.py](make-config.py) verifies the original [target configuration](targets.json), preserves its three theorem names and three permitted axioms, and supplies the explicit external checker list. The targets are `Endpoint.polynomial_mixing`, `Endpoint.theoremA` and `ColoringFiveQuarters.Ω_nonempty`. The trusted comparison therefore checks the statement of the nonemptiness lemma as an additional target while the kernels verify its proof. The Arena import mode regenerates the quotient constants through `Quot` and omits an additional consistency check on the three auxiliary quotient records. See its [source](https://github.com/digama0/lean4lean/blob/f38a4509971938efcad3474120b64c9b54dcde88/Main.lean#L111-L116). The prior independent 4.33.1 object replay performed that consistency check.

## Reproduction

Use a fresh copy of this directory at `/mnt/run/arena33` in a Linux aarch64 environment with unprivileged user namespaces, bubblewrap, `/run/user`, Git, `which`, curl, tar, zstd, Python 3 and GNU time. Run as a non-root user. Provide read-only files `/mnt/input/complete.ndjson`, `/mnt/input/question.ndjson` and `/mnt/input/targets.json` as recorded in [panel.log](panel.log). Extract [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) at `/mnt/input/lean36`. Its official linux_aarch64 tar.zst archive SHA-256 is `35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726`. Use a writable fresh directory for the following commands to preserve the original records.

```sh
set -eu
cd /mnt/run/arena33
sh toolchain.sh
sh sources.sh
sh build.sh
python3 make-config.py /mnt/input/targets.json > panel.json
sh control.sh > control.log 2>&1
echo 0 > control.exit
sh run.sh > panel.log 2>&1
echo 0 > panel.exit
python3 verify-panel.py
```

The recorded run pinned the Linux processes to CPUs 4 and 5 via `taskset` and used `LEAN_NUM_THREADS=2` for the build. Git and the 4.33.1 toolchain download were prepared on the host SSD. The build and both sets of checks ran inside Linux. Network access is needed for source and toolchain downloads. [verify-panel.py](verify-panel.py) checks the original input fingerprints as logged and looks for all six acceptance messages and a successful exit. It is a log integrity aid. Replaying the programs is what checks the proofs.
