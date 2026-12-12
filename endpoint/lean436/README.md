# Endpoint verification with Lean 4.36.0

**PASS**. The stock Linux release of Lake 4.36.0 accepted the exported solution under `lake comparator --paranoid` in 4 min 49.31 s. The process exited with code 0. See the [unfiltered report](logs/verdict36.log), [checker environment](logs/prep36.log) and [configuration](comparator.json).

## What was checked

The [challenge](challenge/Challenge.lean) fixes two theorems for the random-site heat bath on nonempty finite simple graphs with at least two more colors than the maximum degree. One exponent works uniformly over graphs, palettes and accuracies within each universe.

- `Endpoint.polynomial_mixing` gives an all-times TV bound and a polynomial lower bound on the spectral gap.
- `Endpoint.theoremA` bounds the least worst-start mixing time.
- `ColoringFiveQuarters.Ω_nonempty` supplies existence of a proper coloring. The challenge and solution use different proofs of this auxiliary fact. Naming it as a third target requires the solution to prove it at the same type.

The [chain definitions](challenge/Chain.lean) import four Mathlib modules. The challenge imports no project files. It was prepared after inspecting the original release. It uses two question placeholders where the solution must provide proofs. An initial single-file attempt on 4.33.1 exposed a difference in the name of a generated auxiliary declaration. Splitting the specification into two modules restored matching names. The resulting challenge sources are identical for the 4.33.1 and 4.36.0 runs.

The recorded `solution.ndjson` export contains 45,837 theorem records. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [export scan](logs/scan.log). Comparator accepted the statements, relevant definitions, axiom policy and replay by all six bundled checker programs. These include the default and hardened Lean checkers, Lean4Lean, Nanoda, Con-Leche and Con-Ron. Their implementations and design assumptions overlap.

For a negative control, [Negative.lean](challenge/Negative.lean) changes only the type of `Endpoint.theoremA` to `True`. Comparator rejected it with status 1 and [named the expected theorem](logs/negative36.log).

## Scope and provenance

The original source zip has SHA-256 `e91aac8404fb77cedc6cfab9e3a29db161f6f993ffd9f2f9fb92b9739bcb2536`. This port uses Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 4.33.1 release is unchanged. Its separate evidence package documents a standard-library compatibility issue and a successful run with a version-matched checker.

This bundle contains the [722 project modules](modules.txt) built for [Endpoint.Conclusion](solution/Endpoint/Conclusion.lean), with a [patch](port.diff) against their released sources and settings. The port adjusted proofs, notation, elaboration limits and dependency pins. The three files Conclusion.lean, Statement.lean and MixingTime.lean are byte-identical to the originals. The [successful final build](logs/b9.log) used incremental compilation and issued warnings, including deprecations and linter suggestions. Project files outside the conclusion module's import closure were outside this verification.

The solution and challenge were compiled and exported separately on macOS arm64 with a Mathlib cache. The judge ran as an unprivileged account in a Linux arm64 VM, with the standard Bubblewrap sandbox enabled. Both inputs used the [official pre-exported mode](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/). The judgment applies to the supplied exports. It does not certify how the source files produced them. The challenge is available for independent review of the mathematical interpretation. No external peer review is implied.

## Check the checkout

From `endpoint/lean436`, run the following offline check. [SHA256SUMS](SHA256SUMS) covers the files distributed through Git, including [EXPORT_SHA256SUMS](EXPORT_SHA256SUMS). That second manifest preserves the original hashes of the three large exports omitted from the checkout.

```sh
shasum -a 256 -c SHA256SUMS
```

## Rebuild and judge

Use a fresh scratch copy of this directory. Inspect the code and build in an isolated environment with elan, Git, Python 3, shasum and access to the pinned dependencies. [rebuild.sh](rebuild.sh) targets `Endpoint.Conclusion`, compiles the challenge separately and audits the generated exports. The project-wide root is outside this bundle.

```sh
sh rebuild.sh
shasum -a 256 -c EXPORT_SHA256SUMS
```

If you already have the exports, place them at `solution.ndjson`, `challenge/challenge.ndjson` and `challenge/negative.ndjson`. Check the export manifest instead of rebuilding. New exports can differ in byte order or proof representation. Investigate mismatches and judge any new exports separately before making a claim about them.

For the live check, use an unprivileged Linux account with the official 4.36.0 release, Git, `which` and working Bubblewrap user namespaces. Keep the copy outside directories hidden by the sandbox. From the directory containing the checked exports, run

```sh
python3 audit-solution.py solution.ndjson
(cd challenge && python3 audit.py challenge.ndjson negative.ndjson)
sh judge.sh
```

The judge must accept the intended statements and reject the modified statement. Only the judge step runs Comparator.
