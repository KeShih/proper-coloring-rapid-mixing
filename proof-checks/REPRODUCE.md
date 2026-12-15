# Reproducing the v3 checks

[Results](README.md) · [Statement correspondence](SCOPE.md) · [Lean proofs of the seven claims](Claims.lean)

Run the commands below from the root of a checkout containing this directory. Use Python 3.9 or newer, Git, Bash and Lean installed through elan. The Linux judgments use the official [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), Git, `which` and bubblewrap with usable user namespaces. Both the Mathlib cache and the export files take substantial space. Set `TMPDIR` to a volume with room for two Lean toolchains, two Mathlib builds and temporary exports. Create a new directory once and run the remaining steps in the same shell.

```sh
WORK="$(mktemp -d "${TMPDIR:-/tmp}/coloring.XXXXXXXX")"
echo "$WORK"
```

## Check the recorded files

```sh
python3 -B proof-checks/verify.py
```

This local check hashes the PDF, the 1,151 tracked files from the five audited packages and the files listed in [SHA256SUMS](SHA256SUMS). It checks the module list, names, axiom reports, exit codes and expected diagnostics. It does not launch Lean or authenticate the commit. Compare the [audited tree](https://github.com/KeShih/proper-coloring-rapid-mixing/tree/1d16bbff8e1a0b9b97e504be4b5ae4b12831b494) when reviewing a new checkout.

## Rebuild and replay the pinned packages

```sh
python3 proof-checks/stage.py 4.33.1 "$WORK/pinned"
bash proof-checks/replay.sh "$WORK/pinned"
```

[The staging program](stage.py) uses a fresh directory outside the checkout. It copies the audited files by name, excluding all local build products. [The replay driver](replay.sh) obtains Mathlib’s cache, builds the five libraries, runs the package checks and compiles the audit proofs. It writes the aggregate imports and axiom queries to `reports/AllSources.lean`. The last two commands replay the project declarations using [ReplayAll.lean](ReplayAll.lean) and check the `Announcement` and `Claims` modules using `leanchecker`. The replay procedure is adapted from the [announcement driver](../optimal-coloring/ReplayAnnouncement.lean). Its usage text retains the old filename. Use `ReplayAll.lean` as in the script.

## Run Comparator on source with Lean 4.36.0

This step uses a separate copy, with the [compatibility changes](inputs/compat.diff) applied by `git apply --unidiff-zero`. The program verifies [every changed file](inputs/changed.sha256) and checks the original hashes for the rest. The single Lake project keeps the 1,105 module names, the [same seven statements](inputs/targets.json) and the same negative control.

```sh
python3 proof-checks/stage.py 4.36.0 "$WORK/native"
(
  set -e
  cd "$WORK/native"
  lean --version
  lake exe cache get
  sha256sum --quiet -c AUDIT_SHA256SUMS
  lake comparator --config targets.json --paranoid
)
```

The command builds the question and solution in the standard Linux sandbox. The [question file](inputs/Unified.lean.in) fixes the definitions and statement types with placeholders. [Claims.lean](Claims.lean) supplies the proofs in a separate import graph. To test the negative control on source, repeat Comparator with `--config wrong.json`. Require a statement mismatch naming `PaperClaims.A`. A failure to launch the sandbox is inconclusive.

The command uses `Claims` as the solution module. `AllSources` additionally imports every library module. The negative control and the question are separate from both modules. Compare your `AUDIT_SHA256SUMS` with the [staged source inventory](logs/source.sha256). The bundled [Linux tools](logs/local-environment.log) match those used to [check the project export](logs/project-environment.log).

## Check all theorem names in the project

Use the staged 4.36.0 copy. From the repository root, run

```sh
AUDIT="$PWD/proof-checks"
(
  set -e
  cd "$WORK/native"
  lake build +AllSources
  lake env lean -j1 --run "$AUDIT/ProjectExport.lean" > project.ndjson
  lake check --paranoid --from-export project.ndjson
)
```

[ProjectExport.lean](ProjectExport.lean) selects theorem declarations owned by the 1,105 library modules and the two audit modules in this merged environment. It also includes the primitive declarations expected by the checkers. The [recorded selection](logs/project-export.log) contained 17,638 theorem names. This checks the transitive dependencies of those names. The separate 4.33.1 replay counts proof bodies module by module, including repeated names.

## Check specified exports

[The Lake manual](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) explains source builds and supplied exports. With both export flags set, the checker takes the supplied environments as input. For provenance, build the exports locally from the staged files.

For 4.36.0, the exporter ships with Lean. After staging and caching dependencies, run

```sh
bash proof-checks/export.sh "$WORK/native"
INPUT="$WORK/native/export"
```

For 4.33.1, complete the pinned replay first. Build [lean4export at 15f6055](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) with the pinned compiler. Set `EXPORTER` to the absolute path of its executable.

```sh
git clone https://github.com/leanprover/lean4export.git "$WORK/lean4export"
(
  set -e
  cd "$WORK/lean4export"
  git checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
  ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build lean4export
)
export EXPORTER="$WORK/lean4export/.lake/build/bin/lean4export"
bash proof-checks/export.sh "$WORK/pinned"
INPUT="$WORK/pinned/reports/export"
```

[The export script](export.sh) writes both questions, the seven-claim solution and an extended solution with [32 additional declarations](inputs/core.txt). Export order and metadata can vary between builds. Check new exports directly. For a cross-machine run, copy the chosen export directory with its checksums to Linux. Set `INPUT` to its absolute path.

Run the commands below with **Lean 4.36.0** on Linux. If using elan, run `export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0` for this step. Execute each command separately to retain every exit status.

```sh
(cd "$INPUT" && sha256sum --quiet -c SHA256SUMS)
lake comparator --config "$INPUT/targets.json" --paranoid \
  --challenge-from-export "$INPUT/question.ndjson" \
  --solution-from-export "$INPUT/solution.ndjson"
lake check --paranoid --from-export "$INPUT/extended.ndjson"
```

The following negative control must reject A with code 1 for the changed hypothesis. The submitted solution is unchanged.

```sh
lake comparator --config "$INPUT/targets.json" --paranoid \
  --challenge-from-export "$INPUT/negative.ndjson" \
  --solution-from-export "$INPUT/solution.ndjson"
```

### Version matching for the 4.33.1 export

The bundled 4.36.0 Lean4Lean rejects the older `Nat.mod` definition. Both stock commands above return exit code 1 on that export. For the version-matched panel, build Lean4Lean from the [Arena 4.33 source](https://github.com/digama0/lean4lean/tree/f38a4509971938efcad3474120b64c9b54dcde88) using the [build notes](../endpoint/verification/arena33/). Copy [panel.json](inputs/panel.json) and point the five external commands to their absolute Linux paths. Keep the flags intact. Set `PANEL` to that copy. The default checker is supplied by Lake.

```sh
lake comparator --config "$PANEL" \
  --challenge-from-export "$INPUT/question.ndjson" \
  --solution-from-export "$INPUT/extended.ndjson"
```

The last command compares seven statements and checks the exported dependencies of all 39 roots. It uses a custom panel. No changes to the input proof are needed.
