# Verification of the v3 announcement

**[Paper](../paper/v3.pdf)** · [What each statement means](SCOPE.md) · [Run the checks](REPRODUCE.md) · [Recorded exits](logs/exits.json)

The audited [source snapshot](https://github.com/KeShih/proper-coloring-rapid-mixing/tree/1d16bbff8e1a0b9b97e504be4b5ae4b12831b494) uses Lean 4.33.1. The proofs below import the five original packages. A [separate compatibility patch](inputs/compat.diff) lets Lean 4.36.0 check the same seven statements.

**All six programs accepted the seven Lean 4.36.0 proofs** with the official `lake comparator --paranoid` command, both from source and from exports. The original Lean 4.33.1 export passed a version-matched panel. The two environments are reported separately below.

## Theorems A-F

The seven links in the second column open [Claims.lean](Claims.lean). Each statement gives the quantifiers and the mathematical guarantee. The last column opens the library development behind it.

| Paper | Statement checked | Proof in the libraries |
| --- | --- | --- |
| A · p. 1 | [Both single-site chains, $q\ge\Delta+2$](Claims.lean#L79-L90) | [Common polynomial bound](../optimal-coloring/Announcement.lean#L107) |
| B · p. 1 | [Optimal order with fixed relative surplus](Claims.lean#L92-L103) | [Mixing time](../optimal-coloring/Optimal.lean#L65) |
| C · pp. 1, 6 | [Approximate counting at $q\ge\Delta$](Claims.lean#L394) | [Ordinary estimator](../zero-spare/NoSpare/Ordinary.lean#L305) · [Fair bits](../zero-spare/NoSpare/Tape.lean) · [Second derivation](SCOPE.md#counting-at-and-above-the-degree) |
| D · p. 3 | [Tree flips, connectivity and spectral gap](Claims.lean#L200) | [Proposal rule](../spare-one/SpareOne/KernelProposal.lean#L125) · [Gap](../spare-one/SpareOne/Mixing.lean#L89) |
| E · p. 9 | [Conditional entropy inequality](Claims.lean#L129-L139) | [Uniform tensorization](../optimal-coloring/Optimal.lean#L19) |
| F(i) · p. 10 | [List Potts counting with hard edges allowed](Claims.lean#L351-L357) | [Counting](../potts/Potts/Counting/FinalRelabel.lean#L197) |
| F(ii) · p. 10 | [Positive-temperature heat bath for fixed $q,b$](Claims.lean#L279-L289) | [Mixing](../potts/Potts/Mixing/HeatBath.lean#L89) |

**Scope.** The probability and random-bit guarantees in C and F(i) are formal. The polynomial-time implementation argument uses additional facts about graph operations and arithmetic. [Section 8](../paper/v3.pdf#page=11) and the [scope note](SCOPE.md#what-the-complexity-statements-require) explain the boundary. The comparison between the prose and the seven Lean formulas still requires human review.

## What was checked

| Scope | Recorded evidence |
| --- | --- |
| Five original libraries | [Clean build](logs/build.log) of all [1,105 modules](inputs/library.tsv), with cached third-party dependencies. The [package manifest](inputs/sources.sha256) covers 1,151 files. |
| Library statements | [420 axiom reports](logs/axioms.log) from the five package check files. [Seven audit proofs](logs/claims.log) and [39 export roots](logs/targets.log) were also checked. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| Project-wide kernel replay | [24,712 declarations](logs/replay.log), including 18,180 theorems in 1,105 library modules and two audit modules. The replay rechecked 327 repeated proofs under fresh names and excluded 31 generated runtime helpers with checked definitions. It traced 81,787 declarations including dependencies. |
| Statement comparison | Comparator checks [seven names](inputs/targets.json) against the [formal questions](inputs/Unified.lean.in). Only the questions have placeholders. In the export inventories, `unified` is `question.ndjson` and `unifiedWrong` is `negative.ndjson`. The solution imports no question file. |
| Source comparison | The Linux run built the question and solution modules and checked the seven claims with their dependencies. The [staged sources](logs/source.sha256) also include library modules outside this import graph. The project export below covers those modules. |
| Extended exports | The seven roots plus [32 library declarations](inputs/core.txt) and their transitive dependencies. Each export has its own [pinned](logs/pinned-exports.log) or [native](logs/native-exports.log) inventory. |
| All project theorems in the 4.36.0 port | [17,638 theorem names](logs/project-export.log) in the merged environment. Their dependencies give [61,335 theorem records](logs/project-inspect.log) in the [project export](logs/project.sha256). The 4.33.1 replay counts individual proof bodies, including repeated names, under a different library version. |

## Checker results

The checker programs are Lean default, Lean paranoid, Lean4Lean, nanoda, con-leche and con-ron. The first two share Lean’s C++ kernel. A six-program verdict does not mean six independent implementations. The [Linux environment record](logs/linux.log) gives the tool versions and executable hashes.

| Input | Command or configuration | Result |
| --- | --- | --- |
| Lean 4.36.0 · 7 statements | `lake comparator --paranoid` on source | [6/6 accepted](logs/source.log) |
| Lean 4.36.0 · 7 statements | `lake comparator --paranoid` on the two exports | [6/6 accepted](logs/native-comparator.log) |
| Lean 4.36.0 · 39 roots | `lake check --paranoid --from-export` | [6/6 accepted](logs/native-check.log) |
| Lean 4.36.0 · 17,638 theorem names | `lake check --paranoid --from-export` | [6/6 accepted](logs/native-project.log) |
| Lean 4.33.1 · 39 roots | Comparator with Lean4Lean Arena 4.33 | [6/6 accepted](logs/pinned-matched.log) |
| Lean 4.33.1 · 7 statements | Stock 4.36.0 Comparator on the older export | [5/6 accepted, command failed](logs/pinned-comparator.log) |
| Lean 4.33.1 · 39 roots | Stock 4.36.0 `lake check --paranoid` on the older export | [5/6 accepted, command failed](logs/pinned-check.log) |

**Why the mixed-version run failed.** The 4.36.0 Lean4Lean checker expects `Decidable.intro` when processing `Nat.mod` from the older standard library. [The small control](logs/nat-mod.log) reproduces that failure without importing this project. The [version-matched panel](inputs/panel.json) uses [Lean4Lean Arena 4.33](https://github.com/digama0/lean4lean/tree/f38a4509971938efcad3474120b64c9b54dcde88) in its place. It reads the same [extended 4.33.1 export](logs/pinned-exports.sha256) as the failed cross-version check.

**Negative control.** With the solution unchanged, lower A’s hypothesis from $q\ge\Delta+2$ to $q\ge\Delta+1$. Comparator must report a statement mismatch on `PaperClaims.A`. This happened on [source](logs/source-negative.log), the [4.36.0 export](logs/native-negative.log) and the [4.33.1 export](logs/pinned-negative.log).

<details>
<summary>Additional diagnostics and provenance</summary>

An earlier question layout placed the counting definitions in a separate file. Lean generated different names for auxiliary proofs and Comparator [rejected the definition of the bit budget](logs/split-question.log). Keeping the same formulas together in one question file resolved the discrepancy. The solution stayed fixed.

The [module check](logs/modules.log) uses `leanchecker` on `Announcement` and `Claims`. A [narrower replay](logs/announcement.log) starts at `Announcement`. The [project-wide replay](logs/replay.log) is the one whose counts are reported above. A first shell driver returned 127 after the last checker had succeeded. The [repeat run](logs/retest.log) used a fixed copy of the driver.

The recorded [4.33.1 dependencies](logs/pinned-versions.log) and [4.36.0 dependencies](logs/native-versions.log) are pinned separately. [Export hashes](logs/native-exports.sha256) identify the original machine-generated inputs. Very large exports are regenerated locally using the [reproduction instructions](REPRODUCE.md). Logs retain checker diagnostics. Machine-specific home paths and trailing whitespace have been normalized.

</details>

## Quick integrity check

From the repository root, run

```sh
python3 -B proof-checks/verify.py
```

The manifest includes two documentation updates since the audit. The [mixing README](../optimal-coloring/README.md) links to the full paper and the [counting README](../zero-spare/README.md) links to the degree-list theorem. All Lean source hashes are unchanged.

This checks the recorded files locally. [Rebuild and replay the proofs](REPRODUCE.md) to perform a fresh verification.
