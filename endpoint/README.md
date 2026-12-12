# Reproducing the graph coloring result

The two [entry points](lean/Endpoint/Conclusion.lean) prove polynomial mixing for single-site **heat-bath** Glauber dynamics on nonempty finite simple graphs with at least two more colors than the maximum degree. See the [formal statements](lean/Endpoint/MixingTime.lean), [proof map](VERIFICATION.md) and [recorded 4.33.1 build and replay](output/lean-check.txt).

## Check a fresh checkout

Run from the repository root with Python 3 and `shasum`. On Linux, `sha256sum -c` also works in place of `shasum -a 256 -c`.

```sh
python3 endpoint/verification/verify.py --compact
(cd endpoint/lean436 && shasum -a 256 -c SHA256SUMS)
```

The first command checks the 4.33.1 project against the archived source hashes, the checker configuration and recorded verdicts. It requires the small [Nat.mod control](verification/arena33/init-mod.ndjson). The second checks the 4.36.0 sources, scripts, logs and export manifest. Neither command compiles proofs or runs any kernel.

## Build and replay Lean 4.33.1

Install elan and use a fresh working copy with access to the pinned dependencies.

```sh
(cd endpoint/lean && lake exe cache get && sh verify.sh)
```

The [verification script](lean/verify.sh) builds the project, audits declarations, replays them and checks axiom reports. The [report](VERIFICATION.md) describes the replay scope.

## Generate exports and run Comparator

The six large NDJSON exports are omitted from Git. Each toolchain has a separate export manifest. A successful comparison judges the supplied exports. To check the connection to the source, rebuild in a fresh location, compare the fingerprints and run the judge on the generated files.

- [Lean 4.33.1](verification/README.md) uses the checkout or the original ZIP to reconstruct inputs. The accepting run used the [version-matched Lean4Lean](verification/arena33/README.md).
- [Lean 4.36.0](lean436/README.md) includes the solution import closure and the standalone challenge. Rebuild both in a scratch copy before running the stock Linux judge.

Review any fingerprint difference before attributing a recorded result to a new build.
