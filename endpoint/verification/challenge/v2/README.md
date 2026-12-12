# Standalone mathematical challenge

Read [Chain.lean](Chain.lean) and [Challenge.lean](Challenge.lean) in that order. The former imports four Mathlib modules. The latter imports only the former. Neither file imports any part of the submitted project. The two occurrences of `sorry` at the end of Challenge.lean are the two questions. The solution must supply proofs for both, with `sorryAx` excluded.

## What the questions mean

- For each nonempty finite simple graph and each natural number of colors, every list is the range from zero through the number of colors minus one. The finite product is filtered by inequality across each edge. Thus the state space consists exactly of proper colorings.
- The one-site transition is nonzero when the new color avoids every neighbor and all other sites remain unchanged. Each such choice has probability one over the number of available colors. A proper start permits its current color, so a step can keep the same coloring. Averaging over all vertices implements the discrete random-site heat bath.
- Starting from a point mass, the recurrence multiplies the one-step kernel by its previous power. The distance is half the sum of absolute deviations of that row from the uniform probability on all proper states. The gap statement compares variance to the quadratic form of the identity minus this same discrete-time kernel. The chain is also required to have nonnegative entries, unit row sums, symmetry and positive semidefiniteness.
- In `Endpoint.Statement` the positive integer exponent precedes the graph and the number of colors. The condition on every degree is equivalent to at least two colors beyond maximum degree. The guarantee bounds distance for every proper initial coloring at every integer time at least the stated real threshold. The common polynomial depends only on vertex count.
- In `Endpoint.TheoremA` the same order of quantifiers uses the maximum degree directly. For each accuracy strictly between zero and one, the statement demands existence of a satisfactory time. It takes the least time by `Nat.find` and asserts minimality as well as the two upper bounds. The maximum ranges over all proper starting states.
- The auxiliary statement `ColoringFiveQuarters.Ω_nonempty` guarantees that the maximum is over a nonempty set. Its proof here starts from arbitrary list choices, inductively colors a finite set and at each insertion chooses a color outside the image of the neighbors. The image has cardinality at most the degree. The challenge proves this lemma directly.

## Provenance and scope

This specification was prepared after inspecting the release. It preserves the declaration names and mathematical definitions of `ColoringFiveQuarters/Defs.lean`, `ColoringFiveQuarters/Consequences.lean`, `Endpoint/Statement.lean`, `Endpoint/MixingTime.lean` and `Endpoint/Conclusion.lean`. The two-module split preserves Lean's per-module names for generated numeric proof terms. The namespace `ColoringFiveQuarters` is retained for exact comparison. No additional lower bound on the number of colors appears in either question.

[targets.json](targets.json) asks the solution to prove the two main results **and** the auxiliary nonemptiness theorem. Declaring this third theorem as a target lets the submission use a different proof of nonemptiness. Its statement and all mathematical definitions are still compared. No definition holes are allowed. The solution has to pass the permitted-axiom check for all three targets. The separate [negative control](Negative.lean) changes the second goal to `True` while preserving the first goal.

The challenge compiles separately with only its own directory, the standard Lean distribution and Mathlib dependencies on the module path. The original run reused the installed dependency cache. This is a review of the submitted definitions and a separate build of the question. It cannot establish that the choice of definitions is correct without human mathematical judgment. The source and the backend should be independently reviewed before relying on this challenge in an adversarial setting.

## Reproduction

Use Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and lean4export commit `15f6055e299ad5b89345e533cc2192f4cc00f659` built with that Lean version. The first argument below points to the built Mathlib and its sibling packages. The second points to the executable. Run in a fresh copy of this directory.

```sh
sh build.sh /absolute/path/to/.lake/packages /absolute/path/to/lean4export
shasum -a 256 -c SHA256SUMS
shasum -a 256 -c EXPORT_SHA256SUMS
```

The script overwrites Negative.lean from Challenge.lean. Its exports `challenge.ndjson` and `negative.ndjson` correspond to the comparator inputs `question.ndjson` and `wrong.ndjson`. The [repeat build](reproduce.log) checked both files byte for byte against those inputs. [SHA256SUMS](SHA256SUMS) covers the checkout. [EXPORT_SHA256SUMS](EXPORT_SHA256SUMS) records both generated exports.
