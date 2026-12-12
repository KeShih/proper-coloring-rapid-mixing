# Verification report

## The result

[Conclusion.lean](lean/Endpoint/Conclusion.lean) proves `Endpoint.polynomial_mixing : Endpoint.Statement` and `Endpoint.theoremA : Endpoint.TheoremA` for an arbitrary universe. Neither theorem takes a tree inequality, a routing estimate, a bound on records or any other mathematical input. The graph and palette conditions occur inside the statements. [RecordApplication.lean](lean/Endpoint/RecordApplication.lean) proves `Endpoint.record_bound` and obtains the all-times theorem a second way, through `Endpoint.endpoint_via_records`. Both derivations share the local counting results.

The formal statement and Theorem A use the same chain. Each step chooses a uniform vertex and then a uniform legal color, including the current color. Lean labels the colors from zero. The reference distribution is uniform on all proper colorings of the graph. The graph must be finite, simple and nonempty. The assumption on the palette is q ≥ Δ + 2. Intermediate list-coloring estimates serve the proof of the ordinary-coloring result.

- [Statement.lean](lean/Endpoint/Statement.lean) places the positive integer exponent before the vertex type, graph, palette, initial state and accuracy. With B = (n + 1)^C, the chain is reversible and positive semidefinite and has gap at least 1/B. Every proper start has total variation distance at most ε at each integer time t ≥ B(1 + log(1/ε)).
- [MixingTime.lean](lean/Endpoint/MixingTime.lean) maximizes the distance over proper initial states. It proves existence and minimality of the first satisfactory integer time for each 0 < ε < 1. Rounding gives the prefactor 2. Increasing C to at least 2 also gives the prefactor C in Theorem A, with gap constant 1.

## What was checked

The archive includes the complete import closure of [Endpoint.lean](lean/Endpoint.lean). See the [recorded output](output/lean-check.txt) and [rebuild instructions](README.md). The build uses Lean 4.33.1 and the [pinned dependencies](lean/lake-manifest.json). The SSD build began with no pre-existing project objects. It compiled the initial 763 modules and then the new modules for the record argument. During final packaging, the extracted sources were compared with that build and new or changed modules were compiled. Third-party packages were reused. The extracted copy passed the same audit and kernel replay.

1. [Audit.lean](lean/Audit.lean) examined **17,973 declarations across 788 project modules**, including 12,473 theorem declarations and 5,735 private declarations. It checked the imported axiom sets and independently followed the constants referenced by every declaration body, including repeated proof names. Both checks gave the same set of three standard Lean axioms, `propext`, `Classical.choice` and `Quot.sound`.
2. [Replay.lean](lean/Replay.lean) loaded an environment containing only the non-project dependencies and replayed **17,952 project declarations** using the Lean kernel. All 12,473 theorem proofs were included. It checked 217 repeated proofs under fresh names. The 21 exclusions are compiler-generated recursive runtime implementations. The script checked each one's association with a safe definition in the same module. Their dependencies were included in the axiom audit.
3. [Check.lean](lean/Check.lean) checks the final statements by assigning the proofs directly to their target types. It displays the mathematical definitions and the results of 334 individual axiom queries. Type checking prevents a result with an extra premise from passing as the stated theorem. The report covers the island and block estimates, the visit bound, the record bound and both final theorems.

The trust base includes Lean's kernel and the imported external libraries. The replay does not rebuild mathlib. Formal verification covers the stated theorem and the lemmas in the archive. The paper also discusses variants, including extensions of the tree calculation, that are unnecessary for this conclusion. The kernel does not check the English prose or the literature discussion.

## Guide to the argument

| Paper | Main Lean modules | Role |
| --- | --- | --- |
| §§1, 12 | Dobrushin, LargePalette, Close, Assembly, MixingTime | Normalize the random-site chain and combine the small, intermediate and large palette ranges. |
| §2 | PairBasis, TripleSpare, SectorSum, SpareLimit | Expand the variance inequality and isolate the three-color terms. |
| §2 | SectorInduct, TwoLeaf, Identify, DegreeStep, ForestTheorem, DoubleTransport | Treat the leaf and identification cases, allowing parallel edges in the induction. Prove the tree inequality and apply it to simple graphs. |
| §§3–5 | HistoryState, HistoryInsert, OrderApplication, HistoryCov, ErrScoreFinal, ScheduleParams, ErrScoreSchedule | Construct the erasure experiment, control the changes of order and prove the reveal estimates. |
| §§6–8 | External.Island, ForestApplications, External.Block, External.BlockScales, Geometry, PaletteFloor, RevealGeometry | Use the tree inequality on dense islands, compare both nested partitions with single-site moves and control the palette lower tail. |
| §§9–10 | SupportReleaseExact, External.JointSupportFinal, External.DiscoveryTail, SweepFinal, SweepDiscoveryBudget | Control the retained supports and bound the mass of all exceptional explorations under the squared test law. |
| §11 | TerminalActual, ActualCanonical, RouteAssembler, External.RouteVisitsNode, KeyRecovery, KeyMember, External.RouteVisitsFactor, KeySum | Construct the paths and bound the weights of records consistent with a visit, including users no longer visible at that visit. |
| §§11–12 | KeyVisits, VisitPrices, ActualComparison, RouteCriterion, LastReduction | Sum over tags, charge visits to the original energy and choose scales in an order independent of the graph and palette. |
| §12 | RecordApplication, RecordCriterion, Conclusion | Discharge the uniform record bound and conclude the two formulations of Theorem A. |

## Source review

The original archive has SHA-256 `8a83ba73ac9fd65ee57461ef3df72dcec82790fd18790a9690099ab3f55104a7`. Its main proof has SHA-256 `bf87daf3081d683aadf6dd51bd8ea974c2fc927b9c73488aea7fcac47e91e08e`. The paper integrates the proofs it uses and omits exploratory routes and the archive's anecdotal enumeration results.

1. The forest argument now compares two finite quadratic minimizations. This removes the limiting derivative along a ray. The paper retains every three-color case, including an identification that creates parallel edges.
2. The insertion lemma explicitly requires an insertable report. In a graph consisting of an edge, an empty-slot test may pass only after its other endpoint has been erased. That operation cannot in general move before the erasure.
3. The palette proof uses the bound on the expected missing-edge count under smooth weights in §7.6. The one-row tilt allowance is exp(3). Fine and coarse attachment tolerances are distinguished. A maximum over no islands is zero.
4. The broad-column transposition in §9 has a β-dependent constant. A stronger statement in the summary of the auxiliary vacancy note would be false with a cutoff of q/2 alone. For odd q ≥ 9 let the board be a clique of order q−3, and forbid a and b together on (q−1)/2 rows. Add three unrestricted dummy positions to represent injections by permutations, all with the same multiplicity. Two permitted real positions hold the ordered colors a,b with probability 4/(q²−1), greater than 4/q². This does not affect the bound used in the manuscript.
5. The route comparison explicitly records unused donor choices after selection and sums the history probabilities for each reconstructed source before summing the reverse kernels. The cost of nonliftable endpoints is separated from congestion.

The manuscript is an AI-assisted research draft. Source comparison, fresh mathematical readings, rendered-page review, LaTeX compilation and Lean kernel checking are distinct checks. They do not amount to external peer review. No author identities, publication priority or general arbitrary-list mixing theorem are asserted.
