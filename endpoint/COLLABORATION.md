# Collaboration and integration

The Lean development combined work by Codex and parallel Claude Code sessions. The release includes the modules used by the checked library. The archive omits exploratory work and superseded drafts.

- The single-island argument uses the 16 `External/Island*.lean` modules. [Island.lean](lean/Endpoint/External/Island.lean) exports `Endpoint.External.island_gap`. The main library proves the required tree bound and supplies it to the dense-island comparison.
- Nine `External/Block*.lean` modules cover dense islands and leftover singletons. [BlockScales.lean](lean/Endpoint/External/BlockScales.lean) provides the coverage and move conditions for the nested partitions.
- The path construction combines opposite lifts, compression, donor tests, avoidance, meeting and reconstruction. [RouteApplication.lean](lean/Endpoint/External/RouteApplication.lean) connects the paths to the block estimate.
- [KeyData.lean](lean/Endpoint/KeyData.lean) contains the definitions used for a visit. [KeyRecovery.lean](lean/Endpoint/KeyRecovery.lean) incorporates the parallel reconstruction proof. [KeyMember.lean](lean/Endpoint/KeyMember.lean) verifies membership in the finite set of records. [RouteVisitsFactor.lean](lean/Endpoint/External/RouteVisitsFactor.lean) establishes the two weight comparisons. [KeyBridge.lean](lean/Endpoint/KeyBridge.lean) connects them to the summation and comparison modules adapted from the parallel development.

The project imports all of these through the [root module](lean/Endpoint.lean). The [verification report](VERIFICATION.md) describes the assumptions and checks. No author identities or publication priority are inferred from the division of work.
