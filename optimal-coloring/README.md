# Mixing bounds for the two single-site chains

This package proves Theorems A, B and E of the [v3 announcement](../paper/v3.pdf). It imports [Potts](../potts/) and the earlier coloring proofs through local Lake dependencies. Run the commands below from a checkout of the whole repository.

For a finite simple graph on $n\ge 1$ vertices, let $\Delta$ be its maximum degree and $q\ge\Delta+2$ the number of colors. A step chooses one vertex uniformly. Heat bath $P$ samples uniformly from the available colors, including the current color. Jerrum's chain $M$ samples from the whole palette and rejects an illegal proposal. Both mixing times use the worst proper start and total variation error $0<\delta\le 1/2$.

## Theorems

**A.** [`Optimal.polynomial_mixing_time`](Announcement.lean) gives absolute constants $A,C>0$ for which

$$
t_{\rm mix}(P,\delta)\le A n^C\log(1/\delta),\qquad
t_{\rm mix}(M,\delta)\le A n^C\log(1/\delta).
$$

**B.** [`Optimal.optimal_mixing_time`](Optimal.lean) assumes in addition that $q\ge(1+\varepsilon)\Delta$. For every fixed $\varepsilon>0$ there is a constant $C_\varepsilon>0$ such that

$$
t_{\rm mix}(P,\delta)\le C_\varepsilon n\log(n/\delta),\qquad
t_{\rm mix}(M,\delta)\le C_\varepsilon n\log(n/\delta).
$$

Both theorems supply the witnesses needed to define the least integer mixing times. For B, the proof uses $n\log(n/\delta)\ge 1/2$ to absorb one discrete step by increasing the constant by two. The constant is independent of $n$, $\Delta$, $q$ and $\delta$.

**E.** Under the hypotheses of B, [`Optimal.uniform_tensorization`](Optimal.lean) bounds entropy by a constant depending only on $\varepsilon$ times the sum of the expected conditional single-site entropies. The definition is [`Optimal.AT`](Optimal/Base.lean).

[`Optimal.polynomial_mixing`](Announcement.lean) and [`Optimal.optimal_mixing`](Optimal.lean) give the corresponding total variation bounds at every integer time past the threshold. [`Plain.pointwise`](Plain.lean) spells out the two transition rules, their powers and total variation for every proper start in Theorem B.

## Verification

With Elan installed, run these commands from the repository root.

```sh
cd optimal-coloring
lake exe cache get
sh verify.sh
```

[`verify.sh`](verify.sh) builds `Announcement`, checks the theorem statements and axiom dependencies, verifies the explicit transition formulas, and runs [kernel replay](ReplayAnnouncement.lean). The replay checks the transitive project declarations with the Lean 4.33.1 kernel. It trusts the imported Lean and Mathlib environment. The accepted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The recorded checks cover [Theorem A](verification/announcement.txt), [Theorems B and E](verification/axioms.txt), [the explicit transition rules](verification/plain.txt) and [the combined replay](verification/announcement-replay.txt).
