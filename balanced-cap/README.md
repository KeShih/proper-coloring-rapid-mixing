# BalancedCap

[BalancedCap.lean](BalancedCap.lean) accompanies the [Lean archive](../rising/) separately. It checks the path and cycle bounds for balanced edge tables with every fixed cap below two, the binary extremizer, the triangle at equality and the choice of Ising parameter. These are steps in the proof of Theorem M of the [companion paper](../paper/v4/beyond.pdf).

[verification.txt](verification.txt) records the axiom reports for the seven declarations in [Check.lean](Check.lean) and a regular module replay with Lean 4.33.1. Only `propext`, `Classical.choice` and `Quot.sound` appear.

To repeat the check, copy the archive and the two files into an empty directory. The first cache fetch may need network access.

```sh
cp -R rising /tmp/rising-balanced-cap
cp balanced-cap/BalancedCap.lean balanced-cap/Check.lean /tmp/rising-balanced-cap/
cd /tmp/rising-balanced-cap
lake exe cache get
lake env lean -j1 -o BalancedCap.olean BalancedCap.lean
lake env sh -c 'export LEAN_PATH=".:${LEAN_PATH}" && lean -j1 Check.lean && leanchecker --verbose BalancedCap'
```

Run the archive's own checks from a copy without these two files.
