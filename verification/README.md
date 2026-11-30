# Interval verification of the numerical inequality at q/Δ = 2311/2000 = 1.1555

For every sufficiently large maximum degree bound Δ and every integer q ≥ (2311/2000)Δ, the
random-site heat-bath chain on proper colorings has spectral gap at least κ/n. The proof reduces
this to an inequality between explicit functions (Proposition 6.4 of the paper), for the table in
`witness.json`: 112 pressure types, 720 residual-degree slabs, and slope function
k(ξ) = (1/2)(1 − ξ) + (249/200)ξ. The programs here verify it with a strict margin greater than
0.0000002 on all 953,655,051 terminal boxes.

The witness SHA-256 is `f6a8580d71a1b85122a3915f79e786abb1614908d36b5e30fe753d2709c7ec17`.

## Reproduction

With Python 3 and a C++17 compiler with 128-bit integers, from this directory:

```sh
python3 verify.py witness.json --first 0 --end 8      # slabs 0, ..., 7
python3 reproduce.py                                  # all slabs, compared with manifest.json
```

Each call exits with a nonzero status if any box is rejected. `manifest.json` records, for every
batch of three slabs, the input digest and the number of terminal boxes. A complete run over all
720 slabs took about two hours on ten cores and agreed with the manifest on every group of twelve
slabs. The interval and height arithmetic are documented in [Interval bounds](interval_bounds.md)
and [Height bounds](height_bounds.md); `height_bounds.md` refers to a comparison script
`compare.py` that is not included.

The coefficient of x·t̄·g_j in Ξ (the variable `feedback` in `verify.py`) is ε_l/(1 − η_l) with
ε_l = (1 − (l+1)/720)ℓ_s and η_l = min{ε_l, s/b_max}; this is justified by the strengthened
pressure inequality, Lemma 6.2 of the paper. The witness fields `subset_tangencies` and
`group_tangencies` are not read by `verify.py`, which uses the fixed values 1, 1.5 and 2.2.

## Second verification in Lean

The same inequality is verified inside Lean by a separate checker.
`../lean/scripts/gen_witness_data.py` reads `witness.json` (checking the SHA-256 above) and writes
it as the Lean term `Num.paperWitness`; the checker is
`../lean/ColoringTriangleFree/NumChecker.lean`, its soundness proof is `Num.propN_of_slabOK`
(`NumSound.lean`), and the 180 runs of four slabs each are the modules `NumRun000`–`NumRun179`,
proved by `native_decide`. The resulting declarations are `propN_paperWitness` and
`theorem_A_unconditional` in `NumFinal.lean`; see `../lean/STATUS.md`.
