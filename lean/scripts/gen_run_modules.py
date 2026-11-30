#!/usr/bin/env python3
"""Generate the run modules `lean/ColoringTriangleFree/NumRun00.lean`, ..., `NumRun44.lean`, and the
final module `NumFinal.lean`.

Usage (from the directory `lean/`):   python3 scripts/gen_run_modules.py [--final-only]
(`--final-only` writes only `NumFinal.lean`, leaving the run modules untouched.)

Module `NumRun<b>` contains one declaration, `slabsOK_run<b> : slabsOK (4b) (4b+4) = true`, proved by
`native_decide`: the checker of `NumChecker.lean` accepts the slabs `I_l`, `4b <= l < 4b+4`.  These
180 declarations are the only places where the proof of `PropN paperWitness` depends on the Lean
compiler and interpreter (each `native_decide` creates one auxiliary axiom, which `#print axioms`
lists).  Each module imports only the Mathlib-free checker.

Only the Python standard library is used.  The output is deterministic.
"""
import sys
from pathlib import Path

BATCH, SLABS = 4, 720


def final_module(nb):
    imports = "\n".join(f"import ColoringTriangleFree.NumRun{b:03d}" for b in range(nb))
    cases = "\n".join(
        f"  · exact slabsOK_sound {BATCH * b} {BATCH * b + BATCH} slabsOK_run{b:03d} l (by omega) (by omega)"
        for b in range(nb))
    return f"""import ColoringTriangleFree.NumSound
import ColoringTriangleFree.GeneralFinal
{imports}

/-!
# Proposition N and Theorem A, unconditionally

GENERATED FILE -- do not edit.  Produced by `lean/scripts/gen_run_modules.py`.

* `Num.slabOK_of_lt`: the checker accepts every slab `l < 720` (from the {nb} compiler-checked
  declarations `slabsOK_run000`, …, `slabsOK_run{nb - 1:03d}` of the modules `NumRun*.lean`);
* `propN_paperWitness : PropN Num.paperWitness`: Proposition N for the witness of the paper;
* `theorem_A_unconditional : TheoremAStatement`: Theorem A, with no hypothesis.

`#print axioms` of the last two lists the three standard axioms and the {nb} auxiliary axioms
created by `native_decide` in the run modules (and nothing else).
-/

namespace ColoringTriangleFree

namespace Num

/-- The checker accepts every slab `I_l`, `l < 720`. -/
theorem slabOK_of_lt (l : ℕ) (hl : l < 720) : slabOK l = true := by
  obtain ⟨b, hb⟩ : ∃ b, b = l / {BATCH} := ⟨_, rfl⟩
  have h1 : {BATCH} * b ≤ l := by omega
  have h2 : l < {BATCH} * b + {BATCH} := by omega
  have h3 : b < {nb} := by omega
  interval_cases b
{cases}

end Num

/-- **Proposition N** (numerical inequality, Proposition 6.4 of the paper) for the witness of the
paper, `Num.paperWitness`, built from `verification/witness.json`. -/
theorem propN_paperWitness : PropN Num.paperWitness :=
  Num.propN_of_slabOK Num.slabOK_of_lt

/-- **Theorem A (general graphs)**, unconditionally: `theorem_A` applied to the witness of the
paper and to `propN_paperWitness`. -/
theorem theorem_A_unconditional.{{u}} : TheoremAStatement.{{u}} :=
  theorem_A Num.paperWitness propN_paperWitness

end ColoringTriangleFree
"""


def main():
    here = Path(__file__).resolve().parent
    out_dir = here.parent / "ColoringTriangleFree"
    nb = SLABS // BATCH
    (out_dir / "NumFinal.lean").write_text(final_module(nb))
    print(f"wrote {out_dir / 'NumFinal.lean'}")
    if "--final-only" in sys.argv:
        return
    for b in range(SLABS // BATCH):
        a, e = BATCH * b, BATCH * b + BATCH
        text = f"""import ColoringTriangleFree.NumChecker

/-!
# Compiler-checked run of the checker on the slabs `{a}, …, {e - 1}`

GENERATED FILE -- do not edit.  Produced by `lean/scripts/gen_run_modules.py`.

The single declaration of this module is proved by `native_decide`, i.e. by evaluating the checker
of `NumChecker.lean` with the Lean compiler and interpreter.  It is the only place where the
slabs `{a}–{e - 1}` of Proposition N depend on that trust (its auxiliary axiom appears in
`#print axioms`).
-/

namespace ColoringTriangleFree.Num

/-- The checker accepts the slabs `I_l`, `{a} ≤ l < {e}` (all `112²` pairs of types each). -/
theorem slabsOK_run{b:03d} : slabsOK {a} {e} = true := by native_decide

end ColoringTriangleFree.Num
"""
        (out_dir / f"NumRun{b:03d}.lean").write_text(text)
    print(f"wrote {SLABS // BATCH} modules NumRun000 ... NumRun{SLABS // BATCH - 1:03d} in {out_dir}")


if __name__ == "__main__":
    main()
