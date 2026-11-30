/-!
# Numerical kernel for Proposition N: exact rational arithmetic with directed rounding

This module is deliberately free of Mathlib: it only contains *programs* on `Rat` (exact
rationals of Lean core).  Their soundness is proved in `NumKernelSound.lean`.

* `rdDn P q`, `rdUp P q`: `q` rounded down / up to a multiple of `2^-P`.
* `expLo`, `expHi`: lower / upper bounds for `exp x`, `x` rational (Taylor polynomial of the
  argument divided by `16`, with rounded terms and explicit remainder, then four squarings).
* `logLo`, `logHi`: bounds for `log v`; the candidate is found by an unverified series evaluation
  and *checked* with `expHi` / `expLo` (if the check fails, a trivial valid bound is returned).
* `sqrtLo`, `sqrtHi`: bounds for `√q`, checked by squaring.
* `QI`: closed intervals with rational endpoints and outward-rounded operations.
* `tab`, `scanTab`: tables of a function / of the iterates of a recursion.
-/

namespace ColoringTriangleFree.Num

/-! ### Directed rounding -/

/-- `q` rounded down to a multiple of `2^-P`. -/
def rdDn (P : Nat) (q : Rat) : Rat := mkRat (q * ((2 ^ P : Nat) : Rat)).floor (2 ^ P)

/-- `q` rounded up to a multiple of `2^-P`. -/
def rdUp (P : Nat) (q : Rat) : Rat := -rdDn P (-q)

/-- `clampQ a b q = min b (max a q)`. -/
def clampQ (a b q : Rat) : Rat := min b (max a q)

/-! ### Exponential -/

/-- Working precision (bits) of `exp`, `log`, `sqrt`. -/
def PX : Nat := 80

/-- Taylor loop: `fuel` further terms; `m` is the index of the current term, `tlo ≤ y^m/m! ≤ thi`,
`slo ≤ ∑_{i<m} y^i/i! ≤ shi`.  At the end the remainder is bounded by twice the next term. -/
def expAux (y : Rat) : Nat → Nat → Rat → Rat → Rat → Rat → Rat × Rat
  | 0, _, _, thi, slo, shi => (slo, shi + 2 * thi)
  | n + 1, m, tlo, thi, slo, shi =>
      expAux y n (m + 1) (rdDn PX (tlo * y / ((m + 1 : Nat) : Rat)))
        (rdUp PX (thi * y / ((m + 1 : Nat) : Rat))) (slo + tlo) (shi + thi)

/-- One squaring step with outward rounding. -/
def sqStep (p : Rat × Rat) : Rat × Rat := (rdDn PX (p.1 * p.1), rdUp PX (p.2 * p.2))

/-- Enclosure of `exp x` for `0 ≤ x ≤ 16`. -/
def expNonneg (x : Rat) : Rat × Rat :=
  let r0 := expAux (x / 16) 22 0 1 1 0 0
  let r := sqStep (sqStep (sqStep (sqStep (max r0.1 1, r0.2))))
  (max r.1 1, r.2)

/-- Enclosure of `exp x` for `-16 ≤ x ≤ 16`. -/
def expCore (x : Rat) : Rat × Rat :=
  if 0 ≤ x then expNonneg x
  else
    let r := expNonneg (-x)
    (rdDn PX (1 / r.2), rdUp PX (1 / r.1))

/-- Lower bound for `exp x` (valid for every rational `x`). -/
def expLo (x : Rat) : Rat :=
  if x < -16 then 0 else if 16 < x then (expCore 16).1 else (expCore x).1

/-- Upper bound for `exp x` (valid for `x ≤ 16`). -/
def expHi (x : Rat) : Rat :=
  if x < -16 then (expCore (-16)).2 else (expCore x).2

/-! ### Logarithm (certified through `exp`) -/

/-- A rational approximation of `log 2` (used only to find candidates). -/
def ln2Q : Rat := 6931471805599453094172321 / 10000000000000000000000000

/-- Partial sum of `∑ z^(2i+1)/(2i+1)` with rounded terms (used only to find candidates). -/
def atanhAux (z2 : Rat) : Nat → Nat → Rat → Rat → Rat
  | 0, _, _, acc => acc
  | n + 1, i, p, acc =>
      atanhAux z2 n (i + 1) (rdDn PX (p * z2)) (acc + rdDn PX (p / ((2 * i + 1 : Nat) : Rat)))

/-- Unverified approximation of `log v` for `v ≥ 1`:
`log v = b log 2 + 2 artanh((m-1)/(m+1))` with `v = 2^b m`, `1 ≤ m < 2`. -/
def logApprox (v : Rat) : Rat :=
  let b := v.floor.toNat.log2
  let m := v / ((2 ^ b : Nat) : Rat)
  let z := rdDn PX ((m - 1) / (m + 1))
  rdDn PX ((b : Rat) * ln2Q + 2 * atanhAux (rdDn PX (z * z)) 24 0 z 0)

/-- Slack added to the candidate before certification. -/
def logEps : Rat := mkRat 1 (2 ^ 66)

/-- Lower bound for `log v`, valid for `v ≥ 1`. -/
def logLo (v : Rat) : Rat :=
  let c := logApprox v - logEps
  if 0 ≤ c ∧ c ≤ 16 ∧ expHi c ≤ v then c else 0

/-- Upper bound for `log v`, valid for `v > 0`. -/
def logHi (v : Rat) : Rat :=
  let c := logApprox v + logEps
  if c ≤ 16 ∧ v ≤ expLo c then c else v - 1

/-! ### Square root (certified by squaring) -/

/-- Precision (bits) of the square roots. -/
def PS : Nat := 48

/-- Lower bound for `√q`, valid for `q ≥ 0`. -/
def sqrtLo (q : Rat) : Rat :=
  let c := mkRat (Nat.sqrt (q * ((4 ^ PS : Nat) : Rat)).floor.toNat) (2 ^ PS)
  if 0 ≤ c ∧ c * c ≤ q then c else 0

/-- Upper bound for `√q`, valid for `q ≥ 0`. -/
def sqrtHi (q : Rat) : Rat :=
  let c := mkRat (Nat.sqrt (q * ((4 ^ PS : Nat) : Rat)).floor.toNat + 1) (2 ^ PS)
  if 0 ≤ c ∧ q ≤ c * c then c else max q 1

/-! ### Intervals -/

/-- A closed interval with rational endpoints. -/
structure QI where
  lo : Rat
  hi : Rat
  deriving Inhabited, Repr

namespace QI

/-- Rounding precision (bits) of interval operations. -/
def P : Nat := 72

def ofRat (q : Rat) : QI := ⟨q, q⟩

def add (a b : QI) : QI := ⟨rdDn P (a.lo + b.lo), rdUp P (a.hi + b.hi)⟩

def neg (a : QI) : QI := ⟨-a.hi, -a.lo⟩

def sub (a b : QI) : QI := ⟨rdDn P (a.lo - b.hi), rdUp P (a.hi - b.lo)⟩

/-- General product (minimum / maximum of the four endpoint products). -/
def mul (a b : QI) : QI :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨rdDn P (min (min p1 p2) (min p3 p4)), rdUp P (max (max p1 p2) (max p3 p4))⟩

/-- Product with an exact rational. -/
def smul (q : Rat) (a : QI) : QI :=
  if 0 ≤ q then ⟨rdDn P (q * a.lo), rdUp P (q * a.hi)⟩ else ⟨rdDn P (q * a.hi), rdUp P (q * a.lo)⟩

/-- Sum with an exact rational. -/
def addQ (q : Rat) (a : QI) : QI := ⟨q + a.lo, q + a.hi⟩

end QI

/-! ### Tables -/

/-- The table `#[f 0, …, f (n-1)]`. -/
def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := Array.ofFn (n := n) (fun i => f i.val)

/-- The iterates `iter g a 0 = a`, `iter g a (k+1) = g (iter g a k) k`. -/
def iter {α : Type} (g : α → Nat → α) (a : α) : Nat → α
  | 0 => a
  | k + 1 => g (iter g a k) k

/-- Auxiliary loop for `scanTab`. -/
def scanAux {α : Type} (g : α → Nat → α) : Nat → Nat → α → Array α → Array α
  | 0, _, _, acc => acc
  | n + 1, i, cur, acc => let v := g cur i; scanAux g n (i + 1) v (acc.push v)

/-- The table `#[iter g a 0, …, iter g a n]`. -/
def scanTab {α : Type} (g : α → Nat → α) (a : α) (n : Nat) : Array α := scanAux g n 0 a #[a]

end ColoringTriangleFree.Num
