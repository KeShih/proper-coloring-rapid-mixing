import ColoringTriangleFree.NumData
import ColoringTriangleFree.NumKernel

/-!
# The checker for Proposition N (programs only; Mathlib-free)

All computations are in exact rational arithmetic (`Rat`), with explicit directed rounding where
noted.  Soundness (`slabOK l = true → PropN paperWitness` restricted to the slab `l`) is proved in
`NumSound.lean`; the Boolean facts `slabOK l = true` are established by `native_decide` in the
modules `NumRun*.lean`.

Overview (notation of Sections 6 and 7 of the paper; `c = t̄`, `t = τ x`, `d = t + c`):

* constants: enclosures of `p_z`, `B_z`, `ℓ_s`, `g_j`, `√g_j`, `ψ(1/b_max) - 1`, the tangent data
  of `ψ` at the points of `𝒴`, `ε_l`, `η_l = min{ε_l, s/b_max}`, `ε_l/(1-η_l)`, `ρ² = e₀/e`;
* `rowC`: lower bounds of the coefficients of a row `ℒ^{x₀}_{l,z,j}`, written as
  `a0 + a1 (1-x) + a2 (1-x)² + x (a3 c + a4 + a5 ψ(d/B_{j+1})) + ∑ min{C, n + x (b - e ψ(t/B_{j+1}))}`;
* `psiTab`: for every `B_{j}` and every `u* = i/NBINS` an upper bound of `ψ(u*/B_j)` and an
  enclosure of the slope of `u ↦ ψ(u/B_j)` at `u*` (tangents of the concave function `ψ`);
* `envCert`, `eKnot`, `JArr`: upper bounds of the envelope `E` near the knots, and the knot values
  of `Ĵ_{l,z,j}` (running maxima);
* `boxOK`: a lower bound of the difference of the two sides of the inequality on a box in the
  variables `(x, τ, c)`, by concavity in each variable separately (four corners in `(τ, c)`, three
  Bernstein coefficients in `x`); the mean of `Ĵ` is bounded either by `Ĵ(1 - c0)` or by
  `Ĵ(y_m) + K(c)/t`;
* `cover`: adaptive subdivision; `cellOK`, `slabOK`, `slabsOK`.
-/

namespace ColoringTriangleFree.Num

/-! ### The witness data -/

/-- `W[k][z][a]` (scale `10^8`), decoded from the packed literal. -/
def wNat (k z a : Nat) : Nat := (wPackList.getD k 0 >>> (32 * (17 * z + a))) % 4294967296

/-- `h[z][k]` (scale `10^8`) as the sum of the first ten multipliers. -/
def hNat (z k : Nat) : Nat :=
  wNat k z 0 + wNat k z 1 + wNat k z 2 + wNat k z 3 + wNat k z 4 + wNat k z 5 + wNat k z 6 +
    wNat k z 7 + wNat k z 8 + wNat k z 9

/-- `band_numerators[z]`. -/
def bandNat (z : Nat) : Nat := bandList.getD z 0

def wTab : Array Nat := tab (721 * 112 * 17) fun i => wNat (i / 1904) (i % 1904 / 17) (i % 17)
def hTab : Array Nat := tab (112 * 721) fun i => hNat (i / 721) (i % 721)

/-- `w_z(k/720)_a` for `a < 10` and `m_z(k/720)_{a-10}` for `10 ≤ a < 17`, as rationals. -/
def wQ (k z a : Nat) : Rat := mkRat (wTab.getD ((k * 112 + z) * 17 + a) 0) 100000000

/-- `h_z(k/720)` as a rational. -/
def hQ (z k : Nat) : Rat := mkRat (hTab.getD (z * 721 + k) 0) 100000000

/-! ### Constants -/

def sQ : Rat := 311 / 2000
def QQ : Rat := 2311 / 2000
def deltaQ : Rat := 1 / 100000000
def e0Q : Rat := 271828 / 100000
def marginQ : Rat := 2 / 10000000

/-- Enclosure of `ψ(u)` for rational `u ≥ 0`. -/
def psiI (u : Rat) : QI :=
  if u ≤ 0 then ⟨1, 1⟩
  else ⟨max 1 (rdDn QI.P ((1 + u) / u * logLo (1 + u))), rdUp QI.P ((1 + u) / u * logHi (1 + u))⟩

/-- Enclosure of `ψ'(u)` for rational `u ≥ 0`. -/
def psiDerivI (u : Rat) : QI :=
  if u ≤ 0 then ⟨1 / 2, 1 / 2⟩
  else ⟨max 0 (rdDn QI.P ((u - logHi (1 + u)) / (u * u))), rdUp QI.P ((u - logLo (1 + u)) / (u * u))⟩

/-- `ς_z / s`. -/
def uQ (z : Nat) : Rat := mkRat (bandNat z) 3110

def pTab : Array QI := tab 113 fun z => psiI (uQ z)
/-- Enclosure of `p_z`. -/
def pT (z : Nat) : QI := pTab.getD z ⟨1, 1⟩

/-- Enclosure of `B_z = Q exp(-p_z/Q)`, with lower end at least `s`. -/
def BI (z : Nat) : QI :=
  let p := pT z
  ⟨max sQ (rdDn QI.P (QQ * expLo (-p.hi / QQ))), rdUp QI.P (QQ * expHi (-p.lo / QQ))⟩

def BTab : Array QI := tab 113 BI
def BT (z : Nat) : QI := BTab.getD z ⟨sQ, 1⟩

/-- Enclosure of `ℓ_s = ψ'(1/s)/(sQ)`. -/
def ellI : QI :=
  let d := psiDerivI (2000 / 311)
  ⟨rdDn QI.P (d.lo / (sQ * QQ)), rdUp QI.P (d.hi / (sQ * QQ))⟩

/-- Enclosure of `g_j = 1/s - 1/B_{j+1}`, with lower end at least `0`. -/
def gapI (j : Nat) : QI :=
  let B := BT (j + 1)
  ⟨max 0 (rdDn QI.P (1 / sQ - 1 / B.lo)), rdUp QI.P (1 / sQ - 1 / B.hi)⟩

/-- Enclosure of `√g_j`. -/
def sgapI (j : Nat) : QI := let g := gapI j; ⟨sqrtLo g.lo, sqrtHi g.hi⟩

/-- Enclosure of `ψ(1/b_max) - 1` (`b_max = B_0`). -/
def lowcrossI : QI :=
  let B := BT 0
  ⟨(psiI (1 / B.hi)).lo - 1, (psiI (1 / B.lo)).hi - 1⟩

/-- The tangent points `𝒴`. -/
def tangYQ : Nat → Rat
  | 0 => 5 / 100
  | 1 => 85 / 100
  | 2 => 2
  | 3 => 34 / 10
  | 4 => 48 / 10
  | _ => 62 / 10

/-- The tangent points `Υ`. -/
def tangUQ : Nat → Rat
  | 0 => 1
  | 1 => 15 / 10
  | _ => 22 / 10

/-- Enclosure of `ψ'(y)`, `y ∈ 𝒴`. -/
def dyI (a : Nat) : QI := psiDerivI (tangYQ a)

/-- Enclosure of `ψ(y) - y ψ'(y)`, `y ∈ 𝒴`. -/
def icptI (a : Nat) : QI :=
  let y := tangYQ a
  let p := psiI y
  let d := psiDerivI y
  ⟨rdDn QI.P (p.lo - y * d.hi), rdUp QI.P (p.hi - y * d.lo)⟩

/-- Small constants gathered in one record (computed once). -/
structure Small where
  ell : QI
  lowcross : QI
  rho2 : QI
  dy : Array QI
  icpt : Array QI
  gap : Array QI
  sgap : Array QI

def small : Small where
  ell := ellI
  lowcross := lowcrossI
  rho2 := ⟨rdDn QI.P (e0Q / expHi 1), rdUp QI.P (e0Q / expLo 1)⟩
  dy := tab 6 dyI
  icpt := tab 6 icptI
  gap := tab 112 gapI
  sgap := tab 112 sgapI

def dyT (a : Nat) : QI := small.dy.getD a ⟨0, 1⟩
def icptT (a : Nat) : QI := small.icpt.getD a ⟨0, 1⟩
def gapT (j : Nat) : QI := small.gap.getD j ⟨0, 1⟩
def sgapT (j : Nat) : QI := small.sgap.getD j ⟨0, 1⟩

/-- Enclosure of `ε_l = (1 - (l+1)/720) ℓ_s`. -/
def epsI (l : Nat) : QI :=
  let c : Rat := 1 - ((l : Rat) + 1) / 720
  ⟨c * small.ell.lo, c * small.ell.hi⟩

/-- Enclosure of `η_l = min{ε_l, s/b_max}`. -/
def etaI (l : Nat) : QI :=
  let e := epsI l
  let B := BT 0
  ⟨min e.lo (sQ / B.hi), min e.hi (sQ / B.lo)⟩

/-- Enclosure of `ε_l/(1 - η_l)` (valid if the upper end of `etaI l` is below `1`). -/
def fbI (l : Nat) : QI :=
  let e := epsI l
  let h := etaI l
  ⟨rdDn QI.P (e.lo / (1 - h.lo)), rdUp QI.P (e.hi / (1 - h.hi))⟩

/-- Lower bound of `ρ² (B_{z+1} - δ)/(B_j - δ)`. -/
def ratioLo (z j : Nat) : Rat :=
  rdDn QI.P (small.rho2.lo * ((BT (z + 1)).lo - deltaQ) / ((BT j).hi - deltaQ))

/-- Upper bound of `ρ² (B_z - δ)/(B_{j+1} - δ)`. -/
def ratioHi (z j : Nat) : Rat :=
  rdUp QI.P (small.rho2.hi * ((BT z).hi - deltaQ) / ((BT (j + 1)).lo - deltaQ))

/-! ### Rows -/

/-- Rounding precision (bits) of the quantities used on boxes. -/
def PL : Nat := 44

/-- Lower bounds of the data of one clipped term `min{C, n + x (b - e ψ(t/B_{j+1}))}`
(`e` is an upper bound). -/
structure Plane where
  C : Rat
  n : Rat
  b : Rat
  e : Rat

/-- Relaxed coefficients of one row:
`a0 + a1 (1-x) + a2 (1-x)² + x (a3 c + a4 + a5 ψ̂) + ∑ planes`, with `a2 ≤ 0`, `a5 ≤ 0`. -/
structure RowC where
  a0 : Rat
  a1 : Rat
  a2 : Rat
  a3 : Rat
  a4 : Rat
  a5 : Rat
  p1 : Plane
  p2 : Plane
  p3 : Plane

def elamTab : Array (Rat × Rat) := tab (721 * 3) fun i =>
  let x0 : Rat := mkRat (i / 3) 720
  let lam := x0 * tangUQ (i % 3) / (sQ + x0)
  (expLo (-lam), expHi (-lam))

/-- The clipped term number `a` (`a < 3`) of the row at the knot `k`, parent type `z`. -/
def planeC (k z a : Nat) : Plane :=
  let x0 : Rat := mkRat k 720
  let lam := x0 * tangUQ a / (sQ + x0)
  let el := elamTab.getD (k * 3 + a) (0, 1)
  let wp := e0Q * wQ k z (7 + a)
  { C := rdDn PL (wp * (BT z).lo)
    n := rdDn PL (wp * el.1 * (1 + lam) * sQ)
    b := rdDn PL (wp * el.1 * (1 + lam))
    e := max 0 (rdUp PL (wp * el.2)) }

/-- `f_a = e₀ w_{1+a} B_z/Q + m_{1+a}` (`a < 6`). -/
def fI (k z a : Nat) : QI :=
  let c := e0Q * wQ k z (1 + a) / QQ
  let m := wQ k z (11 + a)
  ⟨c * (BT z).lo + m, c * (BT z).hi + m⟩

/-- Relaxed coefficients of the row `ℒ^{k/720}_{l,z,j}`. -/
def rowC (l k z j : Nat) : RowC :=
  let f := fun a => fI k z a
  let fsum := QI.add (QI.add (QI.add (f 0) (f 1)) (QI.add (f 2) (f 3))) (QI.add (f 4) (f 5))
  let fd := fun a => QI.mul (f a) (dyT a)
  let ws := QI.add (QI.add (QI.add (fd 0) (fd 1)) (QI.add (fd 2) (fd 3))) (QI.add (fd 4) (fd 5))
  let fi := fun a => QI.mul (f a) (icptT a)
  let fint := QI.add (QI.add (QI.add (fi 0) (fi 1)) (QI.add (fi 2) (fi 3))) (QI.add (fi 4) (fi 5))
  let m0 := wQ k z 10
  let w0 := e0Q * wQ k z 0
  let wsum := e0Q * (wQ k z 1 + wQ k z 2 + wQ k z 3 + wQ k z 4 + wQ k z 5 + wQ k z 6)
  let c0 := QI.add (QI.add (QI.smul w0 (BT (z + 1))) (QI.smul (-m0) (pT (z + 1))))
    (QI.add (QI.smul wsum (BT z)) (QI.mul (pT z) fsum))
  let cr := QI.addQ m0 (QI.sub (QI.neg fint) (QI.smul (4 / 25) (QI.mul ws small.ell)))
  let crr := QI.smul (-(1 / sQ)) ws
  let inner := QI.addQ (-(1 / sQ))
    (QI.add (QI.mul (fbI l) (gapT j)) (QI.smul (4 / 5) (QI.mul small.ell (sgapT j))))
  let cxc := QI.add (QI.smul m0 small.lowcross) (QI.mul ws inner)
  { a0 := rdDn PL c0.lo
    a1 := rdDn PL cr.lo
    a2 := min 0 (rdDn PL crr.lo)
    a3 := rdDn PL cxc.lo
    a4 := m0
    a5 := min 0 (-(rdUp PL fsum.hi))
    p1 := planeC k z 0
    p2 := planeC k z 1
    p3 := planeC k z 2 }

/-! ### Tangents of `ψ` -/

/-- Number of bins of the tangent table. -/
def NBINS : Nat := 1024

/-- For `B = B_{jj}` and `u* = i/NBINS`: an upper bound `v` of `ψ(u*/B)` and bounds
`0 ≤ gl ≤ ψ'(u*/B)/B ≤ gh`. -/
def psiEntry (jj i : Nat) : Rat × Rat × Rat :=
  if i = 0 then (1, 0, rdUp PL (1 / (2 * (BT jj).lo)))
  else
    let B := BT jj
    let us : Rat := mkRat i NBINS
    let ylo := us / B.hi
    let yhi := us / B.lo
    let Lh := logHi (1 + yhi)
    let Ll := logLo (1 + ylo)
    (rdUp PL ((1 + yhi) / yhi * Lh),
     max 0 (rdDn PL ((yhi - Lh) / (yhi * yhi) / B.hi)),
     rdUp PL ((ylo - Ll) / (ylo * ylo) / B.lo))

def psiTab : Array (Rat × Rat × Rat) :=
  tab (113 * (NBINS + 1)) fun n => psiEntry (n / (NBINS + 1)) (n % (NBINS + 1))

def psiT (jj i : Nat) : Rat × Rat × Rat := psiTab.getD (jj * (NBINS + 1) + i) (0, 0, 0)

/-- The convex upper bound `v + max{gh (u - u*), gl (u - u*)}` of `u ↦ ψ(u/B)`. -/
def psiHat (e : Rat × Rat × Rat) (us u : Rat) : Rat :=
  e.1 + max (e.2.2 * (u - us)) (e.2.1 * (u - us))

/-- Index of the table point nearest to `u` (clamped to `[0, NBINS]`). -/
def binIdx (u : Rat) : Nat := min NBINS (u * (NBINS : Rat) + 1 / 2).floor.toNat

/-! ### The envelope at the knots -/

def sHLoTab : Array Rat := tab (112 * 721) fun i => sqrtLo (hQ (i / 721) (i % 721))
def sHHiTab : Array Rat := tab (112 * 721) fun i => sqrtHi (hQ (i / 721) (i % 721))
def sHLo (j k : Nat) : Rat := sHLoTab.getD (j * 721 + k) 0
def sHHi (j k : Nat) : Rat := sHHiTab.getD (j * 721 + k) 1

/-- Upper bounds of `e^{1 - i/1024}`. -/
def expTab : Array Rat := tab (7 * 1024 + 2) fun i => rdUp 50 (expHi (1 - mkRat i 1024))

/-- Upper bound of `e^{1-t}` for `0 ≤ t ≤ 7`. -/
def expUp (t : Rat) : Rat :=
  let i := (t * 1024).floor.toNat
  let r := t - mkRat i 1024
  rdUp PL (expTab.getD i 3 * (1 - r + r * r / 2))

/-- Upper bound of `kp/(720 (s - δ))`. -/
def TkTab : Array Rat := tab 721 fun kp => rdUp PL (mkRat (kp * 100000000) (720 * 15549999))

/-- Precision (bits) of the certificate point of `envCert`. -/
def PC : Nat := 36

/-- Upper bound of `sup { w e^{1-t} (1 + K t - A w)₊ : wlo ≤ w ≤ whi, 0 ≤ t ≤ T }`
(for `1/2 ≤ A`, `0 ≤ K ≤ 2`, `0 ≤ T`), by a certificate: a point `(w0, t0)` and the tangent
plane of the logarithm of the concave function `log w + 1 - t + log(1 + K t - A w)` there. -/
def envCert (A K T wlo whi : Rat) : Rat :=
  if 1 + K * T - A * wlo ≤ 0 then 0
  else
    let t0c := clampQ 0 T (2 - 1 / K)
    let w0 := rdDn PC (clampQ wlo whi ((1 + K * t0c) / (2 * A)))
    let t0 := rdDn PC (clampQ 0 T (1 + (A * w0 - 1) / K))
    let D0 := 1 + K * t0 - A * w0
    if w0 ≤ 0 ∨ D0 ≤ 0 ∨ t0 < 0 ∨ 7 < t0 then 5
    else
      let gw := 1 / w0 - A / D0
      let gt := K / D0 - 1
      let sl := rdUp 30 (max (gw * (whi - w0)) (gw * (wlo - w0)) +
        max (gt * (T - t0)) (gt * (0 - t0)))
      if 1 < sl then 5
      else
        let fac := if sl ≤ 0 then 1 else 1 + sl + sl * sl
        rdUp PL (rdUp PL (w0 * expUp t0) * rdUp PL (D0 * fac))

/-- Upper bound of `h_j(k/720)` times the envelope for the two intervals adjoining the knot
`k/720`; `Rm ≤ ρ √((B_{z+1}-δ) h_z(l/720)/(B_j-δ))`, `Rp ≥ ρ √((B_z-δ) h_z((l+1)/720)/(B_{j+1}-δ))`. -/
def eKnot (l j : Nat) (Rm Rp : Rat) (k : Nat) : Rat :=
  let kp := min (k + 1) 720
  let km := k - 1
  let sl := sHLo j km
  if sl ≤ 0 then rdUp PL (5 * hQ j k)
  else
    let A : Rat := mkRat (72000 + 149 * l) 144000
    let K : Rat := mkRat (72000 + 149 * kp) 144000
    let wlo := rdDn PL (Rm / sHHi j kp)
    let whi := rdUp PL (Rp / sl)
    rdUp PL (envCert A K (TkTab.getD kp 7) wlo whi * hQ j k)

/-! ### Boxes -/

/-- Index of the segment `[k/720, (k+1)/720]` containing `y` (`0 ≤ y ≤ 1`). -/
def segIdx (y : Rat) : Nat := min 719 (y * 720).floor.toNat

/-- Piecewise affine interpolation of the knot values `J k` at `k/720`. -/
def pwAffQ (J : Nat → Rat) (y : Rat) : Rat :=
  let k := segIdx y
  J k + (J (k + 1) - J k) * (y * 720 - (k : Rat))

/-- `∫₀^y` of the interpolant (`pre k` is the integral up to `k/720`). -/
def primQ (J pre : Nat → Rat) (y : Rat) : Rat :=
  let k := segIdx y
  let r := y - mkRat k 720
  pre k + J k * r + (J (k + 1) - J k) * 360 * (r * r)

/-- Data of one cell `(l, z, j)`. -/
structure CellData where
  l : Nat
  R0 : RowC
  R1 : RowC
  J : Nat → Rat
  pre : Nat → Rat
  jj : Nat

def planeVal (p : Plane) (x pht : Rat) : Rat := min p.C (p.n + x * (p.b - p.e * pht))

/-- The part of a relaxed row that depends on `x` only. -/
def rowA (R : RowC) (x : Rat) : Rat :=
  R.a0 + R.a1 * (1 - x) + R.a2 * ((1 - x) * (1 - x)) + x * R.a4

/-- The three clipped terms of a relaxed row. -/
def rowP (R : RowC) (x pht : Rat) : Rat :=
  planeVal R.p1 x pht + planeVal R.p2 x pht + planeVal R.p3 x pht

/-- Value of a relaxed row at `(x, c)`; `phd`, `pht` are the upper bounds of `ψ(d/B_{j+1})`,
`ψ(t/B_{j+1})`. -/
def rowVal (R : RowC) (x c phd pht : Rat) : Rat :=
  rowA R x + x * (R.a3 * c + R.a5 * phd) + rowP R x pht

/-- The three Bernstein combinations (in `x`, with the slab weight `ϑ = 720 x - l`) of the values of
the two relaxed rows at a corner `(τ, c)` of a box, at the two ends `x0, x1`; the mean of `Ĵ` and
the margin are not yet subtracted.  `A00 = rowA R0 x0`, `A01 = rowA R0 x1`, `A10 = rowA R1 x0`,
`A11 = rowA R1 x1`. -/
def bern (D : CellData) (ed et : Rat × Rat × Rat) (ds ts x0 x1 th0 th1 A00 A01 A10 A11 ta cb : Rat) :
    Rat × Rat × Rat :=
  let pt0 := psiHat et ts (ta * x0)
  let pt1 := psiHat et ts (ta * x1)
  let pd0 := psiHat ed ds (cb + ta * x0)
  let pd1 := psiHat ed ds (cb + ta * x1)
  let b00 := A00 + x0 * (D.R0.a3 * cb + D.R0.a5 * pd0) + rowP D.R0 x0 pt0
  let b01 := A01 + x1 * (D.R0.a3 * cb + D.R0.a5 * pd1) + rowP D.R0 x1 pt1
  let b10 := A10 + x0 * (D.R1.a3 * cb + D.R1.a5 * pd0) + rowP D.R1 x0 pt0
  let b11 := A11 + x1 * (D.R1.a3 * cb + D.R1.a5 * pd1) + rowP D.R1 x1 pt1
  ((1 - th0) * b00 + th0 * b10,
   (1 - th0) * b01 + th0 * b11 + (1 - th1) * b00 + th1 * b10,
   (1 - th1) * b01 + th1 * b11)

/-- The test of one corner: the three Bernstein coefficients of the quadratic in `x`, after
subtracting `x g + Kb/ta` (the bound for `x` times the mean of `Ĵ`) and the margin. -/
def cornerTest (q : Rat × Rat × Rat) (x0 x1 g KA : Rat) : Bool :=
  decide (x0 * g + KA + marginQ ≤ q.1) &&
  decide ((x0 + x1) * g + 2 * KA + 2 * marginQ ≤ q.2.1) &&
  decide (x1 * g + KA + marginQ ≤ q.2.2)

/-- Certified test of the inequality on the box `[x0,x1] × [t0,t1] × [c0,c1]` in the variables
`(x, τ, c)` (`t = τ x`).  The mean of `Ĵ` over `[1 - c - t, 1 - c]` is bounded either by the
constant `Ĵ(1 - c0)` (first test) or, if `t0 > 0`, by `g + K(c)/t` with `g = Ĵ(y_m)` and `K` the
chord of `Φ(1 - ·)`, `Φ(y) = ∫_{y_m}^y (Ĵ - g)` (second test). -/
def boxOK (D : CellData) (x0 x1 t0 t1 c0 c1 : Rat) : Bool :=
  let dc := (c0 + t0 * x0 + c1 + t1 * x1) / 2
  let di := binIdx dc
  let ed := psiT D.jj di
  let ds : Rat := mkRat di NBINS
  let ti := binIdx ((t0 * x0 + t1 * x1) / 2)
  let et := psiT D.jj ti
  let ts : Rat := mkRat ti NBINS
  let th0 := x0 * 720 - (D.l : Rat)
  let th1 := x1 * 720 - (D.l : Rat)
  let A00 := rowA D.R0 x0
  let A01 := rowA D.R0 x1
  let A10 := rowA D.R1 x0
  let A11 := rowA D.R1 x1
  let q00 := bern D ed et ds ts x0 x1 th0 th1 A00 A01 A10 A11 t0 c0
  let q01 := bern D ed et ds ts x0 x1 th0 th1 A00 A01 A10 A11 t0 c1
  let q10 := bern D ed et ds ts x0 x1 th0 th1 A00 A01 A10 A11 t1 c0
  let q11 := bern D ed et ds ts x0 x1 th0 th1 A00 A01 A10 A11 t1 c1
  let gF := pwAffQ D.J (1 - c0)
  (cornerTest q00 x0 x1 gF 0 && cornerTest q01 x0 x1 gF 0 &&
    cornerTest q10 x0 x1 gF 0 && cornerTest q11 x0 x1 gF 0) ||
  (decide (0 < t0) &&
    (let ym : Rat := rdDn 24 (1 - clampQ 0 1 dc)
     let g := pwAffQ D.J ym
     let Pm := primQ D.J D.pre ym
     let K0 := primQ D.J D.pre (1 - c0) - Pm - g * (1 - c0 - ym)
     let K1 := primQ D.J D.pre (1 - c1) - Pm - g * (1 - c1 - ym)
     cornerTest q00 x0 x1 g (K0 / t0) && cornerTest q01 x0 x1 g (K1 / t0) &&
       cornerTest q10 x0 x1 g (K0 / t1) && cornerTest q11 x0 x1 g (K1 / t1)))

/-- Adaptive cover of the part `c ≤ 1 - x` of a box by accepted boxes. -/
def cover (D : CellData) : Nat → Rat → Rat → Rat → Rat → Rat → Rat → Bool
  | fuel, x0, x1, t0, t1, c0, c1' =>
    if 1 - x0 < c0 then true
    else
      let c1 := min c1' (1 - x0)
      if boxOK D x0 x1 t0 t1 c0 c1 then true
      else
        match fuel with
        | 0 => false
        | fuel + 1 =>
          let wx := x1 - x0
          let wt := (t1 - t0) * x1
          let wc := c1 - c0
          if wx ≤ wt ∧ wc ≤ wt then
            let m := (t0 + t1) / 2
            cover D fuel x0 x1 t0 m c0 c1 && cover D fuel x0 x1 m t1 c0 c1
          else if wx ≤ wc then
            let m := (c0 + c1) / 2
            cover D fuel x0 x1 t0 t1 c0 m && cover D fuel x0 x1 t0 t1 m c1
          else
            let m := (x0 + x1) / 2
            cover D fuel x0 m t0 t1 c0 c1 && cover D fuel m x1 t0 t1 c0 c1

/-- Number of accepted boxes of `cover` (statistics only; not used in proofs). -/
def coverCount (D : CellData) : Nat → Rat → Rat → Rat → Rat → Rat → Rat → Nat
  | fuel, x0, x1, t0, t1, c0, c1' =>
    if 1 - x0 < c0 then 0
    else
      let c1 := min c1' (1 - x0)
      if boxOK D x0 x1 t0 t1 c0 c1 then 1
      else
        match fuel with
        | 0 => 1000000000000
        | fuel + 1 =>
          let wx := x1 - x0
          let wt := (t1 - t0) * x1
          let wc := c1 - c0
          if wx ≤ wt ∧ wc ≤ wt then
            let m := (t0 + t1) / 2
            coverCount D fuel x0 x1 t0 m c0 c1 + coverCount D fuel x0 x1 m t1 c0 c1
          else if wx ≤ wc then
            let m := (c0 + c1) / 2
            coverCount D fuel x0 x1 t0 t1 c0 m + coverCount D fuel x0 x1 t0 t1 m c1
          else
            let m := (x0 + x1) / 2
            coverCount D fuel x0 m t0 t1 c0 c1 + coverCount D fuel m x1 t0 t1 c0 c1

/-! ### Cells and slabs -/

/-- The knot values of `Ĵ_{l,z,j}` (running maxima), as a table. -/
def JArr (l z j : Nat) : Array Rat :=
  let Rm := sqrtLo (ratioLo z j * hQ z l)
  let Rp := sqrtHi (ratioHi z j * hQ z (l + 1))
  scanTab (fun acc k => max acc (eKnot l j Rm Rp (k + 1))) (eKnot l j Rm Rp 0) 720

/-- The integrals of `Ĵ` up to the knots. -/
def preArr (J : Nat → Rat) : Array Rat :=
  scanTab (fun acc k => acc + (J k + J (k + 1)) / 1440) 0 720

def cellData (l z j : Nat) : CellData :=
  let Ja := JArr l z j
  let Jf := fun k => Ja.getD k 0
  let pa := preArr Jf
  { l := l, R0 := rowC l l z j, R1 := rowC l (l + 1) z j, J := Jf, pre := fun k => pa.getD k 0,
    jj := j + 1 }

/-- Maximal depth of the subdivision. -/
def coverFuel : Nat := 80

def cellOK (l z j : Nat) : Bool :=
  cover (cellData l z j) coverFuel (mkRat l 720) (mkRat (l + 1) 720) 0 1 0 (1 - mkRat l 720)

def cellCount (l z j : Nat) : Nat :=
  coverCount (cellData l z j) coverFuel (mkRat l 720) (mkRat (l + 1) 720) 0 1 0 (1 - mkRat l 720)

/-- The check of the slab `I_l`: all `112²` pairs of types. -/
def slabOK (l : Nat) : Bool :=
  decide ((etaI l).hi < 1) &&
    (List.range 112).all fun z => (List.range 112).all fun j => cellOK l z j

/-- The check of the slabs `a, …, b-1`. -/
def slabsOK (a b : Nat) : Bool := (List.range' a (b - a)).all slabOK

/-- Number of accepted boxes on the slab `l` (statistics only). -/
def slabCount (l : Nat) : Nat :=
  (List.range 112).foldl (fun s z => (List.range 112).foldl (fun s j => s + cellCount l z j) s) 0

end ColoringTriangleFree.Num
