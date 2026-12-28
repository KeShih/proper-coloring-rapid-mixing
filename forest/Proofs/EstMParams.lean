import Proofs.EstMCount
import Proofs.EstMDecide
import Proofs.EstSteps

/-!
# Est: the numerical parameters of §11, computed by one fixed program

On the parsed data `d : CData` (`Proofs/EstMGraph.lean`) this file computes, in polynomial
time, the parameters of `Targets/Preparation.lean` and identifies them on `cdata s`:

* `cLogQ x`, the exact value of `cLog x = ⌈log x / log 2⌉₊` on rationals (`cLogQ_eq`);
* `cBlankWeight`, `cAccuracy`, `cK`, `cL`, `cJ`, `cPsi`, `cR`, `cHalf`, `cSteps`, `cCap`,
  `cTapeLength`, with specs `cX_spec : cX (cdata s) = s.X` and `cX_pt : PT cX`.  The failed
  components are those of `cFailed d` (`Proofs/EstMDecide.lean`); the parameters that depend on
  `h` therefore need `s.g.valid`, `0 < s.η`, `s.η < 1` (as `mem_cFailed` does).

The estimator loops `h`, `k`, `J`, `stepsPerSample`, `2·halfBatches+1` times and reads
`cap`, `tapeLength` coins.  These counts are polynomial in `N`, `⌈1/η⌉₊` and the bit length of
`δ`, but not in the bit length of the input alone.  The machine input is
`a : MData = CData × Word`, whose word is `Word.unary ⌈1/η⌉₊`.  We prove crude polynomial
bounds (`mp_poly`), fix one budget `mp_budget` for all valid setups (`mp_exists_budget`) and
cut every count off at the guard `mp_bound a = mp_budget.atSize (size a)`:

* `cX_unary_pt : PT (fun a : MData => Word.unary (min (cX a.1) (mp_bound a)))` holds on every
  input, so it can be used inside a program that is total in `(g, ε, δ, w)`;
* on inputs `(cdata s, Word.unary ⌈1/s.η⌉₊)` of valid setups with unit errors the guard never
  binds (`mp_cX_le_bound`), so the word is `Word.unary s.X` (`mp_cX_unary_eq`);
* `mp_unary_valid_pt` gives the unguarded words as `PT` functions on the subtype of such inputs.

`cLog` uses `Real.log`, which is even: `cLog (-4) = 2`.  So `cLogQ x` is the least `k` with
`|x| ≤ 2^k` (`mp_cLogQ_le_iff`), computed by counting the `k < size |num x|` with
`den x · 2^k < |num x|`; for `x ≥ 0` this is `0` when `x ≤ 1` and otherwise the least `k`
with `x ≤ 2^k`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-! ## Exact `cLog` on rationals -/

/-- `cLog x`: the number of `k < size |num x|` with `den x · 2^k < |num x|`, that is, the
least `k` with `|x| ≤ 2^k`. -/
def cLogQ (x : ℚ) : ℕ :=
  (List.range x.num.natAbs.size).countP fun k => decide (x.den * 2 ^ k < x.num.natAbs)

theorem mp_cLog_le_iff_abs (x : ℚ) (k : ℕ) : cLog x ≤ k ↔ |x| ≤ 2 ^ k := by
  unfold cLog
  rw [Nat.ceil_le]
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hl2, ← Real.log_pow, ← Real.log_abs]
  by_cases hx : x = 0
  · subst hx
    simp only [Rat.cast_zero, abs_zero, Real.log_zero]
    constructor
    · intro _; positivity
    · intro _; exact Real.log_nonneg (one_le_pow₀ (by norm_num))
  · have hpos : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
    rw [Real.log_le_log_iff hpos (by positivity)]
    have e : |(x : ℝ)| = ((|x| : ℚ) : ℝ) := by push_cast; rfl
    rw [e]
    exact_mod_cast Iff.rfl

theorem mp_abs_eq (x : ℚ) : |x| = (x.num.natAbs : ℚ) / x.den := by
  conv_lhs => rw [← Rat.num_div_den x]
  rw [abs_div, Nat.abs_cast]
  congr 1
  simp

theorem mp_cLog_le_iff (x : ℚ) (k : ℕ) : cLog x ≤ k ↔ x.num.natAbs ≤ x.den * 2 ^ k := by
  rw [mp_cLog_le_iff_abs, mp_abs_eq, div_le_iff₀ (by exact_mod_cast x.den_pos)]
  constructor
  · intro h
    have : ((x.num.natAbs : ℕ) : ℚ) ≤ ((x.den * 2 ^ k : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((x.num.natAbs : ℕ) : ℚ) ≤ ((x.den * 2 ^ k : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this; linarith

theorem mp_cLog_le_size (x : ℚ) : cLog x ≤ x.num.natAbs.size := by
  rw [mp_cLog_le_iff]
  have h1 := Nat.lt_size_self x.num.natAbs
  have h2 := x.den_pos
  calc x.num.natAbs ≤ 1 * 2 ^ x.num.natAbs.size := by omega
    _ ≤ x.den * 2 ^ x.num.natAbs.size := Nat.mul_le_mul_right _ h2

theorem cLogQ_eq (x : ℚ) : cLogQ x = cLog x := by
  unfold cLogQ
  have e : ∀ k, decide (x.den * 2 ^ k < x.num.natAbs) = decide (k < cLog x) := by
    intro k
    refine decide_eq_decide.2 ?_
    rw [← not_le, ← not_le, mp_cLog_le_iff]
  simp only [e]
  rw [mg_countP_range_lt]
  exact min_eq_left (mp_cLog_le_size x)

theorem mp_cLogQ_le_iff (x : ℚ) (k : ℕ) : cLogQ x ≤ k ↔ |x| ≤ 2 ^ k := by
  rw [cLogQ_eq, mp_cLog_le_iff_abs]

/-- The exponent `cLogQ x` is at most the bit length of `x`. -/
theorem mp_cLogQ_le_size (x : ℚ) : cLogQ x ≤ size x := by
  rw [cLogQ_eq, size_rat]
  have := mp_cLog_le_size x
  omega

theorem cLogQ_pt : PT cLogQ := by
  have hS : PT (fun x : ℚ => x.num.natAbs.size) := by fun_prop
  have hR : PT (fun x : ℚ => List.range x.num.natAbs.size) :=
    PT.range hS (PT.unary_size PT.id) fun x => by
      rw [Word.len_unary, size_rat]; omega
  have hp : PT (fun q : ℚ × ℕ =>
      decide (q.1.den * 2 ^ (min q.2 q.1.num.natAbs.size) < q.1.num.natAbs)) := by
    have h1 : PT (fun q : ℚ × ℕ => q.1) := PT.fst PT.id
    have h2 : PT (fun q : ℚ × ℕ => q.2) := PT.snd PT.id
    have hpow : PT (fun q : ℚ × ℕ => 2 ^ (min q.2 q.1.num.natAbs.size)) :=
      PT.pow (PT.const 2) (PT.min h2 (hS.comp h1)) (PT.unary_size h1) fun q => by
        rw [Word.len_unary, size_rat]; omega
    exact PT.dec_lt (PT.mul (PT.den h1) hpow) (PT.natAbs (PT.num h1))
  have hc := PT.countP (xs := fun x : ℚ => List.range x.num.natAbs.size)
    (p := fun (x : ℚ) (k : ℕ) => decide (x.den * 2 ^ (min k x.num.natAbs.size) < x.num.natAbs))
    hR hp
  refine hc.congr fun x => ?_
  unfold cLogQ
  refine List.countP_congr fun k hk => ?_
  rw [List.mem_range] at hk
  rw [min_eq_left hk.le]


/-! ## The parameters

`h` is `cH d (cFailed d)`, the number of vertices in no failed component. -/

section Defs
variable (d : CData)

def cBlankWeight : ℚ := cEta d * cTheta d / (64 * ((cN d : ℚ) + 1) ^ 2)
def cAccuracy : ℚ := cEta d / 8
def cK : ℕ := cLogQ (1 + (cQ d : ℚ) / cBlankWeight d)
def cL : ℕ := cH d (cFailed d) * cK d
def cJ : ℕ := ⌈32 * (cH d (cFailed d) : ℚ) / cAccuracy d ^ 2⌉₊
def cPsi : ℚ := 1 / (24 * (cL d : ℚ) * (cJ d : ℚ))
def cR : ℕ := cLogQ ((cQ d : ℚ) + (cH d (cFailed d) : ℚ))
def cHalf : ℕ := 4 * cLogQ (1 / cDelta d)
def cSteps : ℕ :=
  ⌈(2 * (4 : ℚ) ^ cR d / cBlankWeight d) *
    ((cH d (cFailed d) : ℚ) * (cLogQ (((cQ d : ℚ) + 1) / cBlankWeight d) : ℚ) +
      2 * (cLogQ (2 / cPsi d) : ℚ))⌉₊
def cCap : ℕ := 12 * cL d * cJ d * cSteps d * (9 + 2 * cR d)
def cTapeLength : ℕ :=
  if cZeroCase d (cFailed d) = true ∨ cH d (cFailed d) * cQ d = 0 then 0
  else (2 * cHalf d + 1) * cCap d
end Defs

section Specs
variable (s : Estimator.Setup)

theorem cBlankWeight_spec : cBlankWeight (cdata s) = s.blankWeight := by
  unfold cBlankWeight Estimator.Setup.blankWeight
  rw [cTheta_spec, cEta_cdata, cN_cdata]

theorem cAccuracy_spec : cAccuracy (cdata s) = s.accuracy := by
  unfold cAccuracy Estimator.Setup.accuracy
  rw [cEta_cdata]

theorem cK_spec : cK (cdata s) = s.k := by
  unfold cK Estimator.Setup.k
  rw [cLogQ_eq, cQ_spec, cBlankWeight_spec]

theorem cHalf_spec : cHalf (cdata s) = s.halfBatches := by
  unfold cHalf Estimator.Setup.halfBatches
  rw [cLogQ_eq, cDelta_cdata]

variable {s} (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
include hvalid hη0 hη1

/-- The number `h` of remaining vertices. -/
theorem mp_h_spec : cH (cdata s) (cFailed (cdata s)) = s.h :=
  cH_spec s (mem_cFailed s hvalid hη0 hη1) List.filter_sublist.subset

theorem cL_spec : cL (cdata s) = s.L := by
  unfold cL Estimator.Setup.L
  rw [mp_h_spec hvalid hη0 hη1, cK_spec]

theorem cJ_spec : cJ (cdata s) = s.J := by
  unfold cJ Estimator.Setup.J
  rw [mp_h_spec hvalid hη0 hη1, cAccuracy_spec]

theorem cPsi_spec : cPsi (cdata s) = s.ψ := by
  unfold cPsi Estimator.Setup.ψ
  rw [cL_spec hvalid hη0 hη1, cJ_spec hvalid hη0 hη1]

theorem cR_spec : cR (cdata s) = s.r := by
  unfold cR Estimator.Setup.r
  rw [cLogQ_eq, cQ_spec, mp_h_spec hvalid hη0 hη1]

theorem cSteps_spec : cSteps (cdata s) = s.stepsPerSample := by
  unfold cSteps Estimator.Setup.stepsPerSample
  rw [cR_spec hvalid hη0 hη1, cBlankWeight_spec, mp_h_spec hvalid hη0 hη1, cQ_spec, cLogQ_eq,
    cLogQ_eq, cPsi_spec hvalid hη0 hη1]

theorem cCap_spec : cCap (cdata s) = s.cap := by
  unfold cCap Estimator.Setup.cap
  rw [cL_spec hvalid hη0 hη1, cJ_spec hvalid hη0 hη1, cSteps_spec hvalid hη0 hη1,
    cR_spec hvalid hη0 hη1]

theorem cTapeLength_spec : cTapeLength (cdata s) = s.tapeLength := by
  unfold cTapeLength Estimator.Setup.tapeLength
  have hz := cZeroCase_spec s (mem_cFailed s hvalid hη0 hη1) List.filter_sublist.subset
  refine if_congr ?_ rfl ?_
  · rw [hz, mp_h_spec hvalid hη0 hη1, cQ_spec]
  · rw [cHalf_spec, cCap_spec hvalid hη0 hη1]

end Specs


/-! ## Polynomial time

Composition forms for `fun_prop`, then the plain statements. -/

section PTs
variable {α : Type*} [Code α] {f : α → CData}

@[fun_prop] theorem mp_cLogQ_comp {x : α → ℚ} (hx : PT x) : PT (fun a => cLogQ (x a)) :=
  cLogQ_pt.comp hx

/-- Powers with exponent `cLogQ x`: the exponent is at most the size of `x`. -/
theorem mp_rat_pow_cLogQ {u x : α → ℚ} (hu : PT u) (hx : PT x) :
    PT (fun a => u a ^ cLogQ (x a)) :=
  PT.rat_pow hu (mp_cLogQ_comp hx) (PT.unary_size hx) fun a => by
    rw [Word.len_unary]; exact mp_cLogQ_le_size _

@[fun_prop] theorem mp_hd_comp (h : PT f) : PT (fun a => cH (f a) (cFailed (f a))) :=
  mc_cH_comp h (md_cFailed_comp h)

@[fun_prop] theorem mp_cBlankWeight_comp (h : PT f) : PT (fun a => cBlankWeight (f a)) := by
  unfold cBlankWeight
  have h1 : PT (fun a => cEta (f a)) := mg_cEta_comp h
  have h2 : PT (fun a => cTheta (f a)) := mg_cTheta_comp h
  have h3 : PT (fun a => (cN (f a) : ℚ)) := PT.natCast_rat (mg_cN_comp h)
  fun_prop

@[fun_prop] theorem mp_cAccuracy_comp (h : PT f) : PT (fun a => cAccuracy (f a)) := by
  unfold cAccuracy
  have h1 : PT (fun a => cEta (f a)) := mg_cEta_comp h
  fun_prop

@[fun_prop] theorem mp_cK_comp (h : PT f) : PT (fun a => cK (f a)) := by
  unfold cK
  have h1 : PT (fun a => (cQ (f a) : ℚ)) := PT.natCast_rat (mc_cQ_comp h)
  have h2 : PT (fun a => cBlankWeight (f a)) := mp_cBlankWeight_comp h
  exact mp_cLogQ_comp (PT.rat_add (PT.const 1) (PT.rat_div h1 h2))

@[fun_prop] theorem mp_cL_comp (h : PT f) : PT (fun a => cL (f a)) := by
  unfold cL
  exact PT.mul (mp_hd_comp h) (mp_cK_comp h)

@[fun_prop] theorem mp_cJ_comp (h : PT f) : PT (fun a => cJ (f a)) := by
  unfold cJ
  have h1 : PT (fun a => (cH (f a) (cFailed (f a)) : ℚ)) := PT.natCast_rat (mp_hd_comp h)
  have h2 : PT (fun a => cAccuracy (f a)) := mp_cAccuracy_comp h
  fun_prop

@[fun_prop] theorem mp_cPsi_comp (h : PT f) : PT (fun a => cPsi (f a)) := by
  unfold cPsi
  have h1 : PT (fun a => (cL (f a) : ℚ)) := PT.natCast_rat (mp_cL_comp h)
  have h2 : PT (fun a => (cJ (f a) : ℚ)) := PT.natCast_rat (mp_cJ_comp h)
  fun_prop

@[fun_prop] theorem mp_cR_comp (h : PT f) : PT (fun a => cR (f a)) := by
  unfold cR
  have h1 : PT (fun a => (cQ (f a) : ℚ)) := PT.natCast_rat (mc_cQ_comp h)
  have h2 : PT (fun a => (cH (f a) (cFailed (f a)) : ℚ)) := PT.natCast_rat (mp_hd_comp h)
  exact mp_cLogQ_comp (PT.rat_add h1 h2)

@[fun_prop] theorem mp_cHalf_comp (h : PT f) : PT (fun a => cHalf (f a)) := by
  unfold cHalf
  have h1 : PT (fun a => cDelta (f a)) := mg_cDelta_comp h
  exact PT.mul (PT.const 4) (mp_cLogQ_comp (PT.rat_div (PT.const 1) h1))

@[fun_prop] theorem mp_cSteps_comp (h : PT f) : PT (fun a => cSteps (f a)) := by
  unfold cSteps
  have hQ : PT (fun a => (cQ (f a) : ℚ)) := PT.natCast_rat (mc_cQ_comp h)
  have hH : PT (fun a => (cH (f a) (cFailed (f a)) : ℚ)) := PT.natCast_rat (mp_hd_comp h)
  have hB : PT (fun a => cBlankWeight (f a)) := mp_cBlankWeight_comp h
  have hP : PT (fun a => cPsi (f a)) := mp_cPsi_comp h
  have h4 : PT (fun a => (4 : ℚ) ^ cR (f a)) := by
    unfold cR
    exact mp_rat_pow_cLogQ (PT.const 4) (PT.rat_add hQ hH)
  have hc1 : PT (fun a => (cLogQ (((cQ (f a) : ℚ) + 1) / cBlankWeight (f a)) : ℚ)) :=
    PT.natCast_rat (mp_cLogQ_comp (PT.rat_div (PT.rat_add hQ (PT.const 1)) hB))
  have hc2 : PT (fun a => (cLogQ (2 / cPsi (f a)) : ℚ)) :=
    PT.natCast_rat (mp_cLogQ_comp (PT.rat_div (PT.const 2) hP))
  exact PT.natCeil (PT.rat_mul (PT.rat_div (PT.rat_mul (PT.const 2) h4) hB)
    (PT.rat_add (PT.rat_mul hH hc1) (PT.rat_mul (PT.const 2) hc2)))

@[fun_prop] theorem mp_cCap_comp (h : PT f) : PT (fun a => cCap (f a)) := by
  unfold cCap
  exact PT.mul (PT.mul (PT.mul (PT.mul (PT.const 12) (mp_cL_comp h)) (mp_cJ_comp h))
    (mp_cSteps_comp h)) (PT.add (PT.const 9) (PT.mul (PT.const 2) (mp_cR_comp h)))

@[fun_prop] theorem mp_cTapeLength_comp (h : PT f) : PT (fun a => cTapeLength (f a)) := by
  unfold cTapeLength
  have hz : PT (fun a => cZeroCase (f a) (cFailed (f a))) := mc_cZeroCase_comp h (md_cFailed_comp h)
  have hc : PT (fun a => decide (cZeroCase (f a) (cFailed (f a)) = true ∨
      cH (f a) (cFailed (f a)) * cQ (f a) = 0)) :=
    PT.dec_or (PT.dec_true hz) (PT.dec_eq (PT.mul (mp_hd_comp h) (mc_cQ_comp h)) (PT.const 0))
  exact PT.ite hc (PT.const 0) (PT.mul (PT.add (PT.mul (PT.const 2) (mp_cHalf_comp h))
    (PT.const 1)) (mp_cCap_comp h))

end PTs

theorem cBlankWeight_pt : PT (fun d : CData => cBlankWeight d) := mp_cBlankWeight_comp PT.id
theorem cAccuracy_pt : PT (fun d : CData => cAccuracy d) := mp_cAccuracy_comp PT.id
theorem cK_pt : PT (fun d : CData => cK d) := mp_cK_comp PT.id
theorem cL_pt : PT (fun d : CData => cL d) := mp_cL_comp PT.id
theorem cJ_pt : PT (fun d : CData => cJ d) := mp_cJ_comp PT.id
theorem cPsi_pt : PT (fun d : CData => cPsi d) := mp_cPsi_comp PT.id
theorem cR_pt : PT (fun d : CData => cR d) := mp_cR_comp PT.id
theorem cHalf_pt : PT (fun d : CData => cHalf d) := mp_cHalf_comp PT.id
theorem cSteps_pt : PT (fun d : CData => cSteps d) := mp_cSteps_comp PT.id
theorem cCap_pt : PT (fun d : CData => cCap d) := mp_cCap_comp PT.id
theorem cTapeLength_pt : PT (fun d : CData => cTapeLength d) := mp_cTapeLength_comp PT.id

/-! ## Crude polynomial bounds on the loop counts

With `N = s.g.N`, `A = ⌈1/η⌉₊` and `D = size (den δ)`, every count is at most a fixed
polynomial in `N`, `A`, `D`.  The bounds are crude (no attempt at the exponents of
`Proofs/EstSteps.lean`) and hold in every case, including `h = 0` or `Q = 0`. -/

/-- `cLog x ≤ m` as soon as `|x| ≤ m`. -/
theorem mp_cLog_le_of_abs_le (x : ℚ) (m : ℕ) (h : |x| ≤ m) : cLog x ≤ m := by
  rw [mp_cLog_le_iff_abs]
  refine h.trans ?_
  have : m < 2 ^ m := Nat.lt_two_pow_self
  exact_mod_cast this.le

/-- `2 ^ cLog x ≤ 2m` as soon as `|x| ≤ m` and `1 ≤ m`. -/
theorem mp_two_pow_cLog_le (x : ℚ) (m : ℕ) (hm : 1 ≤ m) (h : |x| ≤ m) :
    2 ^ cLog x ≤ 2 * m := by
  rcases hc : cLog x with _ | c
  · simp only [pow_zero]; omega
  · have h1 : ¬ cLog x ≤ c := by omega
    rw [mp_cLog_le_iff_abs, not_le] at h1
    have h2 : ((2 ^ c : ℕ) : ℚ) < m := by push_cast; exact h1.trans_le h
    have h3 : 2 ^ c < m := by exact_mod_cast h2
    rw [pow_succ]; omega

/-- `4096 N⁵ A²`, with `A = ⌈1/η⌉₊`. -/
def mp_V (N A : ℕ) : ℕ := 4096 * N ^ 5 * A ^ 2
def mp_bL (N A : ℕ) : ℕ := N * (1 + mp_V N A)
def mp_bJ (N A : ℕ) : ℕ := 2048 * N * A ^ 2
def mp_bS (N A : ℕ) : ℕ :=
  2 * (16 * N ^ 2) * (4096 * N ^ 4 * A ^ 2) * (N * mp_V N A + 2 * (48 * mp_bL N A * mp_bJ N A))
def mp_bC (N A : ℕ) : ℕ := 12 * mp_bL N A * mp_bJ N A * mp_bS N A * (9 + 2 * (2 * N))
/-- One polynomial in `N`, `A = ⌈1/η⌉₊` and `D = size(den δ)` above all loop counts. -/
def mp_poly (N A D : ℕ) : ℕ :=
  (1 + mp_V N A) + N + mp_bL N A + mp_bJ N A + 2 * N + mp_bS N A + mp_bC N A +
    (2 * (4 * D) + 1) + (2 * (4 * D) + 1) * mp_bC N A

section Bounds
variable (s : Estimator.Setup)

theorem mp_n1_le_N : s.g.n + 1 ≤ s.g.N := by unfold CountInput.N; omega
theorem mp_E1_le_N : s.g.activeEdges.card + 1 ≤ s.g.N := by unfold CountInput.N; omega
theorem mp_Q1_le_N : s.g.Q + 1 ≤ s.g.N := by unfold CountInput.N; omega
theorem mp_h_le_N : s.h ≤ s.g.N := by have := h_le_n_nat s; have := mp_n1_le_N s; omega

theorem mp_inv_eta_le : 1 / s.η ≤ (⌈1 / s.η⌉₊ : ℚ) := Nat.le_ceil _

theorem mp_inv_bw_le (hη0 : 0 < s.η) :
    1 / s.blankWeight ≤ 4096 * (s.g.N : ℚ) ^ 4 * (⌈1 / s.η⌉₊ : ℚ) ^ 2 := by
  have hη : s.η ≠ 0 := hη0.ne'
  have hn : ((s.g.n : ℚ) + 1) ≠ 0 := by positivity
  have hE : ((s.g.activeEdges.card : ℚ) + 1) ≠ 0 := by positivity
  have e : 1 / s.blankWeight = 4096 * (((s.g.n : ℚ) + 1) ^ 3 *
      ((s.g.activeEdges.card : ℚ) + 1)) * (1 / s.η) ^ 2 := by
    unfold Estimator.Setup.blankWeight Estimator.Setup.θ
    field_simp
    ring
  have h1 : ((s.g.n : ℚ) + 1) ^ 3 * ((s.g.activeEdges.card : ℚ) + 1) ≤ (s.g.N : ℚ) ^ 4 := by
    have a := mp_n1_le_N s
    have b := mp_E1_le_N s
    have : (s.g.n + 1) ^ 3 * (s.g.activeEdges.card + 1) ≤ s.g.N ^ 4 := by
      calc (s.g.n + 1) ^ 3 * (s.g.activeEdges.card + 1) ≤ s.g.N ^ 3 * s.g.N :=
            Nat.mul_le_mul (Nat.pow_le_pow_left a 3) b
        _ = s.g.N ^ 4 := by ring
    exact_mod_cast this
  have h2 : (1 / s.η) ^ 2 ≤ (⌈1 / s.η⌉₊ : ℚ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mp_inv_eta_le s) 2
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [e]
  nlinarith [h3]

theorem mp_Q1_div_bw_le (hη0 : 0 < s.η) :
    ((s.g.Q : ℚ) + 1) / s.blankWeight ≤ (mp_V s.g.N ⌈1 / s.η⌉₊ : ℚ) := by
  have hbw : 0 < s.blankWeight := blankWeight_pos s hη0
  have hQ : ((s.g.Q : ℚ) + 1) ≤ s.g.N := by exact_mod_cast mp_Q1_le_N s
  rw [div_eq_mul_one_div]
  unfold mp_V
  push_cast
  calc ((s.g.Q : ℚ) + 1) * (1 / s.blankWeight)
      ≤ (s.g.N : ℚ) * (4096 * (s.g.N : ℚ) ^ 4 * (⌈1 / s.η⌉₊ : ℚ) ^ 2) :=
        mul_le_mul hQ (mp_inv_bw_le s hη0) (by positivity) (by positivity)
    _ = 4096 * (s.g.N : ℚ) ^ 5 * (⌈1 / s.η⌉₊ : ℚ) ^ 2 := by ring

theorem mp_k_le (hη0 : 0 < s.η) : s.k ≤ 1 + mp_V s.g.N ⌈1 / s.η⌉₊ := by
  have hbw : 0 < s.blankWeight := blankWeight_pos s hη0
  have h1 : (s.g.Q : ℚ) / s.blankWeight ≤ ((s.g.Q : ℚ) + 1) / s.blankWeight :=
    div_le_div_of_nonneg_right (by linarith) hbw.le
  have h2 := mp_Q1_div_bw_le s hη0
  have h0 : (0 : ℚ) ≤ (s.g.Q : ℚ) / s.blankWeight := by positivity
  unfold Estimator.Setup.k
  refine mp_cLog_le_of_abs_le _ _ ?_
  rw [abs_of_nonneg (by linarith)]
  push_cast
  linarith

theorem mp_L_le (hη0 : 0 < s.η) : s.L ≤ mp_bL s.g.N ⌈1 / s.η⌉₊ := by
  unfold Estimator.Setup.L mp_bL
  exact Nat.mul_le_mul (mp_h_le_N s) (mp_k_le s hη0)

theorem mp_J_le (hη0 : 0 < s.η) : s.J ≤ mp_bJ s.g.N ⌈1 / s.η⌉₊ := by
  unfold Estimator.Setup.J Estimator.Setup.accuracy mp_bJ
  rw [Nat.ceil_le]
  have hη : s.η ≠ 0 := hη0.ne'
  have hh : (s.h : ℚ) ≤ s.g.N := by exact_mod_cast mp_h_le_N s
  have h2 : (1 / s.η) ^ 2 ≤ (⌈1 / s.η⌉₊ : ℚ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mp_inv_eta_le s) 2
  have h3 := mul_le_mul hh h2 (by positivity) (by positivity)
  push_cast
  calc _ = 2048 * ((s.h : ℚ) * (1 / s.η) ^ 2) := by field_simp; ring
    _ ≤ 2048 * ((s.g.N : ℚ) * (⌈1 / s.η⌉₊ : ℚ) ^ 2) := by linarith
    _ = _ := by ring

theorem mp_Qh_le : (s.g.Q : ℚ) + s.h ≤ ((2 * s.g.N : ℕ) : ℚ) := by
  have := mp_h_le_N s
  have := mp_Q1_le_N s
  have : s.g.Q + s.h ≤ 2 * s.g.N := by omega
  exact_mod_cast this

theorem mp_r_le : s.r ≤ 2 * s.g.N := by
  unfold Estimator.Setup.r
  refine mp_cLog_le_of_abs_le _ _ ?_
  rw [abs_of_nonneg (by positivity)]
  exact mp_Qh_le s

theorem mp_two_pow_r_le : 2 ^ s.r ≤ 4 * s.g.N := by
  have h := mp_two_pow_cLog_le ((s.g.Q : ℚ) + s.h) (2 * s.g.N)
    (by have := mp_n1_le_N s; omega) (by rw [abs_of_nonneg (by positivity)]; exact mp_Qh_le s)
  unfold Estimator.Setup.r
  omega

theorem mp_cLog_Q1_le (hη0 : 0 < s.η) :
    cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) ≤ mp_V s.g.N ⌈1 / s.η⌉₊ := by
  refine mp_cLog_le_of_abs_le _ _ ?_
  rw [abs_of_nonneg (div_nonneg (by positivity) (blankWeight_pos s hη0).le)]
  exact mp_Q1_div_bw_le s hη0

theorem mp_cLog_psi_le : cLog (2 / s.ψ) ≤ 48 * s.L * s.J := by
  refine mp_cLog_le_of_abs_le _ _ ?_
  rw [two_div_psi_eq s, abs_of_nonneg (by positivity)]
  push_cast
  exact le_rfl

theorem mp_steps_le (hη0 : 0 < s.η) : s.stepsPerSample ≤ mp_bS s.g.N ⌈1 / s.η⌉₊ := by
  unfold Estimator.Setup.stepsPerSample
  rw [Nat.ceil_le]
  have hbw := blankWeight_pos s hη0
  have h4 : (4 : ℚ) ^ s.r ≤ 16 * (s.g.N : ℚ) ^ 2 := by
    have h' : ((2 ^ s.r : ℕ) : ℚ) ≤ ((4 * s.g.N : ℕ) : ℚ) := by exact_mod_cast mp_two_pow_r_le s
    push_cast at h'
    have e : (4 : ℚ) ^ s.r = ((2 : ℚ) ^ s.r) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    calc ((2 : ℚ) ^ s.r) ^ 2 ≤ (4 * (s.g.N : ℚ)) ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
      _ = 16 * (s.g.N : ℚ) ^ 2 := by ring
  have hA1 : 2 * (4 : ℚ) ^ s.r / s.blankWeight ≤
      2 * (16 * (s.g.N : ℚ) ^ 2) * (4096 * (s.g.N : ℚ) ^ 4 * (⌈1 / s.η⌉₊ : ℚ) ^ 2) := by
    have := mul_le_mul h4 (mp_inv_bw_le s hη0) (by positivity) (by positivity)
    calc 2 * (4 : ℚ) ^ s.r / s.blankWeight = 2 * ((4 : ℚ) ^ s.r * (1 / s.blankWeight)) := by
          ring
      _ ≤ _ := by linarith
  have hb : s.h * cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) + 2 * cLog (2 / s.ψ) ≤
      s.g.N * mp_V s.g.N ⌈1 / s.η⌉₊ +
        2 * (48 * mp_bL s.g.N ⌈1 / s.η⌉₊ * mp_bJ s.g.N ⌈1 / s.η⌉₊) := by
    have e1 := Nat.mul_le_mul (mp_h_le_N s) (mp_cLog_Q1_le s hη0)
    have e2 := mp_cLog_psi_le s
    have e3 := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 48) (mp_L_le s hη0)) (mp_J_le s hη0)
    omega
  have hbq : (s.h : ℚ) * (cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℚ) +
      2 * (cLog (2 / s.ψ) : ℚ) ≤
      ((s.g.N * mp_V s.g.N ⌈1 / s.η⌉₊ +
        2 * (48 * mp_bL s.g.N ⌈1 / s.η⌉₊ * mp_bJ s.g.N ⌈1 / s.η⌉₊) : ℕ) : ℚ) := by
    exact_mod_cast hb
  have hm := mul_le_mul hA1 hbq (by positivity) (by positivity)
  refine hm.trans (le_of_eq ?_)
  unfold mp_bS
  push_cast
  ring

theorem mp_cap_le (hη0 : 0 < s.η) : s.cap ≤ mp_bC s.g.N ⌈1 / s.η⌉₊ := by
  unfold Estimator.Setup.cap mp_bC
  have := mp_r_le s
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
    (mp_L_le s hη0)) (mp_J_le s hη0)) (mp_steps_le s hη0)) (by omega)

theorem mp_half_le (hδ0 : 0 < s.δ) : s.halfBatches ≤ 4 * s.δ.den.size := by
  unfold Estimator.Setup.halfBatches
  refine Nat.mul_le_mul_left 4 ?_
  rw [mp_cLog_le_iff_abs, abs_of_nonneg (by positivity)]
  have hnum : (1 : ℤ) ≤ s.δ.num := by have := Rat.num_pos.mpr hδ0; omega
  have h1 : 1 / s.δ ≤ s.δ.den := by
    rw [div_le_iff₀ hδ0]
    calc (1 : ℚ) ≤ s.δ.num := by exact_mod_cast hnum
      _ = s.δ.den * s.δ := by rw [mul_comm]; exact (Rat.mul_den_eq_num s.δ).symm
  have h2 : (s.δ.den : ℚ) ≤ 2 ^ s.δ.den.size := by exact_mod_cast (Nat.lt_size_self _).le
  linarith

theorem mp_tape_le (hη0 : 0 < s.η) (hδ0 : 0 < s.δ) :
    s.tapeLength ≤ (2 * (4 * s.δ.den.size) + 1) * mp_bC s.g.N ⌈1 / s.η⌉₊ := by
  unfold Estimator.Setup.tapeLength
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.mul_le_mul (by have := mp_half_le s hδ0; omega) (mp_cap_le s hη0)

end Bounds

/-! ## `N`, `⌈1/η⌉₊` and the bit length of `δ` against the size of the machine input -/

theorem mp_size_cAdj_le (d : CData) : size (cAdj d) ≤ size d := by
  unfold cAdj
  have h1 := size_prod d
  have h2 := size_prod d.1
  have h3 := size_prod d.1.1
  omega

theorem mp_size_cLists_le (d : CData) : size (cLists d) ≤ size d := by
  unfold cLists
  have h1 := size_prod d
  have h2 := size_prod d.1
  have h3 := size_prod d.1.2
  omega

theorem mp_size_cDelta_le (d : CData) : size (cDelta d) ≤ size d := by
  unfold cDelta
  have h1 := size_prod d
  have h2 := size_prod d.2
  omega

theorem mp_flatten_length_le (xs : List (List ℕ)) : xs.flatten.length ≤ size xs := by
  have key : xs.flatten.length ≤ (body xs).len := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatten_cons, List.length_append, len_body_cons]
      have := length_le_size x
      omega
  rw [size_list]
  omega

theorem mp_cQ_le_size (d : CData) : cQ d ≤ size d := by
  unfold cQ
  have hnd : (cNames d).Nodup := (mc_cNames_pairwise d).imp fun h => ne_of_lt h
  have hsub : cNames d ⊆ (cLists d).flatten := fun x hx => (mc_cNames_mem d x).mp hx
  have h1 := (hnd.subperm hsub).length_le
  have h2 := mp_flatten_length_le (cLists d)
  have h3 := mp_size_cLists_le d
  omega

theorem mp_n_le_size (s : Estimator.Setup) : s.g.n ≤ size (cdata s) := by
  have h1 := length_le_size (cAdj (cdata s))
  rw [cAdj_length] at h1
  exact h1.trans (mp_size_cAdj_le _)

theorem mp_E_le (s : Estimator.Setup) : s.g.activeEdges.card ≤ s.g.n * s.g.n := by
  have h := Finset.card_le_univ s.g.activeEdges
  simpa [Fintype.card_prod, Fintype.card_fin] using h

theorem mp_N_le_size (s : Estimator.Setup) :
    s.g.N ≤ size (cdata s) + size (cdata s) * size (cdata s) + size (cdata s) + 2 := by
  have h1 := mp_n_le_size s
  have h2 := mp_E_le s
  have h3 := mp_cQ_le_size (cdata s)
  rw [cQ_spec] at h3
  have h4 := Nat.mul_le_mul h1 h1
  unfold CountInput.N
  omega

theorem mp_D_le_size (s : Estimator.Setup) : s.δ.den.size ≤ size (cdata s) := by
  have h1 := mp_size_cDelta_le (cdata s)
  rw [cDelta_cdata, size_rat] at h1
  omega

/-! ## One budget for all loop counts -/

/-- The machine input: the parsed data and the word `Word.unary ⌈1/η⌉₊`. -/
abbrev MData := CData × Word

/-- The polynomial `mp_poly` is polynomially bounded once its arguments are. -/
theorem mp_poly_pb {I : Type*} (sz S N A D : I → ℕ) (hS : PB sz S) (hA : PB sz A)
    (hD : PB sz D) (hN : ∀ i, N i ≤ S i + S i * S i + S i + 2) :
    PB sz (fun i => mp_poly (N i) (A i) (D i)) := by
  have hN0 : PB sz (fun i => S i + S i * S i + S i + 2) := by pb
  have hN' : PB sz N := hN0.mono hN
  have hV : PB sz (fun i => mp_V (N i) (A i)) := by unfold mp_V; pb
  have hL : PB sz (fun i => mp_bL (N i) (A i)) := by unfold mp_bL; pb
  have hJ : PB sz (fun i => mp_bJ (N i) (A i)) := by unfold mp_bJ; pb
  have hSt : PB sz (fun i => mp_bS (N i) (A i)) := by unfold mp_bS; pb
  have hC : PB sz (fun i => mp_bC (N i) (A i)) := by unfold mp_bC; pb
  unfold mp_poly; pb

/-- One budget, fixed before the instance, above all loop counts of all valid setups. -/
theorem mp_exists_budget : ∃ B : Bit.Budget, ∀ s : Estimator.Setup, s.g.valid →
    unitError s.η → unitError s.δ →
    mp_poly s.g.N ⌈1 / s.η⌉₊ s.δ.den.size ≤ B.atSize (size (cdata s, Word.unary ⌈1 / s.η⌉₊)) := by
  have h := mp_poly_pb (I := {s : Estimator.Setup // s.g.valid ∧ unitError s.η ∧ unitError s.δ})
    (fun s => size (cdata s.1, Word.unary ⌈1 / s.1.η⌉₊)) (fun s => size (cdata s.1))
    (fun s => s.1.g.N) (fun s => ⌈1 / s.1.η⌉₊) (fun s => s.1.δ.den.size)
    (PB.of_le fun s => by rw [size_pair (cdata s.1)]; omega)
    (PB.of_le fun s => by rw [size_pair (cdata s.1), size_word, Word.len_unary]; omega)
    (PB.of_le fun s => by have := mp_D_le_size s.1; rw [size_pair (cdata s.1)]; omega)
    (fun s => mp_N_le_size s.1)
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun s h1 h2 h3 => hB ⟨s, h1, h2, h3⟩⟩

/-- The budget of `mp_exists_budget`. -/
def mp_budget : Bit.Budget := Classical.choose mp_exists_budget

/-- The guard: a polynomial in the size of the machine input. -/
def mp_bound (a : MData) : ℕ := mp_budget.atSize (size a)

/-- The machine inputs that come from a valid setup. -/
def mp_valid (a : MData) : Prop :=
  ∃ s : Estimator.Setup, s.g.valid ∧ unitError s.η ∧ unitError s.δ ∧
    a = (cdata s, Word.unary ⌈1 / s.η⌉₊)

theorem mp_bound_pt : PT (fun a : MData => mp_bound a) := by
  have h1 : PT (fun a : MData => size a) :=
    (PT.len (PT.unary_size PT.id)).congr fun a => Word.len_unary _
  unfold mp_bound Bit.Budget.atSize
  exact PT.mul (PT.const _) (PT.pow_const (PT.add h1 (PT.const 2)) _)

/-- A count, cut off at the guard, in unary: polynomial time on every input. -/
theorem mp_unary_guard_pt {x : MData → ℕ} (hx : PT x) :
    PT (fun a : MData => Word.unary (min (x a) (mp_bound a))) :=
  Calc.unary (PT.min hx mp_bound_pt) ⟨mp_budget, fun _ => min_le_right _ _⟩

section Valid
variable {s : Estimator.Setup} (hvalid : s.g.valid) (hη : unitError s.η) (hδ : unitError s.δ)
include hvalid hη hδ

theorem mp_poly_le_bound :
    mp_poly s.g.N ⌈1 / s.η⌉₊ s.δ.den.size ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) :=
  Classical.choose_spec mp_exists_budget s hvalid hη hδ

theorem mp_cK_le_bound : cK (cdata s) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_k_le s hη.1
  rw [cK_spec]; unfold mp_poly at h1; omega

theorem mp_cH_le_bound :
    cH (cdata s) (cFailed (cdata s)) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_h_le_N s
  rw [mp_h_spec hvalid hη.1 hη.2]; unfold mp_poly at h1; omega

theorem mp_cL_le_bound : cL (cdata s) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_L_le s hη.1
  rw [cL_spec hvalid hη.1 hη.2]; unfold mp_poly at h1; omega

theorem mp_cJ_le_bound : cJ (cdata s) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_J_le s hη.1
  rw [cJ_spec hvalid hη.1 hη.2]; unfold mp_poly at h1; omega

theorem mp_cR_le_bound : cR (cdata s) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_r_le s
  rw [cR_spec hvalid hη.1 hη.2]; unfold mp_poly at h1; omega

theorem mp_cSteps_le_bound : cSteps (cdata s) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_steps_le s hη.1
  rw [cSteps_spec hvalid hη.1 hη.2]; unfold mp_poly at h1; omega

theorem mp_cCap_le_bound : cCap (cdata s) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_cap_le s hη.1
  rw [cCap_spec hvalid hη.1 hη.2]; unfold mp_poly at h1; omega

theorem mp_cBatches_le_bound :
    2 * cHalf (cdata s) + 1 ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_half_le s hδ.1
  rw [cHalf_spec]; unfold mp_poly at h1; omega

theorem mp_cTapeLength_le_bound :
    cTapeLength (cdata s) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊) := by
  have h1 := mp_poly_le_bound hvalid hη hδ
  have h2 := mp_tape_le s hη.1 hδ.1
  rw [cTapeLength_spec hvalid hη.1 hη.2]; unfold mp_poly at h1; omega

end Valid


/-! ### The loop counts in unary -/

theorem cK_unary_pt : PT (fun a : MData => Word.unary (min (cK a.1) (mp_bound a))) :=
  mp_unary_guard_pt (mp_cK_comp (PT.fst PT.id))

theorem cH_unary_pt :
    PT (fun a : MData => Word.unary (min (cH a.1 (cFailed a.1)) (mp_bound a))) :=
  mp_unary_guard_pt (mp_hd_comp (PT.fst PT.id))

theorem cL_unary_pt : PT (fun a : MData => Word.unary (min (cL a.1) (mp_bound a))) :=
  mp_unary_guard_pt (mp_cL_comp (PT.fst PT.id))

theorem cJ_unary_pt : PT (fun a : MData => Word.unary (min (cJ a.1) (mp_bound a))) :=
  mp_unary_guard_pt (mp_cJ_comp (PT.fst PT.id))

theorem cR_unary_pt : PT (fun a : MData => Word.unary (min (cR a.1) (mp_bound a))) :=
  mp_unary_guard_pt (mp_cR_comp (PT.fst PT.id))

theorem cSteps_unary_pt : PT (fun a : MData => Word.unary (min (cSteps a.1) (mp_bound a))) :=
  mp_unary_guard_pt (mp_cSteps_comp (PT.fst PT.id))

theorem cCap_unary_pt : PT (fun a : MData => Word.unary (min (cCap a.1) (mp_bound a))) :=
  mp_unary_guard_pt (mp_cCap_comp (PT.fst PT.id))

theorem cBatches_unary_pt :
    PT (fun a : MData => Word.unary (min (2 * cHalf a.1 + 1) (mp_bound a))) :=
  mp_unary_guard_pt (PT.add (PT.mul (PT.const 2) (mp_cHalf_comp (PT.fst PT.id))) (PT.const 1))

theorem cTapeLength_unary_pt :
    PT (fun a : MData => Word.unary (min (cTapeLength a.1) (mp_bound a))) :=
  mp_unary_guard_pt (mp_cTapeLength_comp (PT.fst PT.id))

section ValidEq
variable {s : Estimator.Setup} (hvalid : s.g.valid) (hη : unitError s.η) (hδ : unitError s.δ)
include hvalid hη hδ

theorem mp_cK_unary_eq : Word.unary (min (cK (cdata s)) (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊)))
    = Word.unary s.k := by
  rw [min_eq_left (mp_cK_le_bound hvalid hη hδ), cK_spec]

theorem mp_cH_unary_eq : Word.unary (min (cH (cdata s) (cFailed (cdata s)))
    (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊))) = Word.unary s.h := by
  rw [min_eq_left (mp_cH_le_bound hvalid hη hδ), mp_h_spec hvalid hη.1 hη.2]

theorem mp_cL_unary_eq : Word.unary (min (cL (cdata s)) (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊)))
    = Word.unary s.L := by
  rw [min_eq_left (mp_cL_le_bound hvalid hη hδ), cL_spec hvalid hη.1 hη.2]

theorem mp_cJ_unary_eq : Word.unary (min (cJ (cdata s)) (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊)))
    = Word.unary s.J := by
  rw [min_eq_left (mp_cJ_le_bound hvalid hη hδ), cJ_spec hvalid hη.1 hη.2]

theorem mp_cR_unary_eq : Word.unary (min (cR (cdata s)) (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊)))
    = Word.unary s.r := by
  rw [min_eq_left (mp_cR_le_bound hvalid hη hδ), cR_spec hvalid hη.1 hη.2]

theorem mp_cSteps_unary_eq : Word.unary (min (cSteps (cdata s))
    (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊))) = Word.unary s.stepsPerSample := by
  rw [min_eq_left (mp_cSteps_le_bound hvalid hη hδ), cSteps_spec hvalid hη.1 hη.2]

theorem mp_cCap_unary_eq : Word.unary (min (cCap (cdata s))
    (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊))) = Word.unary s.cap := by
  rw [min_eq_left (mp_cCap_le_bound hvalid hη hδ), cCap_spec hvalid hη.1 hη.2]

theorem mp_cBatches_unary_eq : Word.unary (min (2 * cHalf (cdata s) + 1)
    (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊))) = Word.unary (2 * s.halfBatches + 1) := by
  rw [min_eq_left (mp_cBatches_le_bound hvalid hη hδ), cHalf_spec]

theorem mp_cTapeLength_unary_eq : Word.unary (min (cTapeLength (cdata s))
    (mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊))) = Word.unary s.tapeLength := by
  rw [min_eq_left (mp_cTapeLength_le_bound hvalid hη hδ), cTapeLength_spec hvalid hη.1 hη.2]

end ValidEq

/-! ### The same counts without guard, on the valid inputs -/

/-- On the valid inputs the guard can be dropped. -/
theorem mp_unary_valid_pt {x : CData → ℕ} (hx : PT x)
    (hle : ∀ s : Estimator.Setup, s.g.valid → unitError s.η → unitError s.δ →
      x (cdata s) ≤ mp_bound (cdata s, Word.unary ⌈1 / s.η⌉₊)) :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (x a.1.1)) := by
  have h := (mp_unary_guard_pt (x := fun a : MData => x a.1) (hx.comp (PT.fst PT.id))).comp
    (PT.subtype_val (f := fun a : {a : MData // mp_valid a} => a) PT.id)
  refine h.congr fun a => ?_
  obtain ⟨s, h1, h2, h3, ha⟩ := a.2
  show Word.unary (min (x a.1.1) (mp_bound a.1)) = Word.unary (x a.1.1)
  rw [ha]
  exact congrArg Word.unary (min_eq_left (hle s h1 h2 h3))

theorem mp_cK_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (cK a.1.1)) :=
  mp_unary_valid_pt cK_pt fun _ h1 h2 h3 => mp_cK_le_bound h1 h2 h3

theorem mp_cH_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (cH a.1.1 (cFailed a.1.1))) :=
  mp_unary_valid_pt (mp_hd_comp PT.id) fun _ h1 h2 h3 => mp_cH_le_bound h1 h2 h3

theorem mp_cL_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (cL a.1.1)) :=
  mp_unary_valid_pt cL_pt fun _ h1 h2 h3 => mp_cL_le_bound h1 h2 h3

theorem mp_cJ_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (cJ a.1.1)) :=
  mp_unary_valid_pt cJ_pt fun _ h1 h2 h3 => mp_cJ_le_bound h1 h2 h3

theorem mp_cR_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (cR a.1.1)) :=
  mp_unary_valid_pt cR_pt fun _ h1 h2 h3 => mp_cR_le_bound h1 h2 h3

theorem mp_cSteps_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (cSteps a.1.1)) :=
  mp_unary_valid_pt cSteps_pt fun _ h1 h2 h3 => mp_cSteps_le_bound h1 h2 h3

theorem mp_cCap_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (cCap a.1.1)) :=
  mp_unary_valid_pt cCap_pt fun _ h1 h2 h3 => mp_cCap_le_bound h1 h2 h3

theorem mp_cBatches_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (2 * cHalf a.1.1 + 1)) :=
  mp_unary_valid_pt (PT.add (PT.mul (PT.const 2) cHalf_pt) (PT.const 1))
    fun _ h1 h2 h3 => mp_cBatches_le_bound h1 h2 h3

theorem mp_cTapeLength_unary_valid_pt :
    PT (fun a : {a : MData // mp_valid a} => Word.unary (cTapeLength a.1.1)) :=
  mp_unary_valid_pt cTapeLength_pt fun _ h1 h2 h3 => mp_cTapeLength_le_bound h1 h2 h3

end Forest.Est
