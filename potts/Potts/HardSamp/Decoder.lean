import Potts.Hardness.Reduction
import Potts.Freeze.Sampling

/-!
# M4s: a one-sided MaxCut test from a quarter-TV physical sampler

Vendored from the Dot handoff `potts/dot-assist-20261213.hbbAxa/DotHardness.lean (SHA-256 5f7ef941…fa69)`
(checked by Dot with Lean 4.33.1); only the `#print axioms` lines were removed.
Local additions after vendoring (no vendored statement or definition changed):
`accepts_eq_empty_of_no`, `no_never_accepts`, `gapMaxCut_to_sampler_strong`, and
corrected docstrings of `accepts` and `Decodes`.

The tables below are dyadic. Only the finitely many rows with degree at most M
are used. The random tape of a row is a uniform integer in [0,2^bits); assign
exactly the prescribed number of tickets to each phase. Each logical site
uses its own tape and reads the entire terminal array of its gadget copy.
The acceptance test uses a rational fraction of the input edge count.

External premise **(P1) Gap-MaxCut**: NP-hardness of distinguishing the
bounded-degree YES and NO promises, as documented in Hardness.Complexity.
This is not a Lean axiom. The theorem proves the probability inequalities
for every fixed gap; the computational reading additionally uses (P1) and
the informal run-time argument for copying fixed finite pieces. The port
estimate (P2) is a separate explicit hypothesis.
-/

/-! A one-sided dyadic phase selector for the sampling reduction.
Take M = 2^n. The caps floor(2 M p_s) lose at most n units in total,
so M tickets can be assigned below them. No lower bound on a rounded
weight is required. -/

namespace Potts.Hardness.Samp

private theorem dyadic_fill_caps {n : ℕ} (cap : Fin n → ℕ) (m : ℕ)
    (hc : m ≤ ∑ s, cap s) :
    ∃ w : Fin n → ℕ, (∑ s, w s) = m ∧ ∀ s, w s ≤ cap s := by
  induction m with
  | zero => exact ⟨fun _ => 0, by simp, fun _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨w, hw, hb⟩ := ih (by omega)
    have hex : ∃ i, w i < cap i := by
      by_contra h
      have hle : ∀ i, cap i ≤ w i := fun i => le_of_not_gt (fun hlt => h ⟨i, hlt⟩)
      have hsum : (∑ i, cap i) ≤ ∑ i, w i :=
        Finset.sum_le_sum (fun i _ => hle i)
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨fun j => w j + (if j = i then 1 else 0), ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hw]
    · intro j
      change w j + (if j = i then 1 else 0) ≤ cap j
      by_cases hji : j = i
      · subst j
        rw [if_pos rfl]
        exact Nat.succ_le_of_lt hi
      · rw [if_neg hji, Nat.add_zero]
        exact hb j

private theorem dyadic_n_le_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    rw [pow_succ]
    omega

/-- An n-bit dyadic law dominated coordinatewise by exp(1) times the given phase law. -/
theorem exists_dyadic_fixed {n : ℕ} (p : Fin n → ℝ) (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ (w : Fin n → ℕ), (∑ s, w s) = 2 ^ n ∧
      ∀ s, (w s : ℝ) / 2 ^ n ≤ Real.exp 1 * p s := by
  let M : ℕ := 2 ^ n
  let cap : Fin n → ℕ := fun s => ⌊(M : ℝ) * (2 * p s)⌋₊
  have hM : 0 < (M : ℝ) := by unfold M; positivity
  have hn : (n : ℝ) ≤ (M : ℝ) := by
    have : n ≤ M := dyadic_n_le_pow n
    exact_mod_cast this
  have hc : M ≤ ∑ s, cap s := by
    have hround : (∑ s, (M : ℝ) * (2 * p s)) ≤ ∑ s, ((cap s : ℝ) + 1) := by
      refine Finset.sum_le_sum fun s _ => ?_
      exact (Nat.lt_floor_add_one ((M : ℝ) * (2 * p s))).le
    rw [← Finset.mul_sum, ← Finset.mul_sum, hs, mul_one, Finset.sum_add_distrib,
      ← Nat.cast_sum] at hround
    have hone : (∑ _s : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
    rw [hone] at hround
    have h : (M : ℝ) ≤ ((∑ s, cap s : ℕ) : ℝ) := by linarith
    exact_mod_cast h
  obtain ⟨w, hw, hb⟩ := dyadic_fill_caps cap M hc
  refine ⟨w, hw, ?_⟩
  intro s
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hwc : (w s : ℝ) ≤ (cap s : ℝ) := by exact_mod_cast hb s
  have hcap : (cap s : ℝ) ≤ (M : ℝ) * (2 * p s) := by
    exact Nat.floor_le (mul_nonneg hM.le (mul_nonneg (by norm_num) (hp s).le))
  have h : (w s : ℝ) / (M : ℝ) ≤ Real.exp 1 * p s := by
    apply (div_le_iff₀ hM).2
    refine (hwc.trans hcap).trans ?_
    rw [mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo (hp s).le) hM.le
  simpa [M] using h

/-- A dyadic law dominated coordinatewise by exp(1) times the given phase law. -/
theorem exists_dyadic {n : ℕ} (p : Fin n → ℝ) (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ (r : ℕ) (w : Fin n → ℕ), (∑ s, w s) = 2 ^ r ∧
      ∀ s, (w s : ℝ) / 2 ^ r ≤ Real.exp 1 * p s := by
  obtain ⟨w, hw, hb⟩ := exists_dyadic_fixed p hp hs
  exact ⟨n, w, hw, hb⟩

end Potts.Hardness.Samp

open Finset
open scoped Classical

namespace Potts.Hardness.Samp

noncomputable section

section Kernels

variable {α β : Type*} [Fintype α] [Fintype β]

def push (p : α → ℝ) (D : α → β → ℝ) (j : β) := ∑ x, p x * D x j

theorem push_sum {p : α → ℝ} {D : α → β → ℝ}
    (hp : ∑ x, p x = 1) (hD : ∀ x, ∑ j, D x j = 1) :
    ∑ j, push p D j = 1 := by
  unfold push
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hD, mul_one, hp]

/-- A randomized finite test loses at most quarter in probability under
an input error of quarter in TV, i.e. half in unnormalized L1. -/
theorem push_tv {p μ : α → ℝ} {D : α → β → ℝ}
    (hp : ∑ x, p x = 1) (hμ : ∑ x, μ x = 1)
    (hTV : (∑ x, |p x - μ x|) / 2 ≤ 1 / 4)
    (hD₀ : ∀ x j, 0 ≤ D x j) (hD : ∀ x, ∑ j, D x j = 1) (A : Finset β) :
    (∑ j ∈ A, push p D j) ≤ (∑ j ∈ A, push μ D j) + 1 / 4 := by
  let f x := ∑ j ∈ A, D x j
  have hf (x : α) : 0 ≤ f x ∧ f x ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun j _ => hD₀ x j), ?_⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun j _ _ => hD₀ x j)).trans (hD x).le
  have aux (x : α) :
      2 * (p x * f x - μ x * f x) ≤ |p x - μ x| + (p x - μ x) := by
    rcases le_total (p x) (μ x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [mul_le_mul_of_nonneg_right h (hf x).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [mul_le_mul_of_nonneg_left (hf x).2 (sub_nonneg.mpr h)]
  have hsum := Finset.sum_le_sum (s := univ) (fun x _ => aux x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hp, hμ] at hsum
  have heq (ν : α → ℝ) : (∑ j ∈ A, push ν D j) = ∑ x, ν x * f x := by
    unfold push f
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [heq, heq]
  linarith

end Kernels

variable {q Δ M : ℕ} {B : ℝ} {P : PhaseData q}

structure TapeRow (n : ℕ) where
  counts : Fin n → ℕ
  total : (∑ s, counts s) = 2 ^ n

def TapeRow.prob {n : ℕ} (r : TapeRow n) (s : Fin n) : ℝ :=
  r.counts s / (2 : ℝ) ^ n

theorem TapeRow.nonneg {n : ℕ} (r : TapeRow n) (s : Fin n) : 0 ≤ r.prob s := by
  unfold prob; positivity

theorem TapeRow.sum_prob {n : ℕ} (r : TapeRow n) : ∑ s, r.prob s = 1 := by
  simp only [prob, ← Finset.sum_div, ← Nat.cast_sum, r.total, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

theorem TapeRow.realizable {n : ℕ} (r : TapeRow n) :
    ∃ f : Fin (2 ^ n) → Fin n, ∀ s, (hist f s : ℝ) / 2 ^ n = r.prob s := by
  obtain ⟨f, hf⟩ := exists_hist_eq r.counts _ r.total
  exact ⟨f, fun s => by rw [hf]; rfl⟩

/-- Exactly one phase weight per gadget, through Tterm (not per port).
An upper multiplicative approximation alone suffices. -/
structure Selector (P : PhaseData q) (B : ℝ) where
  table : (m : ℕ) → (Fin m → Fin q × Fin q) → TapeRow P.n
  cap : ∀ m τ s, (table m τ).prob s ≤ Real.exp 1 * (P.Tterm B m s τ / P.T B m τ)

theorem selector_exists (P : PhaseData q) (hq : 2 ≤ q) (hB : 0 ≤ B) :
    Nonempty (Selector P B) := by
  have hrow (m : ℕ) (τ : Fin m → Fin q × Fin q) : ∃ r : TapeRow P.n,
      ∀ s, r.prob s ≤ Real.exp 1 * (P.Tterm B m s τ / P.T B m τ) := by
    have hpos (s : Fin P.n) : 0 < P.Tterm B m s τ :=
      mul_pos (mul_pos (P.lam_pos s) (pow_pos (inv_pos.2 (P.c_pos hq hB s)) _))
        (Finset.prod_pos fun u _ => mul_pos (P.x_pos s _) (P.y_pos s _))
    have hT : 0 < P.T B m τ :=
      Finset.sum_pos (fun s _ => hpos s)
        (Finset.nonempty_of_sum_ne_zero (f := P.lam) (by rw [P.lam_sum]; exact one_ne_zero))
    have hsum : ∑ s, P.Tterm B m s τ / P.T B m τ = 1 := by
      rw [← Finset.sum_div]
      exact div_self hT.ne'
    obtain ⟨w, hw, hc⟩ := exists_dyadic_fixed _
      (fun s => div_pos (hpos s) hT) hsum
    exact ⟨⟨w, hw⟩, hc⟩
  choose table htable using hrow
  exact ⟨⟨table, htable⟩⟩

section Physical

variable {Λ E : Type} [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
variable (F : PortFamily q Δ B P M 1) (T : Selector P B) (ends : E → Λ × Λ)

def readRow (τ : E × Bool → Fin q × Fin q) (φ : Λ → Fin P.n) : ℝ :=
  ∏ v, (T.table (ldeg ends v) (loc ends v τ)).prob (φ v)

omit [DecidableEq E] in
theorem readRow_nonneg (τ : E × Bool → Fin q × Fin q) (φ : Λ → Fin P.n) :
    0 ≤ readRow T ends τ φ :=
  Finset.prod_nonneg fun _ _ => TapeRow.nonneg _ _

omit [DecidableEq E] in
theorem readRow_sum (τ : E × Bool → Fin q × Fin q) :
    ∑ φ : Λ → Fin P.n, readRow T ends τ φ = 1 := by
  unfold readRow
  rw [← Fintype.prod_sum (f := fun v s => (T.table (ldeg ends v) (loc ends v τ)).prob s)]
  simp only [TapeRow.sum_prob, Finset.prod_const_one]

/-- A deterministic implementation by table lookup on n-bit tapes. -/
def draw {n : ℕ} (r : TapeRow n) : Fin (2 ^ n) → Fin n :=
  Classical.choose r.realizable

theorem draw_row {n : ℕ} (r : TapeRow n) (s : Fin n) :
    r.prob s = (∑ i, if draw r i = s then (1 : ℝ) else 0) / (2 : ℝ) ^ n := by
  have h : (hist (draw r) s : ℝ) / 2 ^ n = r.prob s := Classical.choose_spec r.realizable s
  rw [← h, ← Finset.sum_filter]
  simp [hist]

omit [DecidableEq E] in
/-- Independent n-bit blocks, one per gadget, have precisely the kernel readRow. -/
theorem readRow_tapes (τ : E × Bool → Fin q × Fin q) (φ : Λ → Fin P.n) :
    readRow T ends τ φ =
      (∑ r : Λ → Fin (2 ^ P.n),
        if (∀ v, draw (T.table (ldeg ends v) (loc ends v τ)) (r v) = φ v)
        then (1 : ℝ) else 0) / (2 : ℝ) ^ (P.n * Fintype.card Λ) := by
  simp only [readRow, draw_row, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, pow_mul]
  rw [Fintype.prod_sum]
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one]

/-- The density ratio with the three factors e^N: two from the port
estimate including normalization, and one from rounding the selector. -/
def Dominated (P : PhaseData q) (B : ℝ) (ends : E → Λ × Λ)
    (ν : (Λ → Fin P.n) → ℝ) : Prop :=
  ∀ φ, ν φ ≤ Real.exp (3 * Fintype.card Λ) *
    (((∏ v, P.lam (φ v)) * Real.exp (lscore (P.A B) ends φ)) / ideal P B ends)

/-- A loss of J in score costs exp(-J); the phase law sums to one
before the score tilt. No factor counting phase configurations is needed. -/
theorem tail (ν : (Λ → Fin P.n) → ℝ) (A : Finset (Λ → Fin P.n))
    {S J l : ℝ} (hl : 0 < l)
    (hlow : l ^ Fintype.card Λ * Real.exp S ≤ ideal P B ends)
    (hν : Dominated P B ends ν)
    (hA : ∀ φ ∈ A, lscore (P.A B) ends φ ≤ S - J)
    (hJ : (3 - Real.log l) * Fintype.card Λ + 3 ≤ J) :
    (∑ φ ∈ A, ν φ) ≤ 1 / 8 := by
  have he : Real.exp (-3) ≤ 1 / 8 := by
    have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h₈ : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₈
  have hscale : Real.exp (3 * Fintype.card Λ) *
      (Real.exp (S - J) / (l ^ Fintype.card Λ * Real.exp S)) ≤ 1 / 8 := by
    rw [← Real.exp_log hl] -- only the base l occurs on this side
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith : 3 * (Fintype.card Λ : ℝ) +
      (S - J - (Fintype.card Λ * Real.log l + S)) ≤ -3)).trans he
  let a := fun φ : Λ → Fin P.n => ∏ v, P.lam (φ v)
  have ha (φ) : 0 ≤ a φ := Finset.prod_nonneg fun _ _ => (P.lam_pos _).le
  have ha₁ : ∑ φ, a φ = 1 := by
    unfold a
    rw [← Fintype.prod_sum (f := fun (_ : Λ) s => P.lam s)]
    simp only [P.lam_sum, Finset.prod_const_one]
  calc (∑ φ ∈ A, ν φ) ≤ ∑ φ ∈ A, a φ * (1 / 8) := by
        refine Finset.sum_le_sum fun φ hφ => (hν φ).trans ?_
        have h₀ := ha φ
        change Real.exp _ * (a φ * Real.exp _ / _) ≤ _
        calc _ ≤ Real.exp (3 * Fintype.card Λ) *
              (a φ * Real.exp (S - J) / (l ^ Fintype.card Λ * Real.exp S)) := by
                exact mul_le_mul_of_nonneg_left
                  (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hA φ hφ)) h₀)
                    (by positivity) hlow) (Real.exp_pos _).le
          _ = a φ * (Real.exp (3 * Fintype.card Λ) *
              (Real.exp (S - J) / (l ^ Fintype.card Λ * Real.exp S))) := by ring
          _ ≤ a φ * (1 / 8) := mul_le_mul_of_nonneg_left hscale h₀
    _ ≤ (∑ φ, a φ) * (1 / 8) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun φ _ _ => ha φ)) (by norm_num)
    _ = 1 / 8 := by rw [ha₁, one_mul]

/-- The physical law is defined on the entire cube, including assignments
of weight zero. Reading the ports is a deterministic projection. -/
def gibbs {V : Type} [Fintype V] (q : ℕ) (B : ℝ) (H : SimpleGraph V)
    (X : V → Fin q) : ℝ := weight B H X / pottsZ q B H

theorem gibbs_sum {V : Type} [Fintype V] {H : SimpleGraph V} (h : 0 < pottsZ q B H) :
    ∑ X, gibbs q B H X = 1 := by
  unfold gibbs
  rw [← Finset.sum_div, ← Contr.pottsZ_eq_sum_weight, div_self h.ne']

def decode (X : Λ × Fin F.g → Fin q) :=
  readRow T ends (Contr.portSpins F.toGadgets ends X)

omit [DecidableEq E] in
theorem decode_nonneg (X : Λ × Fin F.g → Fin q) (φ : Λ → Fin P.n) :
    0 ≤ decode F T ends X φ :=
  Finset.prod_nonneg fun _ _ => TapeRow.nonneg _ _

omit [DecidableEq E] in
theorem decode_sum (X : Λ × Fin F.g → Fin q) :
    ∑ φ, decode F T ends X φ = 1 := by
  unfold decode
  exact readRow_sum T ends _

/-- The exact contraction with one phase assignment retained. -/
theorem contract_phase (hq : 2 ≤ q) (hB : 0 ≤ B) (φ : Λ → Fin P.n) :
    (∑ τ : E × Bool → Fin q × Fin q,
      (∏ v, P.Tterm B (ldeg ends v) (φ v) (loc ends v τ)) * conn B τ) =
      (∏ v, P.lam (φ v)) * Real.exp (lscore (P.A B) ends φ) := by
  simp only [Contr.prod_Tterm, mul_assoc]
  rw [← Finset.mul_sum, Contr.sum_prod_conn B (Contr.incW P B ends φ), lscore, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [Contr.exp_A P hq hB]
  exact Contr.edge_sum B (P.c B (φ (ends ℓ).1))⁻¹ (P.c B (φ (ends ℓ).2))⁻¹
    (P.x (φ (ends ℓ).1)) (P.y (φ (ends ℓ).1))
    (P.x (φ (ends ℓ).2)) (P.y (φ (ends ℓ).2))

/-- The physical contraction with the decoder row inserted. -/
theorem contract_read (hdeg : ∀ v, ldeg ends v ≤ M) (φ : Λ → Fin P.n) :
    (∑ X, weight B (F.phys ends) X * decode F T ends X φ) =
      ∑ τ : E × Bool → Fin q × Fin q,
        (∏ v, (termW B (F.toGadgets.gadget (ldeg ends v))
          (F.L (ldeg ends v)) (F.R (ldeg ends v)) (loc ends v τ) *
          (T.table (ldeg ends v) (loc ends v τ)).prob (φ v))) * conn B τ := by
  simp only [Finset.prod_mul_distrib, Contr.prod_termW F.toGadgets ends B,
    Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Contr.sum_univ_congr fun X => ?_
  rw [F.toGadgets.weight_phys hdeg, Contr.conn_portSpins]
  unfold decode readRow
  ring

/-- One local table costs at most e for the port and e for rounding.
We never divide by conn, which can vanish at zero temperature. -/
theorem local_cap (hq : 2 ≤ q) (hB : 0 ≤ B) (m : ℕ) (hm : m ≤ M)
    (τ : Fin m → Fin q × Fin q) (s : Fin P.n) :
    let w := termW B (F.toGadgets.gadget m) (F.L m) (F.R m) τ * (T.table m τ).prob s
    0 ≤ w ∧ w ≤ (Real.exp 2 * pottsZ q B F.G) * P.Tterm B m s τ := by
  have hZ := F.pottsZ_G_pos hq hB
  have hT := PortFamily.T_pos (P := P) hq hB m τ
  have hw := F.estimate m hm τ
  have hw₀ := (le_div_iff₀ hZ).mp hw.1
  have hw₁ := (div_le_iff₀ hZ).mp hw.2
  refine ⟨mul_nonneg ((by positivity : 0 ≤ Real.exp (-1) * P.T B m τ * pottsZ q B F.G).trans hw₀)
    (TapeRow.nonneg _ _), ?_⟩
  refine (mul_le_mul hw₁ (T.cap m τ s) (TapeRow.nonneg _ _) (by positivity)).trans_eq ?_
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  field_simp

theorem joint_cap (hq : 2 ≤ q) (hB : 0 ≤ B) (hdeg : ∀ v, ldeg ends v ≤ M)
    (φ : Λ → Fin P.n) :
    (∑ X, weight B (F.phys ends) X * decode F T ends X φ) ≤
      (Real.exp 2 * pottsZ q B F.G) ^ Fintype.card Λ *
        ((∏ v, P.lam (φ v)) * Real.exp (lscore (P.A B) ends φ)) := by
  rw [contract_read F T ends hdeg, ← contract_phase ends hq hB φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (conn_nonneg hB τ)
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod
    (fun v _ => (local_cap F T hq hB _ (hdeg v) (loc ends v τ) (φ v)).1)
    (fun v _ => (local_cap F T hq hB _ (hdeg v) (loc ends v τ) (φ v)).2)

theorem density (hq : 2 ≤ q) (hB : 0 ≤ B) (hdeg : ∀ v, ldeg ends v ≤ M)
    (hI : 0 < ideal P B ends) :
    0 < pottsZ q B (F.phys ends) ∧
      Dominated P B ends (push (gibbs q B (F.phys ends)) (decode F T ends)) := by
  have hZ := F.pottsZ_G_pos hq hB
  have hz := (F.pottsZ_phys_bounds hq hB hdeg).1
  have hpos := lt_of_lt_of_le (by positivity) hz
  refine ⟨hpos, fun φ => ?_⟩
  have hnorm : ideal P B ends ≤
      (Real.exp (Fintype.card Λ) / pottsZ q B F.G ^ Fintype.card Λ) *
        pottsZ q B (F.phys ends) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hz
      (show 0 ≤ Real.exp (Fintype.card Λ) / pottsZ q B F.G ^ Fintype.card Λ by positivity))
    rw [one_mul, Real.exp_neg]
    field_simp
  have hs : Real.exp (Fintype.card Λ) / pottsZ q B F.G ^ Fintype.card Λ *
      (Real.exp 2 * pottsZ q B F.G) ^ Fintype.card Λ =
      Real.exp (3 * Fintype.card Λ) := by
    rw [mul_pow, ← Real.exp_nat_mul,
      show 3 * (Fintype.card Λ : ℝ) = Fintype.card Λ + Fintype.card Λ * (2 : ℝ) by ring,
      Real.exp_add]
    field_simp
  have hx : 0 ≤ (∏ v, P.lam (φ v)) * Real.exp (lscore (P.A B) ends φ) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => (P.lam_pos _).le) (Real.exp_pos _).le
  have hu : 0 ≤ (Real.exp 2 * pottsZ q B F.G) ^ Fintype.card Λ := by positivity
  have ha := Potts.Freeze.normalize_event_domination _ _ _ _ _ _
    hI hpos hx hu (joint_cap F T ends hq hB hdeg φ) hnorm
  rw [hs] at ha
  unfold push gibbs
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  exact ha

end Physical

section Decoder

variable {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W)
variable {z n : ℕ}

/-- The accepting decoder outputs at threshold `a`: the phase assignments `φ` whose
induced cut `cutOf D φ`, evaluated on the input graph `D`, has size strictly larger
than `a * #D.edgeFinset`. This is a set of outputs only; no law or sampler enters.
Because `cutSize ≤ maxCut`, the set is empty whenever `maxCut D ≤ a' * #D.edgeFinset`
for some `a' < a` (`accepts_eq_empty_of_no`). -/
def accepts (a : ℚ) : Finset (LVert D z → Fin n) :=
  univ.filter fun φ => (a : ℝ) * #D.edgeFinset < cutSize D (cutOf D φ)

/-- The ideal score is bad if the cut loses η times the input edge count. -/
def bad (η : ℝ) : Finset (LVert D z → Fin n) :=
  univ.filter fun φ => (cutSize D (cutOf D φ) : ℝ) ≤ maxCut D - η * #D.edgeFinset

theorem one_sided {α : Type} [Fintype α] {p μ : α → ℝ} {K : α → (LVert D z → Fin n) → ℝ}
    {a b : ℝ} {c : ℚ} (hac : a < (c : ℝ))
    (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (hμ : ∑ x, μ x = 1)
    (hTV : (∑ x, |p x - μ x|) / 2 ≤ 1 / 4)
    (hK₀ : ∀ x j, 0 ≤ K x j) (hK : ∀ x, ∑ j, K x j = 1)
    (htail : (∑ j ∈ bad D (b - (c : ℝ)), push μ K j) ≤ 1 / 8) :
    (b * #D.edgeFinset ≤ maxCut D →
      5 / 8 ≤ ∑ j ∈ accepts D c, push p K j) ∧
    ((maxCut D : ℝ) ≤ a * #D.edgeFinset →
      (∑ j ∈ accepts D c, push p K j) = 0) := by
  constructor
  · intro hy
    have hsub : (accepts D (z := z) (n := n) c)ᶜ ⊆ bad D (b - (c : ℝ)) := by
      intro j hj
      simp only [accepts, mem_compl, mem_filter, mem_univ, true_and, not_lt] at hj
      simp only [bad, mem_filter, mem_univ, true_and]
      linarith
    have ht := push_tv hp hμ hTV hK₀ hK (bad D (b - (c : ℝ)))
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := push p K) hsub
      (fun j _ _ => Finset.sum_nonneg (fun x _ => mul_nonneg (hp₀ x) (hK₀ x j)))
    have hall := Finset.sum_add_sum_compl (accepts D c) (push p K)
    rw [push_sum hp hK] at hall
    linarith
  · intro hno
    refine Finset.sum_eq_zero fun j hj => ?_
    have hc := (mem_filter.mp hj).2
    have hle : (cutSize D (cutOf D j) : ℝ) ≤ maxCut D := by
      exact_mod_cast cutSize_le_maxCut D (cutOf D j)
    have hmc := mul_le_mul_of_nonneg_right hac.le
      (Nat.cast_nonneg (α := ℝ) #D.edgeFinset)
    exact (not_lt.mpr ((hle.trans hno).trans hmc) hc).elim

/-- NO side, with no probabilistic hypothesis: if `maxCut D ≤ a * #D.edgeFinset` and
`a < c`, then no decoder output is accepted at threshold `c`. -/
theorem accepts_eq_empty_of_no {a : ℝ} {c : ℚ} (hac : a < (c : ℝ))
    (hno : (maxCut D : ℝ) ≤ a * #D.edgeFinset) :
    accepts D (z := z) (n := n) c = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun j _ hc => ?_
  have hle : (cutSize D (cutOf D j) : ℝ) ≤ maxCut D := by
    exact_mod_cast cutSize_le_maxCut D (cutOf D j)
  have hmc := mul_le_mul_of_nonneg_right hac.le
    (Nat.cast_nonneg (α := ℝ) #D.edgeFinset)
  exact not_lt.mpr ((hle.trans hno).trans hmc) hc

/-- NO side for an arbitrary input law: for every function `p` (in particular every
nonnegative one, with no normalization and no TV condition) and every kernel `K`, the
accept mass `∑ j ∈ accepts D c, push p K j` is `0` when `maxCut D ≤ a * #D.edgeFinset`
and `a < c`. -/
theorem no_never_accepts {α : Type} [Fintype α] {a : ℝ} {c : ℚ} (hac : a < (c : ℝ))
    (hno : (maxCut D : ℝ) ≤ a * #D.edgeFinset)
    (p : α → ℝ) {K : α → (LVert D z → Fin n) → ℝ} :
    (∑ j ∈ accepts D c, push p K j) = 0 := by
  rw [accepts_eq_empty_of_no D hac hno, Finset.sum_empty]

end Decoder

/-- Changing the finite enumeration of a configuration cube does not
change any output event probability. In applications the two canonical
decidable equality instances on a product need not be definitionally equal. -/
theorem reindex_event {α β : Type} {i j : Fintype α}
    {p : α → ℝ} {K : α → β → ℝ} {A : Finset β} {r : ℝ}
    (h : (∑ x ∈ A, @push α β i p K x) ≤ r) :
    (∑ x ∈ A, @push α β j p K x) ≤ r := by
  obtain rfl : i = j := Subsingleton.elim _ _
  exact h

section Conclusion

variable {W : Type} [Fintype W] [LinearOrder W]

def physicalDecoder (R : ReductionData q Δ B) (T : Selector R.P B) (D : SimpleGraph W) :=
  decode R.F T (lends D R.z' R.k R.w₁ R.w₂ R.w₃)

/-- The decoder specification for one input `D`, with `K` the physical decoder and `μ`
the Gibbs law of `R.graph D`: the partition function is positive; the `μ`-mass of the
decoder outputs in `bad D (b - c)` is at most `1/8`; and for every law `p` (nonnegative,
summing to one) within TV distance `1/4` of `μ`, the accept mass of `p` at threshold `c`
is at least `5/8` on a YES instance (`b * #D.edgeFinset ≤ maxCut D`) and is `0` on a NO
instance (`maxCut D ≤ a * #D.edgeFinset`). Both clauses are stated only under the TV
hypothesis. The NO clause in fact holds for every `p` with no TV or normalization
condition once `a < c` (`no_never_accepts`); `gapMaxCut_to_sampler_strong` records
that unconditional form. -/
def Decodes (R : ReductionData q Δ B) (T : Selector R.P B) (a b : ℝ)
    (c : ℚ) (D : SimpleGraph W) : Prop :=
  let K := physicalDecoder R T D
  let μ := gibbs q B (R.graph D)
  0 < pottsZ q B (R.graph D) ∧
    (∑ φ ∈ bad D (b - (c : ℝ)), push μ K φ) ≤ 1 / 8 ∧
    (∀ p, (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
      (∑ x, |p x - μ x|) / 2 ≤ 1 / 4 →
      (b * #D.edgeFinset ≤ maxCut D →
        5 / 8 ≤ ∑ j ∈ accepts D c, push p K j) ∧
      ((maxCut D : ℝ) ≤ a * #D.edgeFinset →
        (∑ j ∈ accepts D c, push p K j) = 0))

set_option maxHeartbeats 1200000 in
theorem decodes_of_score (R : ReductionData q Δ B) (T : Selector R.P B)
    {a b : ℝ} {c : ℚ} (hac : a < (c : ℝ)) (D : SimpleGraph W)
    (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hd : ∀ v, ldeg (lends D R.z' R.k R.w₁ R.w₂ R.w₃) v ≤ R.M)
    {l S J : ℝ} (hl : 0 < l) (hl' : ∀ s, l ≤ R.P.lam s)
    (hJ : (3 - Real.log l) * Fintype.card (LVert D R.z') + 3 ≤ J)
    (hscore : ∀ φ ∈ bad D (b - (c : ℝ)),
      lscore (R.P.A B) (lends D R.z' R.k R.w₁ R.w₂ R.w₃) φ ≤ S - J)
    (hmax : ∀ φ, lscore (R.P.A B) (lends D R.z' R.k R.w₁ R.w₂ R.w₃) φ ≤ S)
    (hatt : ∃ φ, lscore (R.P.A B) (lends D R.z' R.k R.w₁ R.w₂ R.w₃) φ = S) :
    Decodes R T a b c D := by
  let e := lends D R.z' R.k R.w₁ R.w₂ R.w₃
  have hi := (ideal_bounds R.P hq hB e hmax hatt hl.le hl').1
  have hI := lt_of_lt_of_le (mul_pos (pow_pos hl _) (Real.exp_pos _)) hi
  obtain ⟨hz, hν⟩ := density R.F T e hq hB hd hI
  have ht := tail e _ (bad D (b - (c : ℝ))) hl hi hν hscore hJ
  refine ⟨hz, reindex_event ht, fun p hp₀ hp htv => ?_⟩
  exact one_sided D (K := decode R.F T e) (b := b) hac hp₀ hp (gibbs_sum hz) htv
    (decode_nonneg R.F T e) (decode_sum R.F T e) (reindex_event ht)

/-- Amplify once, before requesting the finite gadgets. -/
theorem amplification (C γ η l : ℝ) (hγ : 0 < γ) (hη : 0 < η) (hl : l ≤ 1) (hl₀ : 0 < l) :
    ∃ k : ℕ, ∀ N m : ℕ, 0 < m → (N : ℝ) ≤ C * m →
      (3 - Real.log l) * N + 3 ≤ k * γ * η * m := by
  let E := 3 - Real.log l
  have he : 0 ≤ E := by unfold E; linarith [Real.log_nonpos hl₀.le hl]
  have hγ' := mul_pos hγ hη
  refine ⟨⌈(E * C + 3) / (γ * η)⌉₊, fun N m hm hN => ?_⟩
  have hce := (div_le_iff₀ hγ').mp (Nat.le_ceil ((E * C + 3) / (γ * η)))
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc E * (N : ℝ) + 3 ≤ E * (C * m) + 3 * m := by
          linarith [mul_le_mul_of_nonneg_left hN he]
    _ = (E * C + 3) * m := by ring
    _ ≤ _ := by
      rw [mul_assoc (↑⌈(E * C + 3) / (γ * η)⌉₊ : ℝ) γ η]
      exact mul_le_mul_of_nonneg_right hce (Nat.cast_nonneg m)

/-- M4s. Given (P2), a *single fixed* reduction, dyadic selector and rational
test work for every graph in the input family. The returned logical degree
bound also feeds the proper-three-coloring construction. -/
theorem gapMaxCut_to_sampler (hP2 : PortEstimate q Δ B)
    (hq : 2 ≤ q) (hB : 0 ≤ B) (hB₁ : B < 1) (d₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (R : ReductionData q Δ B) (T : Selector R.P B) (c : ℚ),
      a < c ∧ (c : ℝ) < b ∧
      ∀ {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W),
        (∀ w, D.degree w ≤ d₀) → (∀ w, 0 < D.degree w) → 0 < #D.edgeFinset →
        (∀ v, ldeg (lends D R.z' R.k R.w₁ R.w₂ R.w₃) v ≤ R.M) ∧
        (R.graph D).CliqueFree 3 ∧ (R.graph D).IsRegularOfDegree Δ ∧
        Fintype.card (LVert D R.z' × Fin R.F.g) ≤ ((R.z' + 4) * R.F.g) * #D.edgeFinset ∧
        Decodes R T a b c D := by
  obtain ⟨P, hP⟩ := hP2
  obtain ⟨T⟩ := selector_exists P hq hB
  obtain ⟨c, hac, hcb⟩ := exists_rat_btwn hab
  have hnemp : (univ : Finset (Fin P.n)).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := P.lam) (by rw [P.lam_sum]; exact one_ne_zero)
  obtain ⟨s, -, hmin⟩ := Finset.exists_min_image univ P.lam hnemp
  have hn : 0 < P.n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have hl : P.lam s ≤ 1 := by
    rw [← P.lam_sum]
    exact single_le_sum (fun i _ => (P.lam_pos i).le) (mem_univ s)
  obtain ⟨z, w₁, w₂, w₃, L, γ, s₀, t₀, c₀, hγ, -, hup, h₁, h₂, h₃, h₄⟩ :=
    edge_gadget (P.A B) (P.A_symm B) (fun d hd hd0 => P.qf_A_neg hq hB hB₁ d hd hd0)
      P.actPerm (fun π i j => by simp [PhaseData.actPerm, P.A_act])
      (fun i => by
        obtain ⟨π, hπ⟩ := P.exists_act_ne i
        exact ⟨π, by simpa [PhaseData.actPerm] using hπ⟩) hn
  obtain ⟨k, hk⟩ := amplification ((z : ℝ) + 4) γ (b - c) (P.lam s) hγ
    (sub_pos.mpr hcb) hl (P.lam_pos s)
  let M := 2 * (d₀ + 1) * Fintype.card (Kind z w₁ w₂ w₃) * k
  obtain ⟨F⟩ := hP M 1 one_pos
  let R : ReductionData q Δ B := ⟨P, M, F, z, k, w₁, w₂, w₃⟩
  refine ⟨R, T, c, hac, hcb, ?_⟩
  intro W _ _ D hd hi hm
  have hdeg := ldeg_lends_le D hd z k w₁ w₂ w₃
  have hN : Fintype.card (LVert D z) ≤ (z + 4) * #D.edgeFinset := by
    rw [card_LVert]
    nlinarith [card_le_two_mul_edges D hi]
  refine ⟨hdeg, F.toGadgets.phys_cliqueFree hdeg, F.toGadgets.phys_regular hdeg, ?_, ?_⟩
  · change Fintype.card (LVert D z × Fin F.g) ≤ (z + 4) * F.g * #D.edgeFinset
    rw [Fintype.card_prod, Fintype.card_fin, mul_right_comm (z + 4)]
    exact Nat.mul_le_mul_right _ hN
  obtain ⟨hcut, hmax, hatt⟩ := lscore_lends_bounds D (P.A B) (k := k) hγ hup h₁ h₂ h₃ h₄
  have hbudget := hk (Fintype.card (LVert D z)) _ hm (by exact_mod_cast hN)
  refine decodes_of_score R T hac D hq hB hdeg (P.lam_pos s)
    (fun i => hmin i (mem_univ i)) hbudget ?_ hmax hatt
  intro φ hφ
  have hloss := (mem_filter.mp hφ).2
  refine (hcut φ).trans ?_
  have he := mul_le_mul_of_nonneg_left hloss
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hγ.le)
  linarith only [he]

/-- M4s with the unconditional NO clause: `gapMaxCut_to_sampler`, plus, for every input
graph `D` in the family, the accept mass of every function `p` on the configuration cube
(no TV, normalization or nonnegativity condition) is `0` on a NO instance. -/
theorem gapMaxCut_to_sampler_strong (hP2 : PortEstimate q Δ B)
    (hq : 2 ≤ q) (hB : 0 ≤ B) (hB₁ : B < 1) (d₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (R : ReductionData q Δ B) (T : Selector R.P B) (c : ℚ),
      a < c ∧ (c : ℝ) < b ∧
      ∀ {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W),
        (∀ w, D.degree w ≤ d₀) → (∀ w, 0 < D.degree w) → 0 < #D.edgeFinset →
        (∀ v, ldeg (lends D R.z' R.k R.w₁ R.w₂ R.w₃) v ≤ R.M) ∧
        (R.graph D).CliqueFree 3 ∧ (R.graph D).IsRegularOfDegree Δ ∧
        Fintype.card (LVert D R.z' × Fin R.F.g) ≤ ((R.z' + 4) * R.F.g) * #D.edgeFinset ∧
        Decodes R T a b c D ∧
        ((maxCut D : ℝ) ≤ a * #D.edgeFinset →
          ∀ p : (LVert D R.z' × Fin R.F.g → Fin q) → ℝ,
            (∑ j ∈ accepts D c, push p (physicalDecoder R T D) j) = 0) := by
  obtain ⟨R, T, c, hac, hcb, h⟩ := gapMaxCut_to_sampler hP2 hq hB hB₁ d₀ hab
  refine ⟨R, T, c, hac, hcb, ?_⟩
  intro W _ _ D hd hi hm
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h D hd hi hm
  exact ⟨h₁, h₂, h₃, h₄, h₅, fun hno p => no_never_accepts D hac hno p⟩

end Conclusion

end
end Potts.Hardness.Samp


