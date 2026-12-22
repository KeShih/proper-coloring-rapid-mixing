import Potts.Mixing.SiteVariance
import Potts.Mixing.Chain

/-! # Polynomial mixing of the heat bath for heterogeneous List Potts

Lists `L v ⊆ range q` (nonempty), edge factors `B e ∈ [b, 1]` with
`0 < b`, and `Σ_{e ∋ v} (1 - B e) ≤ |L v|` at every site (equality
allowed). The uniform-site heat bath for `μ ∝ pw G B L` on the list
colorings satisfies, from every start `x₀` and for `0 < ε`,
`TV(P^t(x₀, ·), μ) ≤ ε` once
`t ≥ ⌈n D ((m log(1/b) + n log q) / 2 + log(1/ε))⌉`,
`D = critD q b m ≤ e^K (m + 1)^K`, `K = 4 (q - 1) / b`.
It uses `μ_min ≥ b^m / q^n`.
-/

open Finset ColoringFiveQuarters

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The explicit step count. -/
def mixTime (n m q : ℕ) (b ε D : ℝ) : ℕ :=
  ⌈n * D * ((m * Real.log (1 / b) + n * Real.log q) / 2 + Real.log (1 / ε))⌉₊

/-- Lower bound on the smallest probability. -/
theorem normLaw_ge (G : SimpleGraph V) [DecidableRel G.Adj] {L : V → Finset ℕ}
    {B : Sym2 V → ℝ} {q : ℕ} (hL : ∀ v, L v ⊆ range q) {b : ℝ} (hb : 0 < b)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1) {x : V → ℕ}
    (hx : x ∈ Fintype.piFinset L) :
    b ^ G.edgeFinset.card / (q : ℝ) ^ Fintype.card V ≤
      normLaw (Fintype.piFinset L) (pw G B L) x := by
  have hpos : ∀ e ∈ G.edgeFinset, 0 < B e := fun e he => hb.trans_le (hB e he).1
  have hπ : ∀ y, 0 ≤ pw G B L y := pw_nonneg G (fun e he => (hpos e he).le) L
  -- the weight of `x`
  have hmono_sub : mono G x ⊆ G.edgeFinset := filter_subset _ _
  have hwx : b ^ G.edgeFinset.card ≤ pw G B L x := by
    unfold pw
    rw [if_pos hx, one_mul]
    have h1 : b ^ (mono G x).card ≤ ∏ e ∈ mono G x, B e := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => hb.le) fun e he => (hB e (hmono_sub he)).1
    refine le_trans ?_ h1
    rcases G.edgeFinset.eq_empty_or_nonempty with h0 | ⟨e, he⟩
    · have : mono G x = ∅ := subset_empty.1 (h0 ▸ hmono_sub)
      rw [this, h0]
    · have hb1 : b ≤ 1 := (hB e he).1.trans (hB e he).2
      exact pow_le_pow_of_le_one hb.le hb1 (card_le_card hmono_sub)
  -- the normalizer
  have hle1 : ∀ y, pw G B L y ≤ 1 := by
    intro y
    unfold pw
    split_ifs
    · rw [one_mul]
      exact prod_le_one (fun e he => (hpos e (mem_filter.1 he).1).le)
        (fun e he => (hB e (mem_filter.1 he).1).2)
    · rw [zero_mul]; exact zero_le_one
  have hcard : ((Fintype.piFinset L).card : ℝ) ≤ (q : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ v, ((L v).card : ℝ) ≤ ∏ _v : V, (q : ℝ) :=
          prod_le_prod (fun v _ => Nat.cast_nonneg _) fun v _ => by
            exact_mod_cast (card_le_card (hL v)).trans (card_range q).le
      _ = (q : ℝ) ^ Fintype.card V := by rw [prod_const, card_univ]
  have hZ : ∑ y ∈ Fintype.piFinset L, pw G B L y ≤ (q : ℝ) ^ Fintype.card V :=
    (sum_le_sum fun y _ => hle1 y).trans (by rw [sum_const, nsmul_eq_mul, mul_one]; exact hcard)
  have hZpos : 0 < ∑ y ∈ Fintype.piFinset L, pw G B L y :=
    lt_of_lt_of_le (pw_pos G hpos hx) (single_le_sum (fun y _ => hπ y) hx)
  unfold normLaw
  calc b ^ G.edgeFinset.card / (q : ℝ) ^ Fintype.card V
      ≤ b ^ G.edgeFinset.card / ∑ y ∈ Fintype.piFinset L, pw G B L y :=
        div_le_div_of_nonneg_left (by positivity) hZpos hZ
    _ ≤ pw G B L x / ∑ y ∈ Fintype.piFinset L, pw G B L y :=
        div_le_div_of_nonneg_right hwx hZpos.le

end

end Potts.Loc

namespace Potts

open Loc

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Main theorem: polynomial worst-start mixing for heterogeneous List Potts. -/
theorem list_potts_mixing [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q : ℕ} (hL : ∀ v, L v ⊆ range q)
    (hLne : ∀ v, (L v).Nonempty) {b : ℝ} (hb : 0 < b)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B e) ≤ (L v).card)
    {ε : ℝ} (hε : 0 < ε) {x₀ : V → ℕ} (hx₀ : x₀ ∈ Fintype.piFinset L) {t : ℕ}
    (ht : mixTime (Fintype.card V) G.edgeFinset.card q b ε
      (critD q b G.edgeFinset.card) ≤ t) :
    tvDist (Fintype.piFinset L) (heatPow L (pw G B L) t x₀)
      (normLaw (Fintype.piFinset L) (pw G B L)) ≤ ε := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hq : 0 < q := by
    obtain ⟨c, hc⟩ := hLne v₀
    exact Nat.pos_of_ne_zero fun h => by
      have := hL v₀ hc; rw [h] at this; simp at this
  have hpos : ∀ e ∈ G.edgeFinset, 0 < B e := fun e he => hb.trans_le (hB e he).1
  have hπ : ∀ x ∈ Fintype.piFinset L, 0 < pw G B L x := fun x hx => pw_pos G hpos hx
  set m := G.edgeFinset.card with hm
  set n := Fintype.card V with hn
  set D := critD q b m with hD
  have hD1 : 1 ≤ D := one_le_critD hq hb m
  have hP := site_variance G hq hL hLne hb hB hspare
  have htv := heat_tv_le hπ hD1 hP hx₀ t
  set μ₀ := normLaw (Fintype.piFinset L) (pw G B L) x₀ with hμ₀
  have hμ := normLaw_ge G hL hb hB hx₀
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hnD : 0 < (n : ℝ) * D := by positivity
  set A := ((m : ℝ) * Real.log (1 / b) + n * Real.log q) / 2 with hA
  -- the step count
  have ht' : (n : ℝ) * D * (A + Real.log (1 / ε)) ≤ t := by
    have := Nat.le_ceil ((n : ℝ) * D * (A + Real.log (1 / ε)))
    exact this.trans (by exact_mod_cast ht)
  have h3 : A + Real.log (1 / ε) ≤ t / ((n : ℝ) * D) := by
    rw [le_div_iff₀ hnD]; linarith
  -- the contraction factor
  set lam := 1 - 1 / ((n : ℝ) * D) with hlam
  have hx1 : 1 / ((n : ℝ) * D) ≤ 1 := by
    rw [div_le_one hnD]
    have : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; linarith
  have h1 : lam ^ t ≤ Real.exp (-(t / ((n : ℝ) * D))) := by
    have hle : lam ≤ Real.exp (-(1 / ((n : ℝ) * D))) := by
      have := Real.add_one_le_exp (-(1 / ((n : ℝ) * D)))
      rw [hlam]; linarith
    calc lam ^ t ≤ Real.exp (-(1 / ((n : ℝ) * D))) ^ t := pow_le_pow_left₀ hlam0 hle t
      _ = Real.exp (-(t / ((n : ℝ) * D))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  -- the smallest probability
  have h2 : Real.exp (-A) ≤ Real.sqrt μ₀ := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have he : Real.exp (-A) ^ 2 = b ^ m / (q : ℝ) ^ n := by
      rw [← Real.exp_nat_mul, hA]
      have : ((2 : ℕ) : ℝ) * -(((m : ℝ) * Real.log (1 / b) + n * Real.log q) / 2) =
          -((m : ℝ) * Real.log (1 / b)) + -(n * Real.log q) := by push_cast; ring
      rw [this, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by positivity), Real.exp_log hqpos, one_div, inv_pow, inv_inv]
      field_simp
    have := Real.sqrt_le_sqrt (he ▸ hμ : Real.exp (-A) ^ 2 ≤ μ₀)
    rwa [Real.sqrt_sq (Real.exp_pos _).le] at this
  have hsq : 0 < Real.sqrt μ₀ := (Real.exp_pos _).trans_le h2
  calc tvDist (Fintype.piFinset L) (heatPow L (pw G B L) t x₀)
        (normLaw (Fintype.piFinset L) (pw G B L))
      ≤ 1 / 2 * lam ^ t / Real.sqrt μ₀ := htv
    _ ≤ 1 / 2 * Real.exp (-(t / ((n : ℝ) * D))) / Real.exp (-A) := by
        apply div_le_div₀ (by positivity) (by linarith) (Real.exp_pos _) h2
    _ = 1 / 2 * Real.exp (A - t / ((n : ℝ) * D)) := by
        rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
    _ ≤ 1 / 2 * Real.exp (-Real.log (1 / ε)) := by
        gcongr; linarith
    _ = ε / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    _ ≤ ε := by linarith

end Potts
