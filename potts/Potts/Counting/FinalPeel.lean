import Potts.Counting.FinalSoft
import Potts.Rotor.Uncolorable

/-! # Edge peeling for hard-uncolorable components

Enumerate the edges of `H` as `e_0, …, e_{M-1}` (`edgeEnum`). For every
assignment `x` with monochromatic set `M_x`, peeling the edges in order gives
the telescoping identity

  `Π_{f ∈ M_x} γ f = Σ_j γ(e_j) Π_{i<j} (1 - γ(e_i)) · [M_x ∩ {e_i : i < j} = ∅] ·
      Π_{f ∈ M_x, f ≠ e_j, f ∉ {e_i : i < j}} γ f  +  Π_j (1 - γ(e_j)) · [M_x = ∅]`,

whose `j`-th term is `peelWeight H γ j` times the weight of `x` in the
instance `peelGraph H j = H - e_j` with factors `peelFactor H γ j` (zero, i.e.
hard, on `e_i` for `i < j`). Summing over `x` (`sum_pw_peel`):

  `Z(H, γ) = Σ_j w_j Z(H - e_j, γ^{(j)}) + Π_j (1 - γ(e_j)) · |Ω H L|`.

If `H` is hard-uncolorable the last term vanishes. If `H` is connected with
degree lists, every `H - e_j` is hard colorable (`Potts.Rotor.colorable_deleteEdges`,
COUNT.md §2), so every peeled instance is a colorable soft degree-list
instance and is estimated by `FinalSoft`. This replaces the case split of
COUNT.md §2 on `b = Σ_e γ e` (small `b`: one-defect count; large `b`: bound (6)):
no estimate depends on `b` or on the size of any rational factor.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- The edges of `H` in the order of `Finset.equivFin`. -/
def edgeEnum (j : Fin H.edgeFinset.card) : Sym2 W := (H.edgeFinset.equivFin.symm j).1

/-- The `j`-th peeled graph `H - e_j`. -/
def peelGraph (j : Fin H.edgeFinset.card) : SimpleGraph W :=
  H.deleteEdges (({edgeEnum H j} : Finset (Sym2 W)) : Set (Sym2 W))

instance instDecidableRelPeelGraph (j : Fin H.edgeFinset.card) :
    DecidableRel (peelGraph H j).Adj := fun u v =>
  decidable_of_iff (H.Adj u v ∧ s(u, v) ≠ edgeEnum H j) (by simp [peelGraph])

/-- Factors of the `j`-th peeled instance: `0` (hard) on the earlier edges. -/
def peelFactor (γ : Sym2 W → ℝ) (j : Fin H.edgeFinset.card) (e : Sym2 W) : ℝ :=
  if ∃ i, i < j ∧ edgeEnum H i = e then 0 else γ e

/-- Weight `γ(e_j) Π_{i<j} (1 - γ(e_i))` of the `j`-th peeled instance. -/
def peelWeight (γ : Sym2 W → ℝ) (j : Fin H.edgeFinset.card) : ℝ :=
  γ (edgeEnum H j) * ∏ i ∈ univ.filter (· < j), (1 - γ (edgeEnum H i))

variable {H}

/-- Proof: `Subtype.val_injective.comp (Equiv.injective _)`. (S) -/
theorem edgeEnum_injective : Function.Injective (edgeEnum H) := by
  intro a b h
  exact H.edgeFinset.equivFin.symm.injective (Subtype.ext h)

/-- Proof: `(H.edgeFinset.equivFin.symm j).2`. (S) -/
theorem edgeEnum_mem (j : Fin H.edgeFinset.card) : edgeEnum H j ∈ H.edgeFinset := by
  exact (H.edgeFinset.equivFin.symm j).2

/-- Proof: `j := H.edgeFinset.equivFin ⟨e, he⟩`. (S) -/
theorem exists_edgeEnum_eq {e : Sym2 W} (he : e ∈ H.edgeFinset) : ∃ j, edgeEnum H j = e := by
  exact ⟨H.edgeFinset.equivFin ⟨e, he⟩, by simp [edgeEnum]⟩

namespace Peel

/-- Telescoping identity on `Fin n`: expand `Π_i (c_i ? g_i : 1)`, with
`c_i ? g_i : 1 = g_i + (1 - g_i) [¬ c_i]`, by the first index `j` at which the
summand `g_j` is chosen. The `j`-th term carries `Π_{i<j} (1 - g_i)`, the
indicator that `c_i` fails for every `i < j` (the factor `0` at `i < j`), and
the factors `g_i` of the later indices with `c_i`; the last term chooses
`(1 - g_i) [¬ c_i]` everywhere. -/
theorem prod_ite_eq_peel_sum : ∀ (n : ℕ) (g : Fin n → ℝ) (c : Fin n → Prop) [DecidablePred c],
    ∏ i, (if c i then g i else 1) =
      ∑ j, g j * (∏ i, if i < j then 1 - g i else 1) *
          ∏ i, (if i ≠ j ∧ c i then (if i < j then 0 else g i) else 1) +
        (∏ i, (1 - g i)) * ∏ i, (if c i then (0 : ℝ) else 1)
  | 0, g, c, _ => by simp
  | n + 1, g, c, _ => by
    have IH := prod_ite_eq_peel_sum n (fun i => g i.succ) (fun i => c i.succ)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.not_lt_zero, Fin.succ_pos, Fin.succ_lt_succ_iff, ne_eq,
      Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, not_false_eq_true, true_and,
      not_true_eq_false, false_and, if_false, if_true, prod_const_one, mul_one, one_mul]
    by_cases h0 : c 0
    · simp [h0]
    · simp only [h0, if_false, one_mul]
      simp only [ne_eq] at IH
      have key : ∀ (k : ℝ) (a b d : Fin n → ℝ),
          ∑ j, a j * (k * b j) * d j = k * ∑ j, a j * b j * d j := fun k a b d => by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [key]
      linear_combination (1 - g 0) * IH

/-- A product over a set of edges of `H`, re-indexed by the edge enumeration. -/
theorem prod_eq_prod_edgeEnum {S : Finset (Sym2 W)} (hS : S ⊆ H.edgeFinset)
    (h : Sym2 W → ℝ) :
    ∏ f ∈ S, h f = ∏ i, if edgeEnum H i ∈ S then h (edgeEnum H i) else 1 := by
  calc ∏ f ∈ S, h f = ∏ f ∈ H.edgeFinset, if f ∈ S then h f else 1 := by
        rw [prod_ite_mem, inter_eq_right.2 hS]
    _ = ∏ i, if edgeEnum H i ∈ S then h (edgeEnum H i) else 1 := by
        refine (prod_nbij (edgeEnum H) (fun i _ => edgeEnum_mem i)
          edgeEnum_injective.injOn (fun e he => ?_) (fun _ _ => rfl)).symm
        obtain ⟨j, hj⟩ := exists_edgeEnum_eq (mem_coe.1 he)
        exact ⟨j, mem_coe.2 (mem_univ j), hj⟩

/-- Deleting `e_j` removes exactly `e_j` from the monochromatic edges. -/
theorem mono_peelGraph (j : Fin H.edgeFinset.card) (x : W → ℕ) :
    mono (peelGraph H j) x = (mono H x).erase (edgeEnum H j) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [Counting.mem_mono_mk, mem_erase, Counting.mem_mono_mk]
    simp only [peelGraph, SimpleGraph.deleteEdges_adj, coe_singleton, Set.mem_singleton_iff]
    tauto

/-- `peelFactor` at `e_i` is hard exactly for `i < j`. -/
theorem peelFactor_edgeEnum (γ : Sym2 W → ℝ) (j i : Fin H.edgeFinset.card) :
    peelFactor H γ j (edgeEnum H i) = if i < j then 0 else γ (edgeEnum H i) := by
  have hiff : (∃ k, k < j ∧ edgeEnum H k = edgeEnum H i) ↔ i < j :=
    ⟨fun ⟨k, hk, he⟩ => edgeEnum_injective he ▸ hk, fun h => ⟨i, h, rfl⟩⟩
  unfold peelFactor
  by_cases h : i < j
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (mt hiff.1 h), if_neg h]

/-- On `piFinset L`, properness is the absence of monochromatic enumerated edges. -/
theorem ite_mem_Ω_eq_prod {L : W → Finset ℕ} {x : W → ℕ} (hx : x ∈ Fintype.piFinset L) :
    (if x ∈ Ω H L then (1 : ℝ) else 0) =
      ∏ i, if edgeEnum H i ∈ mono H x then (0 : ℝ) else 1 := by
  by_cases hΩ : x ∈ Ω H L
  · rw [if_pos hΩ]
    symm
    refine prod_eq_one fun i _ => if_neg fun hm => ?_
    generalize edgeEnum H i = e at hm
    induction e using Sym2.ind with
    | _ u v =>
      rw [Counting.mem_mono_mk] at hm
      exact ((mem_Ω_iff ..).1 hΩ).2 u v hm.1 hm.2
  · have hP : ¬ ∀ u v, H.Adj u v → x u ≠ x v := fun hP => hΩ (by
      unfold Ω
      exact mem_filter.2 ⟨hx, hP⟩)
    push Not at hP
    obtain ⟨u, v, hadj, hxv⟩ := hP
    obtain ⟨j, hj⟩ := exists_edgeEnum_eq (H.mem_edgeFinset.2 ((H.mem_edgeSet).2 hadj))
    rw [if_neg hΩ]
    symm
    refine prod_eq_zero (mem_univ j) (if_pos ?_)
    rw [hj]
    exact Counting.mem_mono_mk.2 ⟨hadj, hxv⟩

end Peel

/-- **Peeling identity.**
Proof: pointwise in `x ∈ piFinset L` (outside, every `pw` is `0`), by the
telescoping `T_j = γ(e_j) P_j I_j R_j + T_{j+1}` with
`T_j = P_j · I_j · Π_{f ∈ M_x \ {e_i : i<j}} γ f`, `P_j = Π_{i<j} (1 - γ e_i)`,
`I_j = [M_x ∩ {e_i : i<j} = ∅]` (case split on `e_j ∈ M_x`); `T_0 = Π_{M_x} γ`,
`T_M = P_M [M_x = ∅]`, and `[M_x = ∅] = [x ∈ Ω H L]`. The `j`-th term is
`peelWeight H γ j · pw (peelGraph H j) (peelFactor H γ j) L x`
since `mono (H - e_j) x = (mono H x).erase (e_j)` (`SimpleGraph.deleteEdges_adj`) and
`peelFactor` vanishes exactly on `{e_i : i < j}` (`edgeEnum_injective`).
Then sum over `x` (`Finset.sum_comm`), using `Fin.sum_univ_eq_sum_range`-style
telescoping `Finset.sum_range_sub`. (M) -/
theorem sum_pw_peel (γ : Sym2 W → ℝ) (L : W → Finset ℕ) :
    ∑ x ∈ Fintype.piFinset L, pw H γ L x =
      ∑ j, peelWeight H γ j *
          ∑ x ∈ Fintype.piFinset L, pw (peelGraph H j) (peelFactor H γ j) L x +
        (∏ j, (1 - γ (edgeEnum H j))) * ((Ω H L).card : ℝ) := by
  have hΩsub : Ω H L ⊆ Fintype.piFinset L := filter_subset _ _
  have hcard : ((Ω H L).card : ℝ) =
      ∑ x ∈ Fintype.piFinset L, if x ∈ Ω H L then (1 : ℝ) else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 hΩsub, sum_const, nsmul_one]
  rw [hcard, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hpeel : ∀ j, ∏ f ∈ (mono H x).erase (edgeEnum H j), peelFactor H γ j f =
      ∏ i, if i ≠ j ∧ edgeEnum H i ∈ mono H x then
        (if i < j then 0 else γ (edgeEnum H i)) else 1 := by
    intro j
    rw [Peel.prod_eq_prod_edgeEnum ((erase_subset _ _).trans (Counting.mono_subset x))]
    refine prod_congr rfl fun i _ => ?_
    simp only [mem_erase, edgeEnum_injective.ne_iff, Peel.peelFactor_edgeEnum]
  simp only [pw, if_pos hx, one_mul, Peel.mono_peelGraph, hpeel, peelWeight, prod_filter,
    Peel.ite_mem_Ω_eq_prod hx]
  rw [Peel.prod_eq_prod_edgeEnum (Counting.mono_subset x)]
  exact Peel.prod_ite_eq_peel_sum _ (fun i => γ (edgeEnum H i))
    (fun i => edgeEnum H i ∈ mono H x)

/-- Uncolorable case. Proof: `sum_pw_peel` with `(Ω H L).card = 0`. (S) -/
theorem sum_pw_peel_of_not_nonempty (γ : Sym2 W → ℝ) (L : W → Finset ℕ)
    (hunc : ¬ (Ω H L).Nonempty) :
    ∑ x ∈ Fintype.piFinset L, pw H γ L x =
      ∑ j, peelWeight H γ j *
        ∑ x ∈ Fintype.piFinset L, pw (peelGraph H j) (peelFactor H γ j) L x := by
  rw [sum_pw_peel, Finset.not_nonempty_iff_eq_empty.1 hunc, card_empty]
  simp

/-- Proof: product of numbers in `[0,1]` (`edgeEnum_mem`). (S) -/
theorem peelWeight_nonneg {γ : Sym2 W → ℝ} (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1)
    (j : Fin H.edgeFinset.card) : 0 ≤ peelWeight H γ j := by
  unfold peelWeight
  have h := fun i => hγ _ (edgeEnum_mem (H := H) i)
  exact mul_nonneg (h j).1 (prod_nonneg fun i _ => by linarith [(h i).2])

/-- Proof: `peelGraph H j ≤ H` (`SimpleGraph.deleteEdges_le`), so its edges are
edges of `H`; `peelFactor` is `0` or `γ e`. (S) -/
theorem peelFactor_mem_Icc {γ : Sym2 W → ℝ} (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1)
    (j : Fin H.edgeFinset.card) :
    ∀ e ∈ (peelGraph H j).edgeFinset,
      0 ≤ peelFactor H γ j e ∧ peelFactor H γ j e ≤ 1 := by
  intro e he
  have hle : peelGraph H j ≤ H := SimpleGraph.deleteEdges_le _
  have heH : e ∈ H.edgeFinset := SimpleGraph.edgeFinset_mono hle he
  unfold peelFactor
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hγ e heH

/-- Proof: `SimpleGraph.degree_le_of_le` (`peelGraph H j ≤ H`). (S) -/
theorem peelGraph_degree_le {L : W → Finset ℕ} (hd : ∀ v, H.degree v ≤ (L v).card)
    (j : Fin H.edgeFinset.card) (v : W) : (peelGraph H j).degree v ≤ (L v).card := by
  exact (SimpleGraph.degree_le_of_le (show peelGraph H j ≤ H from SimpleGraph.deleteEdges_le _)).trans
    (hd v)

/-- **Every peeled graph of a connected degree-list graph is hard colorable.**
Proof: `Potts.Rotor.colorable_deleteEdges hconn hd` with `S = {e_j}`
(`singleton_subset_iff.2 (edgeEnum_mem j)`, `singleton_nonempty`), then
`Potts.Rotor.colorable_iff_nonempty`. (S) -/
theorem peelGraph_nonempty {L : W → Finset ℕ} (hconn : H.Connected)
    (hd : ∀ v, H.degree v ≤ (L v).card) (j : Fin H.edgeFinset.card) :
    (Ω (peelGraph H j) L).Nonempty := by
  have h := Potts.Rotor.colorable_deleteEdges (L := L) hconn hd (S := {edgeEnum H j})
    (singleton_subset_iff.2 (edgeEnum_mem j)) (singleton_nonempty _)
  exact (Potts.Rotor.colorable_iff_nonempty (G := peelGraph H j)).1 h

/-- Every peeled partition function is positive.
Proof: `card_Ω_le_sum_pw` (factors `≥ 0` by `peelFactor_mem_Icc`) and
`peelGraph_nonempty`. (S) -/
theorem sum_pw_peel_pos {γ : Sym2 W → ℝ} {L : W → Finset ℕ}
    (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1) (hconn : H.Connected)
    (hd : ∀ v, H.degree v ≤ (L v).card) (j : Fin H.edgeFinset.card) :
    0 < ∑ x ∈ Fintype.piFinset L, pw (peelGraph H j) (peelFactor H γ j) L x := by
  have hγ' := peelFactor_mem_Icc hγ j
  exact lt_of_lt_of_le (by exact_mod_cast (peelGraph_nonempty hconn hd j).card_pos)
    (card_Ω_le_sum_pw fun e he => (hγ' e he).1)

end

end Potts.Final
