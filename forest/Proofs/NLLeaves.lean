import Proofs.NLCore
import WeightedPins

/-! Proposition 7.2 for positive factors and positive activities. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset ColoringFiveQuarters Potts Potts.EdgeProj Rising.Fields

namespace NL
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {L : V → Finset ℕ} {q : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} {t : ι → ℝ}
  {u : ι → (V → ℕ) → ℝ} {J : Finset ι} {W : (V → ℕ) → ℝ} {h : V → ℕ → ℝ}

variable (G β L h) in
/-- Effective spare. -/
def room' (i : V) : ℝ := ∑ a ∈ L i, h i a - ∑ e ∈ G.incidenceFinset i, (1 - β e)

theorem back_extend (x : V → ℕ) : Warm.readBack L (extend L x) = x := rfl

theorem spread_leaves (f : (V → ℕ) → ℝ) :
    spread (Fintype.piFinset (lists L)) (pw (graph G L) (Warm.factor L β h) (lists L))
      (fun y => f (Warm.readBack L y)) =
    spread (Fintype.piFinset L) (Warm.weight G β h) f := by
  unfold spread
  rw [Warm.sum_ext G L β h (fun y => f (Warm.readBack L y) ^ 2),
    Warm.sum_ext G L β h (fun y => f (Warm.readBack L y))]
  have := Warm.sum_ext G L β h (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  rfl

theorem weighted (hL : ∀ v, L v ⊆ range q) (hne : ∀ v, (L v).Nonempty)
    (hβ : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ c ∈ L i, 0 < h i c ∧ h i c ≤ 1)
    (hs : ∀ i, 2 ≤ (L i).card → 0 < room' G β L h i)
    (hS : ∀ j, ∀ i ∈ S j, 2 ≤ (L i).card)
    (ht : ∀ j, 0 < t j) (cap : ∀ i, 2 ≤ (L i).card → ∑ j with i ∈ S j, t j ≤ room' G β L h i)
    (hu : ∀ j, LocalTo (S j) (u j)) (hJ : ∀ j ∈ J, (S j).card = 1)
    (hW : ∀ y z, |W y - W z| ≤ ∑ j ∈ J, |u j y - u j z|) :
    spread (Fintype.piFinset L) (Warm.weight G β h) (fun y => W y + ∑ j ∈ univ \ J, u j y) ≤
      ∑ j, price L (S j) h / t j * spread (Fintype.piFinset L) (Warm.weight G β h) (u j) := by
  let S' : ι → Finset (Site L) := fun j => (S j).map Function.Embedding.inl
  let h' : Site L → ℕ → ℝ := Sum.elim h fun _ _ => 1
  let w : Site L → ℝ := Sum.elim (fun i => if 2 ≤ (L i).card then room' G β L h i else 1) fun _ => 1
  have hprice : ∀ j, price (lists L) (S' j) h' = price L (S j) h := by
    intro j
    have hp : pal (lists L) (S' j) = pal L (S j) := by
      ext c
      simp [pal, S', lists]
    unfold price
    rw [hp]
    simp only [S', card_map, sum_map]
    rfl
  have hsp : ∀ i, effSpare (graph G L) (Warm.factor L β h) (lists L) (.inl i) = room' G β L h i := by
    intro i
    unfold effSpare
    rw [Warm.incident, room']
    change ((L i).card : ℝ) - _ = _
    ring
  have hf := Warm.factor_bounds G L β h hβ hh
  have hne' : (Fintype.piFinset (lists L)).Nonempty := by
    refine Fintype.piFinset_nonempty.mpr ?_
    rintro (i | z)
    · exact hne i
    · exact singleton_nonempty _
  have key := core (G := graph G L) (β := Warm.factor L β h) (A := lists L) (q := q)
    (w := w) (S := S') (t := t) (u := fun j y => u j (Warm.readBack L y)) (J := J)
    (W := fun y => W (Warm.readBack L y)) (h := h') ?_ hf ?_ ?_ ht ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e : ∀ f, spread (Fintype.piFinset (lists L))
        (pw (graph G L) (Warm.factor L β h) (lists L)) (fun y => f (Warm.readBack L y)) =
        spread (Fintype.piFinset L) (Warm.weight G β h) f := spread_leaves
    rw [e (fun y => W y + ∑ j ∈ univ \ J, u j y)] at key
    refine key.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [hprice, e]
  · rintro (i | z)
    · exact hL i
    · exact singleton_subset_iff.mpr (hL _ z.2.property)
  · rintro (i | z)
    · simp only [w, Sum.elim_inl]
      split_ifs with hi
      · exact hs i hi
      · exact one_pos
    · exact one_pos
  · rintro (i | z) hi
    · rw [hsp]
      simp only [w, Sum.elim_inl]
      exact le_of_eq (if_pos hi)
    · change 2 ≤ ({z.2.val} : Finset ℕ).card at hi
      rw [card_singleton] at hi
      omega
  · rintro (i | z)
    · have e : (univ.filter fun j => (Sum.inl i : Site L) ∈ S' j) = univ.filter fun j => i ∈ S j :=
        filter_congr fun j _ => by simp [S']
      rw [e]
      simp only [w, Sum.elim_inl]
      split_ifs with hi
      · exact cap i hi
      · rw [filter_eq_empty_iff.mpr fun j _ hj => hi (hS j i hj), sum_empty]
        exact zero_le_one
    · have e : (univ.filter fun j => (Sum.inr z : Site L) ∈ S' j) = ∅ :=
        filter_eq_empty_iff.mpr fun j _ => by simp [S']
      rw [e, sum_empty]
      exact zero_le_one
  · intro j y z hyz
    refine hu j _ _ fun i hi => hyz (.inl i) ?_
    exact mem_map_of_mem _ hi
  · intro j hj
    simp only [S', card_map]
    exact hJ j hj
  · intro y z
    exact hW _ _
  · intro j i hi c hc
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
    exact hh k c hc
  · intro j i hi c hc
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
    exact ⟨.inr ⟨k, ⟨c, hc⟩⟩, rfl, rfl, rfl⟩
  · exact sum_pos (fun x hx => pw_pos _ _ _ (fun e he => (hf e he).1) hx) hne'

end
end NL
