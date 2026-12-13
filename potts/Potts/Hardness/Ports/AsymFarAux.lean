import Potts.Hardness.Ports.AsymDefs

/-! # Layer (ii), §5: counting lemmas for the separation of the marked edges

Helpers for `card_not_far_le` (`Ports/AsymFar.lean`).  A tuple `e` of `m` stubs fails
`DistinctEnds σ e ∧ FarPorts σ e` only if two distinct coordinates `u ≠ u'` carry stubs
`e u`, `e u'` that are `Close` (their edges share an endpoint, are joined by an edge, or
are joined through a common neighbour).  For a fixed stub `s` at most
`2Δ + Δ² + 2Δ³` stubs are close to `s` (bounded degree), so at most
`m² (2Δ + Δ² + 2Δ³) (nΔ)^{m-1}` tuples are bad: a fraction `O_{m,Δ}(1/n)` of all
`(nΔ)^m` tuples.  PORTS §5 ("bounded degree excludes `O_Δ(1)` edge copies").

The generic counting lemmas re-prove variants of `card_left_fiber`, `card_right_fiber`
and `card_eq_pair_le` of `Ports/Combinatorics.lean`, which cannot be imported here
(`Combinatorics` imports `AsymFar` through `Asymptotic`). -/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports.AsymFar

open Potts.Hardness.Ports

noncomputable section

/-! ### Generic counting -/

/-- If every row of a relation has at most `c` elements, at most `c |S|^{m-1}` tuples are
related at two given distinct coordinates. -/
theorem card_rel_pair_le {S : Type*} [Fintype S] (Rel : S → S → Prop) (c : ℕ)
    (hR : ∀ s, #{t | Rel s t} ≤ c) {m : ℕ} {u u' : Fin m} (huu : u ≠ u') :
    #{e : Fin m → S | Rel (e u) (e u')} ≤ c * Fintype.card S ^ (m - 1) := by
  set F' : S × ({j // j ≠ u'} → S) → ℕ := fun p => if Rel (p.2 ⟨u, huu⟩) p.1 then 1 else 0
  have hF : ∀ e : Fin m → S,
      (if Rel (e u) (e u') then 1 else 0) = F' (Equiv.funSplitAt u' S e) := fun e => rfl
  have hcard : Fintype.card ({j // j ≠ u'} → S) = Fintype.card S ^ (m - 1) := by
    rw [Fintype.card_fun]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [Finset.card_filter, Finset.sum_congr rfl (fun e _ => hF e),
    Equiv.sum_comp (Equiv.funSplitAt u' S) F', Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ r : {j // j ≠ u'} → S, ∑ s : S, F' (s, r)
      ≤ ∑ _r : {j // j ≠ u'} → S, c := Finset.sum_le_sum fun r _ => by
        simp only [F']
        rw [← Finset.card_filter]
        exact hR _
    _ = c * Fintype.card S ^ (m - 1) := by
      rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]

/-- A union over a finite index type of sets of size at most `c` has size at most
`|ι| c`. -/
theorem card_biUnion_univ_le {ι S : Type*} [Fintype ι] [DecidableEq S]
    (f : ι → Finset S) (c : ℕ) (h : ∀ i, #(f i) ≤ c) :
    #(univ.biUnion f) ≤ Fintype.card ι * c := by
  calc #(univ.biUnion f) ≤ ∑ i, #(f i) := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => h i
    _ = Fintype.card ι * c := by simp

/-! ### Stub fibers -/

variable {n Δ : ℕ}

/-- A left vertex carries at most `Δ` stubs. -/
theorem card_left_fiber_le (v : Fin n) : #{s : Fin n × Fin Δ | s.1 = v} ≤ Δ := by
  have : (univ.filter fun s : Fin n × Fin Δ => s.1 = v) = ({v} : Finset (Fin n)) ×ˢ univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [this, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul]

/-- At most `Δ` stubs are matched into a given right vertex. -/
theorem card_right_fiber_le (σ : Cfg n Δ) (w : Fin n) :
    #{s : Fin n × Fin Δ | (σ s).1 = w} ≤ Δ := by
  calc #{s : Fin n × Fin Δ | (σ s).1 = w} = #{s : Fin n × Fin Δ | s.1 = w} := by
        rw [Finset.card_filter, Finset.card_filter]
        exact Equiv.sum_comp σ (fun s => if s.1 = w then 1 else 0)
    _ ≤ Δ := card_left_fiber_le w

/-! ### The local relation -/

/-- `t` is a stub whose edge is close to the edge of `s`: same left endpoint, same right
endpoint, right endpoint of `t` adjacent to the left endpoint of `s`, left endpoint of `t`
at distance two from the left endpoint of `s`, or right endpoint of `t` at distance two
from the right endpoint of `s`.  Every failure of `DistinctEnds` or `FarPorts` between two
coordinates is of this form. -/
def Close (σ : Cfg n Δ) (s t : Fin n × Fin Δ) : Prop :=
  t.1 = s.1 ∨ (σ t).1 = (σ s).1 ∨ (∃ k : Fin Δ, (σ t).1 = (σ (s.1, k)).1) ∨
    (∃ p : Fin Δ × Fin Δ, t.1 = (σ.symm ((σ (s.1, p.1)).1, p.2)).1) ∨
    (∃ p : Fin Δ × Fin Δ, (σ t).1 = (σ ((σ.symm ((σ s).1, p.1)).1, p.2)).1)

/-- Bounded degree: at most `2Δ + Δ² + 2Δ³` stubs are close to a given stub. -/
theorem card_close_le (σ : Cfg n Δ) (s : Fin n × Fin Δ) :
    #{t | Close σ s t} ≤ Δ + Δ + Δ * Δ + Δ * Δ * Δ + Δ * Δ * Δ := by
  set S1 : Finset (Fin n × Fin Δ) := {t | t.1 = s.1}
  set S2 : Finset (Fin n × Fin Δ) := {t | (σ t).1 = (σ s).1}
  set S3 : Finset (Fin n × Fin Δ) :=
    univ.biUnion fun k : Fin Δ => {t | (σ t).1 = (σ (s.1, k)).1}
  set S4 : Finset (Fin n × Fin Δ) :=
    univ.biUnion fun p : Fin Δ × Fin Δ => {t | t.1 = (σ.symm ((σ (s.1, p.1)).1, p.2)).1}
  set S5 : Finset (Fin n × Fin Δ) :=
    univ.biUnion fun p : Fin Δ × Fin Δ =>
      {t | (σ t).1 = (σ ((σ.symm ((σ s).1, p.1)).1, p.2)).1}
  have hsub : ({t | Close σ s t} : Finset (Fin n × Fin Δ)) ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    intro t ht
    have ht' : Close σ s t := (Finset.mem_filter.1 ht).2
    unfold Close at ht'
    simp only [S1, S2, S3, S4, S5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion]
    tauto
  have h1 : #S1 ≤ Δ := card_left_fiber_le _
  have h2 : #S2 ≤ Δ := card_right_fiber_le σ _
  have h3 : #S3 ≤ Δ * Δ := by
    have := card_biUnion_univ_le _ Δ fun k : Fin Δ => card_right_fiber_le σ (σ (s.1, k)).1
    simpa using this
  have h4 : #S4 ≤ Δ * Δ * Δ := by
    have := card_biUnion_univ_le _ Δ fun p : Fin Δ × Fin Δ =>
      card_left_fiber_le (Δ := Δ) (σ.symm ((σ (s.1, p.1)).1, p.2)).1
    simpa using this
  have h5 : #S5 ≤ Δ * Δ * Δ := by
    have := card_biUnion_univ_le _ Δ fun p : Fin Δ × Fin Δ =>
      card_right_fiber_le σ (σ ((σ.symm ((σ s).1, p.1)).1, p.2)).1
    simpa using this
  have hu := (Finset.card_le_card hsub).trans <|
    (Finset.card_union_le _ _).trans <| Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right
          (Finset.card_union_le _ _) _) _) _
  omega

/-! ### Adjacency in `cfgGraph` and `cutCfg` -/

theorem adj_inl_inr {σ : Cfg n Δ} {v w : Fin n} :
    (cfgGraph σ).Adj (.inl v) (.inr w) ↔ ∃ k, (σ (v, k)).1 = w := by
  simp only [cfgGraph, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq, not_false_eq_true,
    true_and, Sum.inl.injEq, Sum.inr.injEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨s, rfl, rfl⟩; exact ⟨s.2, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨(v, k), rfl, rfl⟩

theorem not_adj_inl_inl {σ : Cfg n Δ} {v v' : Fin n} :
    ¬ (cfgGraph σ).Adj (.inl v) (.inl v') := by
  simp [cfgGraph, SimpleGraph.fromRel_adj]

theorem not_adj_inr_inr {σ : Cfg n Δ} {w w' : Fin n} :
    ¬ (cfgGraph σ).Adj (.inr w) (.inr w') := by
  simp [cfgGraph, SimpleGraph.fromRel_adj]

theorem cutCfg_adj_le {σ : Cfg n Δ} {m : ℕ} {e : Fin m → Fin n × Fin Δ}
    {a b : Fin n ⊕ Fin n} (h : (cutCfg σ e).Adj a b) : (cfgGraph σ).Adj a b := by
  unfold cutCfg Potts.Hardness.cut at h
  exact (SimpleGraph.deleteEdges_adj.1 h).1

/-- The marked edge itself is deleted in the deficient copy. -/
theorem cutCfg_not_adj_self {σ : Cfg n Δ} {m : ℕ} {e : Fin m → Fin n × Fin Δ} (u : Fin m) :
    ¬ (cutCfg σ e).Adj (.inl (portL e u)) (.inr (portR σ e u)) := by
  unfold cutCfg Potts.Hardness.cut
  rw [SimpleGraph.deleteEdges_adj]
  exact fun h => h.2 ⟨u, rfl⟩

/-! ### Reduction to the local relation -/

/-- A bad tuple has two distinct coordinates carrying close stubs. -/
theorem exists_close_of_not_good (σ : Cfg n Δ) {m : ℕ} (e : Fin m → Fin n × Fin Δ)
    (h : ¬ (DistinctEnds σ e ∧ FarPorts σ e)) : ∃ u u', u ≠ u' ∧ Close σ (e u) (e u') := by
  by_contra hne
  push Not at hne
  apply h
  refine ⟨⟨fun u u' huu => ?_, fun u u' huu => ?_⟩, ?_⟩
  · by_contra hne'; exact hne u u' hne' (Or.inl huu.symm)
  · by_contra hne'; exact hne u u' hne' (Or.inr (Or.inl huu.symm))
  rintro ⟨u, b⟩ ⟨u', b'⟩ hpp
  cases b <;> cases b' <;> simp only [Potts.Hardness.mark, Bool.false_eq_true, if_false,
    if_true] <;> refine ⟨fun hadj => ?_, fun w hw => ?_⟩
  -- (false, false): two left ports
  · exact not_adj_inl_inl (cutCfg_adj_le hadj)
  · obtain ⟨h1, h2⟩ := hw
    rcases w with v | w
    · exact not_adj_inl_inl (cutCfg_adj_le h1)
    · have huu : u ≠ u' := fun h => hpp (by rw [h])
      obtain ⟨k, hk⟩ := adj_inl_inr.1 (cutCfg_adj_le h1)
      obtain ⟨k', hk'⟩ := adj_inl_inr.1 ((cutCfg_adj_le h2).symm)
      refine hne u u' huu (Or.inr (Or.inr (Or.inr (Or.inl ⟨(k, (σ ((e u').1, k')).2), ?_⟩))))
      simp only [portL] at hk hk'
      rw [hk, ← hk', Prod.mk.eta, Equiv.symm_apply_apply]
  -- (false, true): left port of `u`, right port of `u'`
  · by_cases huu : u = u'
    · subst huu; exact cutCfg_not_adj_self u hadj
    · obtain ⟨k, hk⟩ := adj_inl_inr.1 (cutCfg_adj_le hadj)
      exact hne u u' huu (Or.inr (Or.inr (Or.inl ⟨k, hk.symm⟩)))
  · obtain ⟨h1, h2⟩ := hw
    rcases w with v | w
    · exact not_adj_inl_inl (cutCfg_adj_le h1)
    · exact not_adj_inr_inr (cutCfg_adj_le h2)
  -- (true, false): right port of `u`, left port of `u'`
  · by_cases huu : u = u'
    · subst huu; exact cutCfg_not_adj_self u hadj.symm
    · obtain ⟨k, hk⟩ := adj_inl_inr.1 (cutCfg_adj_le hadj).symm
      exact hne u' u (Ne.symm huu) (Or.inr (Or.inr (Or.inl ⟨k, hk.symm⟩)))
  · obtain ⟨h1, h2⟩ := hw
    rcases w with v | w
    · exact not_adj_inl_inl (cutCfg_adj_le h2)
    · exact not_adj_inr_inr (cutCfg_adj_le h1)
  -- (true, true): two right ports
  · exact not_adj_inr_inr (cutCfg_adj_le hadj)
  · obtain ⟨h1, h2⟩ := hw
    rcases w with v | w
    · have huu : u ≠ u' := fun h => hpp (by rw [h])
      obtain ⟨k, hk⟩ := adj_inl_inr.1 (cutCfg_adj_le h1).symm
      obtain ⟨k', hk'⟩ := adj_inl_inr.1 (cutCfg_adj_le h2)
      refine hne u u' huu (Or.inr (Or.inr (Or.inr (Or.inr ⟨((σ (v, k)).2, k'), ?_⟩))))
      simp only [portR] at hk hk'
      rw [← hk, Prod.mk.eta, Equiv.symm_apply_apply, hk']
    · exact not_adj_inr_inr (cutCfg_adj_le h1)

/-! ### The count -/

/-- The natural-number form of the separation bound, for every `n`, `Δ`, `m` and every
configuration (simple or not). -/
theorem card_not_good_le (σ : Cfg n Δ) (m : ℕ) :
    #{e : Fin m → Fin n × Fin Δ | ¬ (DistinctEnds σ e ∧ FarPorts σ e)} ≤
      m * m * ((Δ + Δ + Δ * Δ + Δ * Δ * Δ + Δ * Δ * Δ) * (n * Δ) ^ (m - 1)) := by
  set A : Fin m × Fin m → Finset (Fin m → Fin n × Fin Δ) := fun p =>
    univ.filter fun e => Close σ (e p.1) (e p.2)
  have hsub : (univ.filter fun e : Fin m → Fin n × Fin Δ => ¬ (DistinctEnds σ e ∧ FarPorts σ e))
      ⊆ (univ : Finset (Fin m)).offDiag.biUnion A := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, u', huu, hc⟩ := exists_close_of_not_good σ e he
    rw [Finset.mem_biUnion]
    exact ⟨(u, u'), by simp [huu], by simp [A, hc]⟩
  have hA : ∀ p ∈ (univ : Finset (Fin m)).offDiag,
      #(A p) ≤ (Δ + Δ + Δ * Δ + Δ * Δ * Δ + Δ * Δ * Δ) * (n * Δ) ^ (m - 1) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
    have := card_rel_pair_le (Close σ) _ (card_close_le σ) hne
    simpa [A] using this
  calc #(univ.filter fun e : Fin m → Fin n × Fin Δ => ¬ (DistinctEnds σ e ∧ FarPorts σ e))
      ≤ #((univ : Finset (Fin m)).offDiag.biUnion A) := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (univ : Finset (Fin m)).offDiag, #(A p) := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (univ : Finset (Fin m)).offDiag,
          (Δ + Δ + Δ * Δ + Δ * Δ * Δ + Δ * Δ * Δ) * (n * Δ) ^ (m - 1) := Finset.sum_le_sum hA
    _ ≤ m * m * ((Δ + Δ + Δ * Δ + Δ * Δ * Δ + Δ * Δ * Δ) * (n * Δ) ^ (m - 1)) := by
      rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end

end Potts.Hardness.Ports.AsymFar
