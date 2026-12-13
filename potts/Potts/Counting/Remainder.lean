import Potts.Counting.Decompose
import Potts.Counting.Average

/-! # The remainder of the decomposition satisfies the repair hypotheses

`Rem G β η A` is the set of sites whose tiny component contains a loose site
(the complement of the all-tight tiny components). On it we take all edges of
`G` with the modified factors `β'` (`remGraph`, `remFactor`, `remList`). This
instance satisfies every hypothesis of the uniform repair bound:

* factors in `[0,1]`, nonnegative effective spares, `η (Δ + 2) ≤ 1`;
* every tiny component has a loose site (`rem_hloose`);
* every non-tiny edge at a tight site is neutral (`rem_htight`).

Hence `Z_0 ≤ Z_λ ≤ Z_0 / (1 - K_R λ)` on the remainder (`rem_partition_bounds`).
We also record that deleting edges, in particular all edges at sites pinned
blank, does not decrease effective spares (`effSpare_le_of_le`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Counting

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting edges (for instance all edges at sites pinned blank) does not
decrease effective spares. -/
theorem effSpare_le_of_le {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hle : G' ≤ G) {β : Sym2 V → ℝ} (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1) (A : V → Finset ℕ)
    (i : V) : effSpare G β A i ≤ effSpare G' β A i := by
  unfold effSpare
  have : ∑ e ∈ G'.incidenceFinset i, (1 - β e) ≤ ∑ e ∈ G.incidenceFinset i, (1 - β e) := by
    rw [sum_incidenceFinset (fun e => 1 - β e), sum_incidenceFinset (fun e => 1 - β e)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hle hw
    · intro w hw _
      have hadj : G.Adj i w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
      have := hβ1 s(i, w) (by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet])
      linarith
  linarith

section Remainder

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (η : ℝ) (A : V → Finset ℕ)

/-- The remainder: sites whose tiny component contains a loose site. -/
abbrev Rem : Type _ := {i : V // ¬ AllTight G β η A i}

instance : Fintype (Rem G β η A) := Fintype.ofFinite _

/-- The remainder graph: all edges of `G` between remainder sites. -/
def remGraph : SimpleGraph (Rem G β η A) where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.irrefl h⟩

instance : DecidableRel (remGraph G β η A).Adj := fun u v =>
  decidable_of_iff (G.Adj u.1 v.1) Iff.rfl

/-- The modified factors on the remainder. -/
def remFactor (e : Sym2 (Rem G β η A)) : ℝ := modFactor G β η A (e.map Subtype.val)

/-- The lists on the remainder. -/
def remList (u : Rem G β η A) : Finset ℕ := A u.1

variable {G β η A}

@[simp] theorem remGraph_adj {u v : Rem G β η A} : (remGraph G β η A).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

@[simp] theorem remFactor_mk (u v : Rem G β η A) :
    remFactor G β η A s(u, v) = modFactor G β η A s(u.1, v.1) := rfl

/-- All-tightness is constant on tiny components. -/
theorem allTight_iff_of_reachable {a b : V} (h : (tinyGraph G β η).Reachable a b) :
    AllTight G β η A a ↔ AllTight G β η A b :=
  ⟨fun ha j hj => ha j (h.trans hj), fun hb j hj => hb j (h.symm.trans hj)⟩

theorem rem_tiny_adj (hη1 : η ≤ 1) {u v : Rem G β η A} :
    (tinyGraph (remGraph G β η A) (remFactor G β η A) η).Adj u v ↔
      (tinyGraph G β η).Adj u.1 v.1 := by
  simp only [tinyGraph_adj, remGraph_adj, remFactor_mk, modFactor_lt_iff hη1]

theorem rem_tinyDeg (hη1 : η ≤ 1) (u : Rem G β η A) :
    tinyDeg (remGraph G β η A) (remFactor G β η A) η u = tinyDeg G β η u.1 := by
  rw [tinyDeg, tinyDeg, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (rem_tiny_adj hη1).1 hv
  · intro hw
    have hwR : ¬ AllTight G β η A w := fun h => u.2 ((allTight_iff_of_reachable hw.reachable).2 h)
    exact ⟨⟨w, hwR⟩, (rem_tiny_adj hη1).2 hw, rfl⟩

theorem rem_tight_iff (hη1 : η ≤ 1) (u : Rem G β η A) :
    Tight (remGraph G β η A) (remFactor G β η A) η (remList G β η A) u ↔ Tight G β η A u.1 := by
  unfold Tight; rw [rem_tinyDeg hη1]; rfl

theorem rem_loose_iff (hη1 : η ≤ 1) (u : Rem G β η A) :
    Loose (remGraph G β η A) (remFactor G β η A) η (remList G β η A) u ↔ Loose G β η A u.1 := by
  unfold Loose; rw [rem_tinyDeg hη1]; rfl

theorem rem_neighborFinset_map (u : Rem G β η A) :
    ((remGraph G β η A).neighborFinset u).map (Function.Embedding.subtype _) ⊆
      G.neighborFinset u.1 := by
  intro w hw
  simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact (SimpleGraph.mem_neighborFinset _ _ _).2 hv

theorem rem_degree_le (u : Rem G β η A) : (remGraph G β η A).degree u ≤ G.degree u.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map (Function.Embedding.subtype _)]
  exact card_le_card (rem_neighborFinset_map u)

theorem rem_maxDegree_le : (remGraph G β η A).maxDegree ≤ G.maxDegree :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u =>
    (rem_degree_le u).trans (G.degree_le_maxDegree u.1)

theorem rem_hβ (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    ∀ e ∈ (remGraph G β η A).edgeFinset, 0 ≤ remFactor G β η A e ∧ remFactor G β η A e ≤ 1 := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u.1 v.1 := by simpa using he
    exact modFactor_mem_Icc hβ _ (by simpa using huv)

theorem rem_effSpare (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ i, 0 ≤ effSpare G β A i) (u : Rem G β η A) :
    0 ≤ effSpare (remGraph G β η A) (remFactor G β η A) (remList G β η A) u := by
  have h0 := (hspare u.1).trans (effSpare_le_modFactor (η := η) (fun e he => (hβ e he).2) u.1)
  unfold effSpare at h0 ⊢
  rw [sum_incidenceFinset (fun e => 1 - modFactor G β η A e)] at h0
  rw [sum_incidenceFinset (fun e => 1 - remFactor G β η A e)]
  have hle : ∑ v ∈ (remGraph G β η A).neighborFinset u, (1 - remFactor G β η A s(u, v)) ≤
      ∑ w ∈ G.neighborFinset u.1, (1 - modFactor G β η A s(u.1, w)) := by
    have hmap : ∑ v ∈ (remGraph G β η A).neighborFinset u, (1 - remFactor G β η A s(u, v)) =
        ∑ w ∈ ((remGraph G β η A).neighborFinset u).map (Function.Embedding.subtype _),
          (1 - modFactor G β η A s(u.1, w)) := by
      rw [sum_map]; rfl
    rw [hmap]
    apply sum_le_sum_of_subset_of_nonneg (rem_neighborFinset_map u)
    intro w hw _
    have hadj : G.Adj u.1 w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    have := (modFactor_mem_Icc (η := η) (A := A) hβ s(u.1, w)
      (by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet])).2
    linarith
  simp only [remList]
  linarith

theorem rem_hηΔ (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1) :
    η * ((remGraph G β η A).maxDegree + 2) ≤ 1 := by
  have : ((remGraph G β η A).maxDegree : ℝ) ≤ G.maxDegree := by exact_mod_cast rem_maxDegree_le
  nlinarith [mul_le_mul_of_nonneg_left this hη.le]

/-- Tiny walks from a remainder site stay in the remainder. -/
theorem rem_reachable_of_walk (hη1 : η ≤ 1) {a b : V} (W : (tinyGraph G β η).Walk a b)
    (ha : ¬ AllTight G β η A a) :
    ∃ hb : ¬ AllTight G β η A b,
      (tinyGraph (remGraph G β η A) (remFactor G β η A) η).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction W with
  | nil => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | @cons a c b h W ih =>
    have hc : ¬ AllTight G β η A c := fun hc => ha ((allTight_iff_of_reachable h.reachable).2 hc)
    obtain ⟨hb, hreach⟩ := ih hc
    refine ⟨hb, SimpleGraph.Reachable.trans ?_ hreach⟩
    exact SimpleGraph.Adj.reachable ((rem_tiny_adj (u := ⟨a, ha⟩) (v := ⟨c, hc⟩) hη1).2 h)

theorem rem_hloose (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (u : Rem G β η A) :
    ∃ v, (tinyGraph (remGraph G β η A) (remFactor G β η A) η).Reachable u v ∧
      Loose (remGraph G β η A) (remFactor G β η A) η (remList G β η A) v := by
  have hη1 : η ≤ 1 := by nlinarith [(G.maxDegree).cast_nonneg (α := ℝ)]
  obtain ⟨j, hj, hjl⟩ :=
    exists_loose_of_not_allTight (fun e he => (hβ e he).2) hspare hη hηΔ u.2
  obtain ⟨W⟩ := hj
  obtain ⟨hjR, hreach⟩ := rem_reachable_of_walk hη1 W u.2
  exact ⟨⟨j, hjR⟩, hreach, (rem_loose_iff hη1 _).2 hjl⟩

theorem rem_htight (hη1 : η ≤ 1) :
    ∀ u v, (remGraph G β η A).Adj u v →
      Tight (remGraph G β η A) (remFactor G β η A) η (remList G β η A) u →
      η ≤ remFactor G β η A s(u, v) → remFactor G β η A s(u, v) = 1 := by
  intro u v huv hu hηuv
  rw [rem_tight_iff hη1] at hu
  rw [remFactor_mk] at hηuv ⊢
  exact modFactor_neutral hη1 huv ((tight_modFactor_iff hη1).2 hu) hηuv

theorem card_rem_le : Fintype.card (Rem G β η A) ≤ Fintype.card V :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem repairConst_mono {n n' : ℕ} (h : n ≤ n') (η : ℝ) : repairConst n η ≤ repairConst n' η := by
  unfold repairConst
  have h' : (n : ℝ) ≤ n' := by exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (sq_nonneg η)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **The repair bound on the remainder**: with blank activity `λ`,
`Z_0 ≤ Z_λ ≤ Z_0 / (1 - K_R λ)` for the remainder instance, `K_R = n_R (n_R + 1) η⁻²`. -/
theorem rem_partition_bounds {p : ℕ} (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hspare : ∀ i, 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (hK : repairConst (Fintype.card (Rem G β η A)) η * lam < 1) :
    ∑ x ∈ Fintype.piFinset (remList G β η A), pw (remGraph G β η A) (remFactor G β η A)
        (remList G β η A) x ≤
      ∑ x ∈ states (remList G β η A) p,
        weight (remGraph G β η A) (remFactor G β η A) (fun _ => lam) (remList G β η A) p x ∧
    ∑ x ∈ states (remList G β η A) p,
        weight (remGraph G β η A) (remFactor G β η A) (fun _ => lam) (remList G β η A) p x ≤
      (∑ x ∈ Fintype.piFinset (remList G β η A), pw (remGraph G β η A) (remFactor G β η A)
        (remList G β η A) x) / (1 - repairConst (Fintype.card (Rem G β η A)) η * lam) := by
  have hη1 : η ≤ 1 := by nlinarith [(G.maxDegree).cast_nonneg (α := ℝ)]
  have h1 : ∀ u : Rem G β η A, remList G β η A u ⊆ range p := fun u => hA u.1
  have h2 := rem_hβ (G := G) (η := η) (A := A) hβ
  have h3 := rem_effSpare (G := G) (η := η) hβ hspare
  have h4 := rem_hηΔ (G := G) (β := β) (A := A) hη hηΔ
  have h5 := rem_hloose (G := G) hβ hspare hη hηΔ
  have h6 := rem_htight (G := G) (β := β) (A := A) hη1
  exact weight_partition_bounds h1 h2 h3 hη h4 h5 h6 hlam hK

end Remainder

end

end Potts.Counting
