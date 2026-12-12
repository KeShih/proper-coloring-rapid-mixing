import Endpoint.DoubleJoined

/-! # Pair components avoiding the deleted vertex -/

open Finset ColoringFiveQuarters

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V} {v : V}
  {L : V → Finset ℕ} {J : {i : V // i ≠ v} → Finset ℕ}
  {s : V → ℕ} {u : {i : V // i ≠ v} → ℕ} {p : Finset ℕ}

local notation "Y" => {i : V // i ≠ v}

/-- Agreement off the center, with the smaller list blocking exactly those
directions incident to a center in the pair. A parallel edge freezes such
a direction in the original graph. -/
structure Passive (M : Multi V) (v : V) (L : V → Finset ℕ)
    (J : {i : V // i ≠ v} → Finset ℕ) (p : Finset ℕ) (s : V → ℕ)
    (u : {i : V // i ≠ v} → ℕ) : Prop where
  color : ∀ i : {i : V // i ≠ v}, s i.val = u i
  allowed : ∀ i : {i : V // i ≠ v}, u i ∈ p →
    (p ⊆ J i ↔ p ⊆ L i.val ∧ (M.support.Adj v i.val → s v ∉ p))
  frozen : ∀ i, M.support.Adj v i → s i ∈ p → s v ∈ p → 2 ≤ M.mult v i

omit [Fintype V] [DecidableEq V] in
theorem passive_outside (hc : ∀ i : Y, s i.val = u i) (hv : s v ∉ p) :
    Passive M v L (fun i => L i.val) p s u :=
  ⟨hc, fun _ _ => ⟨fun hl => ⟨hl, fun _ => hv⟩, And.left⟩,
    fun _ _ _ he => (hv he).elim⟩

omit [Fintype V] [DecidableEq V] in
theorem passive_isolated (hc : ∀ i : Y, s i.val = u i)
    (hiso : ∀ i, M.support.Adj v i → s i ∉ p) :
    Passive M v L (fun i => L i.val) p s u := by
  refine ⟨hc, fun i hi => ⟨fun hl => ⟨hl, fun ha => ?_⟩, And.left⟩,
    fun i ha hi _ => (hiso i ha hi).elim⟩
  exact (hiso _ ha ((hc i).symm ▸ hi)).elim

omit [Fintype V] in
theorem passive_parallel {x : Y} (hn : M.ParallelNeighbor v x) (hp : p.card = 2)
    (hc : ∀ i : Y, s i.val = u i) (hv : s v ∈ p) (c : ℕ) :
    Passive M v L (Function.update (fun i => L i.val) x {c}) p s u := by
  refine ⟨hc, ?_, ?_⟩
  · intro i _
    by_cases he : i = x
    · subst i
      have hfalse : ¬ p ⊆ {c} := fun h => by
        have hle := card_le_card h
        rw [hp, card_singleton] at hle
        omega
      simp [hfalse, hn x.val, hv]
    have hne : i.val ≠ x.val := fun e => he (Subtype.ext e)
    simp [he, hn i.val, hne]
  · intro i ha _ _
    rw [hn i, if_pos ((hn.adj i).mp ha)]

omit [Fintype V] [DecidableEq V] in
lemma includeSet_injective (v : V) : Function.Injective (includeSet v) := by
  intro d e he
  ext i
  rw [← mem_includeSet v d i, he, mem_includeSet]

omit [Fintype V] in
lemma includeSet_range {d : Finset V} (hd : v ∉ d) : ∃ e, includeSet v e = d := by
  exact ⟨d.subtype (· ≠ v), subtype_map_of_mem (p := (· ≠ v)) (fun i hi he => hd (he ▸ hi))⟩

variable {a b : ℕ}

omit [Fintype V] in
theorem Passive.active_iff (hr : Passive M v L J {a,b} s u) (d : Finset Y) :
    M.Active L s a b (includeSet v d) ↔
      (M.delete v).Active J u a b d := by
  rw [Multi.Active, Multi.Active, tree_delete]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hc, he⟩
    constructor
    · intro i hi
      have hi' := (mem_includeSet v d i).mpr hi
      obtain ⟨hcolor, hlist⟩ := hc _ hi'
      rw [hr.color] at hcolor
      have hu : u i ∈ ({a,b} : Finset ℕ) := by simpa using hcolor
      have hl := (hr.allowed i hu).mpr ⟨by simpa [insert_subset_iff] using hlist,
        fun ha hv => notMem_includeSet v d (he _ hi' _ ha.symm (by simpa using hv))⟩
      exact ⟨hcolor, by simpa [insert_subset_iff] using hl⟩
    · intro i hi j hij hj
      exact (mem_includeSet ..).mp (he _ ((mem_includeSet ..).mpr hi) _ hij
        (by rw [hr.color]; exact hj))
  · rintro ⟨hc, he⟩
    constructor
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      obtain ⟨hcolor, hlist⟩ := hc j hj
      have hl := (hr.allowed j (by simpa using hcolor)).mp (by simpa [insert_subset_iff] using hlist)
      change (s j.val = a ∨ s j.val = b) ∧ _
      exact ⟨by rw [hr.color]; exact hcolor, by simpa [insert_subset_iff] using hl.1⟩
    · intro i hi j hij hj
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
      by_cases hjv : j = v
      · subst j
        obtain ⟨hcolor, hlist⟩ := hc k hk
        have hl := (hr.allowed k (by simpa using hcolor)).mp (by simpa [insert_subset_iff] using hlist)
        exact (hl.2 hij.symm (by simpa using hj)).elim
      let l : Y := ⟨j, hjv⟩
      exact (mem_includeSet v d l).mpr (he k hk l hij (by rw [← hr.color l]; exact hj))

omit [Fintype V] [DecidableEq V] in
theorem Passive.active_center (hr : Passive M v L J {a,b} s u)
    {d : Finset V} (hd : M.Active L s a b d) (hv : v ∈ d) : d = {v} := by
  have halt : ∀ i ∈ d, ∀ j ∈ d, M.support.Adj i j → i = v → j = v := by
    intro i _ j hj ha hi
    subst i
    have hpar := hr.frozen j ha (by simpa using (hd.2.1 j hj).1)
      (by simpa using (hd.2.1 v hv).1)
    exact (M.not_tree_of_parallel hv hj hpar hd.1).elim
  have hc := (connected_iff_closed ..).mp hd.1.1
  exact Subset.antisymm (fun j hj => mem_singleton.mpr (hc.2 (· = v) halt v hv j hj rfl))
    (singleton_subset_iff.mpr hv)

end Endpoint.Multi
