import Potts.Rotor.Basic

/-! # Walks as lists of vertices

`IsWalk G S p a b`: the list `p` is a walk of `G[S]` from `a` to `b`.
`ConnIn G S`: `G[S]` is connected. We prove the elementary facts used by
the rotor: concatenation, reversal, shortest walks (which are induced
paths), first hits and first exits, and connected components.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

section Defs

variable (G : SimpleGraph V)

/-- `p` is a walk of `G[S]` from `a` to `b`. -/
def IsWalk (S : Finset V) (p : List V) (a b : V) : Prop :=
  p.head? = some a ∧ p.getLast? = some b ∧ p.IsChain G.Adj ∧ ∀ v ∈ p, v ∈ S

/-- The induced graph `G[S]` is connected. -/
def ConnIn (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∃ p, IsWalk G S p a b

end Defs

variable {G : SimpleGraph V} {S T : Finset V} {p q : List V} {a b c : V}

namespace IsWalk

theorem ne_nil (h : IsWalk G S p a b) : p ≠ [] := by
  rintro rfl; simp [IsWalk] at h

theorem mono (h : IsWalk G S p a b) (hST : S ⊆ T) : IsWalk G T p a b :=
  ⟨h.1, h.2.1, h.2.2.1, fun v hv => hST (h.2.2.2 v hv)⟩

theorem single (ha : a ∈ S) : IsWalk G S [a] a a := by
  refine ⟨rfl, rfl, List.IsChain.singleton a, ?_⟩
  simpa using ha

theorem start_mem (h : IsWalk G S p a b) : a ∈ p := by
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  have := h.1
  simp at this
  simp [this]

theorem end_mem (h : IsWalk G S p a b) : b ∈ p := by
  have := h.2.1
  exact List.mem_of_getLast? this

theorem start_mem_set (h : IsWalk G S p a b) : a ∈ S := h.2.2.2 a h.start_mem

theorem end_mem_set (h : IsWalk G S p a b) : b ∈ S := h.2.2.2 b h.end_mem

theorem cons (hab : G.Adj a b) (ha : a ∈ S) (h : IsWalk G S p b c) : IsWalk G S (a :: p) a c := by
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  have hd : d = b := by simpa using h.1
  subst hd
  refine ⟨rfl, ?_, List.IsChain.cons_cons hab h.2.2.1, ?_⟩
  · rw [List.getLast?_cons_cons]; exact h.2.1
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact h.2.2.2 v hv

theorem append (h1 : IsWalk G S p a b) (h2 : IsWalk G S q b c) :
    IsWalk G S (p ++ q.tail) a c := by
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil h2.ne_nil
  have hd : d = b := by simpa using h2.1
  subst hd
  simp only [List.tail_cons]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.head?_append, h1.1]; rfl
  · rcases eq_or_ne t [] with rfl | ht
    · simpa [h1.2.1] using h2.2.1
    · rw [List.getLast?_append]
      have : t.getLast? = some c := by
        have h22 := h2.2.1
        obtain ⟨e, t', rfl⟩ := List.exists_cons_of_ne_nil ht
        rwa [List.getLast?_cons_cons] at h22
      rw [this]; rfl
  · rw [List.isChain_append]
    refine ⟨h1.2.2.1, h2.2.2.1.tail, ?_⟩
    intro x hx y hy
    rw [h1.2.1] at hx
    obtain rfl := Option.mem_some_iff.mp hx
    have hc := h2.2.2.1
    cases t with
    | nil => simp at hy
    | cons e t =>
      simp at hy
      subst hy
      exact (List.isChain_cons_cons.mp hc).1
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h1.2.2.2 v hv
    · exact h2.2.2.2 v (List.mem_cons_of_mem _ hv)

theorem reverse (h : IsWalk G S p a b) : IsWalk G S p.reverse b a := by
  refine ⟨by rw [List.head?_reverse]; exact h.2.1, by rw [List.getLast?_reverse]; exact h.1, ?_,
    fun v hv => h.2.2.2 v (List.mem_reverse.mp hv)⟩
  rw [List.isChain_reverse]
  exact List.IsChain.imp (fun _ _ hxy => hxy.symm) h.2.2.1

theorem length_pos (h : IsWalk G S p a b) : 0 < p.length :=
  List.length_pos_of_ne_nil h.ne_nil

theorem getElem_zero (h : IsWalk G S p a b) : p[0]'h.length_pos = a := by
  have := h.1
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h.length_pos] at this
  simpa using this

theorem getElem_last (h : IsWalk G S p a b) : p[p.length - 1]'(by have := h.length_pos; omega) = b := by
  have := h.2.1
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem] at this
  simpa using this

theorem adj (h : IsWalk G S p a b) (i : ℕ) (hi : i + 1 < p.length) : G.Adj p[i] p[i + 1] :=
  h.2.2.1.getElem i hi

/-- A walk between distinct ends starts with an edge. -/
theorem exists_second (h : IsWalk G S p a b) (hab : a ≠ b) :
    ∃ d t, p = a :: d :: t ∧ G.Adj a d ∧ IsWalk G S (d :: t) d b := by
  obtain ⟨a', t, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  have ha : a' = a := by simpa using h.1
  subst ha
  cases t with
  | nil => exact (hab (by simpa using h.2.1)).elim
  | cons d t =>
    have hc := List.isChain_cons_cons.mp h.2.2.1
    refine ⟨d, t, rfl, hc.1, rfl, ?_, hc.2, fun v hv => h.2.2.2 v (List.mem_cons_of_mem _ hv)⟩
    have := h.2.1
    rwa [List.getLast?_cons_cons] at this

end IsWalk

/-! ### Shortest walks -/

/-- Shortcutting at a chord gives a walk. -/
theorem IsWalk.splice_adj (h : IsWalk G S p a b) {i j : ℕ} (hij : i < j) (hj : j < p.length)
    (hlink : G.Adj (p[i]'(by omega)) p[j]) : IsWalk G S (p.take (i + 1) ++ p.drop j) a b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.head?_append, List.head?_take, if_neg (by omega), h.1]; rfl
  · rw [List.getLast?_append, List.getLast?_drop, if_neg (by omega), h.2.1]; rfl
  · rw [List.isChain_append]
    refine ⟨h.2.2.1.take _, h.2.2.1.drop _, ?_⟩
    intro u hu v hv
    rw [List.getLast?_take, if_neg (by omega), List.getElem?_eq_getElem (by omega)] at hu
    rw [List.head?_drop, List.getElem?_eq_getElem hj] at hv
    simp only [Option.some_or, Option.mem_def, Option.some.injEq, Nat.add_sub_cancel] at hu hv
    subst hu hv
    exact hlink
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.2.2.2 v (List.mem_of_mem_take hv)
    · exact h.2.2.2 v (List.mem_of_mem_drop hv)

/-- Shortcutting at a repeated vertex gives a walk. -/
theorem IsWalk.splice_eq (h : IsWalk G S p a b) {i j : ℕ} (hij : i < j) (hj : j < p.length)
    (heq : p[i]'(by omega) = p[j]) : IsWalk G S (p.take i ++ p.drop j) a b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [List.take_zero, List.nil_append]
      rw [List.head?_drop, List.getElem?_eq_getElem hj, ← heq, ← h.getElem_zero]
    · rw [List.head?_append, List.head?_take, if_neg (by omega), h.1]; rfl
  · rw [List.getLast?_append, List.getLast?_drop, if_neg (by omega), h.2.1]; rfl
  · rw [List.isChain_append]
    refine ⟨h.2.2.1.take _, h.2.2.1.drop _, ?_⟩
    intro u hu v hv
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp at hu
    rw [List.getLast?_take, if_neg (by omega), List.getElem?_eq_getElem (by omega)] at hu
    rw [List.head?_drop, List.getElem?_eq_getElem hj] at hv
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hu hv
    subst hu hv
    rw [← heq]
    have := h.adj (i - 1) (by omega)
    simpa [show i - 1 + 1 = i by omega] using this
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.2.2.2 v (List.mem_of_mem_take hv)
    · exact h.2.2.2 v (List.mem_of_mem_drop hv)

/-- A shortest walk is an induced path. -/
theorem exists_shortest (h : IsWalk G S p a b) :
    ∃ q, IsWalk G S q a b ∧ q.Nodup ∧
      ∀ i j (hi : i < q.length) (hj : j < q.length), i + 1 < j → ¬ G.Adj q[i] q[j] := by
  classical
  have hex : ∃ n, ∃ q, IsWalk G S q a b ∧ q.length = n := ⟨_, p, h, rfl⟩
  obtain ⟨q, hq, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ q', IsWalk G S q' a b → q.length ≤ q'.length := by
    intro q' hq'
    rw [hlen]
    exact Nat.find_min' hex ⟨q', hq', rfl⟩
  refine ⟨q, hq, ?_, ?_⟩
  · rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj he
    have hi : i < q.length := by omega
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at he
    have := hmin _ (hq.splice_eq hij hj he)
    simp only [List.length_append, List.length_take, List.length_drop] at this
    omega
  · intro i j hi hj hij hadj
    have := hmin _ (hq.splice_adj (by omega) hj hadj)
    simp only [List.length_append, List.length_take, List.length_drop] at this
    omega

theorem length_le_card_of_nodup (hq : q.Nodup) (hS : ∀ v ∈ q, v ∈ S) : q.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup hq]
  exact card_le_card (fun v hv => hS v (List.mem_toFinset.mp hv))

theorem exists_path (h : IsWalk G S p a b) :
    ∃ q, IsWalk G S q a b ∧ q.Nodup ∧ q.length ≤ S.card := by
  obtain ⟨q, hq, hnd, -⟩ := exists_shortest h
  exact ⟨q, hq, hnd, length_le_card_of_nodup hnd hq.2.2.2⟩

/-! ### First hits and first exits -/

/-- The part of a walk up to its first vertex in `T`. -/
theorem IsWalk.first_hit (h : IsWalk G S p a b) (hb : b ∈ T) :
    ∃ q t, IsWalk G S q a t ∧ t ∈ T ∧ (∀ v ∈ q.dropLast, v ∉ T) ∧ ∀ v ∈ q, v ∈ p := by
  induction p generalizing a with
  | nil => exact absurd rfl h.ne_nil
  | cons d t ih =>
    have hd : d = a := by simpa using h.1
    subst hd
    by_cases hdT : d ∈ T
    · exact ⟨[d], d, IsWalk.single h.start_mem_set, hdT, by simp, by simp⟩
    · cases t with
      | nil =>
        have : d = b := by simpa using h.2.1
        exact absurd (this ▸ hb) hdT
      | cons e t =>
        have hc := List.isChain_cons_cons.mp h.2.2.1
        have hw' : IsWalk G S (e :: t) e b :=
          ⟨rfl, by simpa [List.getLast?_cons_cons] using h.2.1, hc.2,
            fun v hv => h.2.2.2 v (List.mem_cons_of_mem _ hv)⟩
        obtain ⟨q, s, hq, hs, hq1, hq2⟩ := ih hw'
        refine ⟨d :: q, s, hq.cons hc.1 (h.2.2.2 d (by simp)), hs, ?_, ?_⟩
        · rw [List.dropLast_cons_of_ne_nil hq.ne_nil]
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hdT
          · exact hq1 v hv
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · simp
          · exact List.mem_cons_of_mem _ (hq2 v hv)

/-- A walk from inside `T` to outside `T` crosses an edge leaving `T`. -/
theorem IsWalk.first_exit (h : IsWalk G S p a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ u v, u ∈ T ∧ v ∉ T ∧ G.Adj u v ∧ u ∈ p ∧ v ∈ p := by
  induction p generalizing a with
  | nil => exact absurd rfl h.ne_nil
  | cons d t ih =>
    have hab : a ≠ b := fun e => hb (e ▸ ha)
    obtain ⟨e, t', he, had, hw⟩ := h.exists_second hab
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp he
    by_cases heT : e ∈ T
    · obtain ⟨u, v, hu, hv, huv, hup, hvp⟩ := ih hw heT
      exact ⟨u, v, hu, hv, huv, List.mem_cons_of_mem _ hup, List.mem_cons_of_mem _ hvp⟩
    · exact ⟨_, e, ha, heT, had, by simp, by simp⟩

theorem ConnIn.mono_walk (h : ConnIn G S) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ p, IsWalk G S p a b ∧ p.Nodup ∧ p.length ≤ S.card := by
  obtain ⟨p, hp⟩ := h a ha b hb
  exact exists_path hp

/-- A vertex of a connected set with at least two vertices has a neighbour in it. -/
theorem ConnIn.exists_adj (h : ConnIn G S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ d ∈ S, G.Adj a d := by
  obtain ⟨p, hp⟩ := h a ha b hb
  obtain ⟨d, t, rfl, had, hw⟩ := hp.exists_second hab
  exact ⟨d, hw.start_mem_set, had⟩

/-! ### Connected components of the whole graph -/

section Comp

variable (G)

/-- The vertex set of the connected component of `r`. -/
noncomputable def comp (r : V) : Finset V := by
  classical exact univ.filter (G.Reachable r)

variable {G}

theorem mem_comp {r v : V} : v ∈ comp G r ↔ G.Reachable r v := by
  classical
  unfold comp
  simp

theorem self_mem_comp (r : V) : r ∈ comp G r := mem_comp.mpr (SimpleGraph.Reachable.refl r)

theorem comp_closed {r u v : V} (hu : u ∈ comp G r) (huv : G.Adj u v) : v ∈ comp G r :=
  mem_comp.mpr ((mem_comp.mp hu).trans huv.reachable)

theorem comp_eq {r u : V} (hu : u ∈ comp G r) : comp G u = comp G r := by
  ext v
  simp only [mem_comp]
  have h := mem_comp.mp hu
  exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

theorem nbr_comp {r u : V} [DecidableRel G.Adj] (hu : u ∈ comp G r) :
    nbr G (comp G r) u = nbr G univ u := by
  ext v
  simp only [mem_nbr, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨comp_closed hu h, h⟩⟩

theorem walk_of_reachable {u v : V} (h : G.Reachable u v) :
    ∃ p, IsWalk G (comp G u) p u v := by
  obtain ⟨w⟩ := h
  refine ⟨w.support, ?_, ?_, w.isChain_adj_support, ?_⟩
  · rw [← SimpleGraph.Walk.cons_tail_support]; rfl
  · rw [List.getLast?_eq_some_getLast w.support_ne_nil, SimpleGraph.Walk.getLast_support]
  · intro x hx
    exact mem_comp.mpr ⟨w.takeUntil x hx⟩

theorem connIn_comp (r : V) : ConnIn G (comp G r) := by
  intro a ha b hb
  obtain ⟨p, hp⟩ := walk_of_reachable (mem_comp.mp ha)
  obtain ⟨q, hq⟩ := walk_of_reachable (mem_comp.mp hb)
  exact ⟨_, hp.reverse.append hq⟩

/-- A canonical vertex of the component of `v`, equal for all its vertices. -/
noncomputable def rep (G : SimpleGraph V) (v : V) : V :=
  if h : (comp G v).Nonempty then h.choose else v

theorem rep_mem (v : V) : rep G v ∈ comp G v := by
  have h : (comp G v).Nonempty := ⟨v, self_mem_comp v⟩
  simp only [rep, dif_pos h]
  exact h.choose_spec

theorem rep_eq {u v : V} (h : comp G u = comp G v) : rep G u = rep G v := by
  have hu : (comp G u).Nonempty := ⟨u, self_mem_comp u⟩
  have hv : (comp G v).Nonempty := ⟨v, self_mem_comp v⟩
  simp only [rep, dif_pos hu, dif_pos hv]
  have key : ∀ (S T : Finset V) (_ : S = T) (hS : S.Nonempty) (hT : T.Nonempty),
      hS.choose = hT.choose := by
    rintro S T rfl hS hT; rfl
  exact key _ _ h hu hv

theorem comp_rep (v : V) : comp G (rep G v) = comp G v := comp_eq (rep_mem v)

theorem rep_eq_of_adj {u v : V} (h : G.Adj u v) : rep G u = rep G v :=
  rep_eq (comp_eq (comp_closed (self_mem_comp u) h)).symm

theorem colorable_mono [DecidableRel G.Adj] {U U' : Finset V} {L : V → Finset C}
    (h : Colorable G U L) (hU : U' ⊆ U) : Colorable G U' L := by
  obtain ⟨σ, h1, h2⟩ := h
  exact ⟨σ, fun v hv => h1 v (hU hv), fun u hu v hv => h2 u (hU hu) v (hU hv)⟩

/-- Colorings of the components combine to a coloring of the graph. -/
theorem colorable_of_comps [DecidableRel G.Adj] {L : V → Finset C}
    (h : ∀ r, Colorable G (comp G r) L) : Colorable G univ L := by
  choose σ hσL hσp using h
  refine ⟨fun v => σ (rep G v) v, fun v _ => ?_, fun u _ v _ huv => ?_⟩
  · apply hσL
    rw [comp_rep]
    exact self_mem_comp v
  · simp only
    rw [rep_eq_of_adj huv]
    apply hσp
    · rw [comp_rep]; exact (comp_closed (self_mem_comp v) huv.symm)
    · rw [comp_rep]; exact self_mem_comp v
    · exact huv

end Comp

end Potts.Rotor
