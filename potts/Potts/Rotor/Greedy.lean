import Potts.Rotor.Repair

/-! # Greedy coloring of `G[U] - r` in reverse distance order (note 03, §2.4)

Order `U - r` by decreasing distance from `r` inside `G[U]` and give each
vertex a list color unused by its already colored neighbours. Each vertex
has a neighbour closer to `r`, still uncolored when it is processed, so a
free color exists under the degree condition. The result is a hard partial
coloring with the single blank `r`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (L : V → Finset C)

open Classical in
/-- Distance from `r` inside `G[U]` (number of vertices of a shortest walk, minus one). -/
noncomputable def distIn (r v : V) : ℕ :=
  if h : ∃ n, ∃ p, IsWalk G U p r v ∧ p.length = n + 1 then Nat.find h else 0

/-- A free list color at `v`, if any. -/
noncomputable def pick (x : V → Option C) (v : V) : Option C :=
  if h : ((L v).filter (fun k => ∀ u ∈ nbr G U v, x u ≠ some k)).Nonempty then some h.choose
  else none

/-- Color the listed vertices in order. -/
noncomputable def greedyAux : List V → (V → Option C) → V → Option C
  | [], x => x
  | v :: t, x => greedyAux t (Function.update x v (pick G U L x v))

/-- The vertices of `U - r` by decreasing distance from `r`. -/
noncomputable def greedyOrder (r : V) : List V :=
  (U.erase r).toList.mergeSort (fun a b => decide (distIn G U r b ≤ distIn G U r a))

/-- The greedy coloring of `G[U] - r`. -/
noncomputable def greedy (r : V) : V → Option C :=
  greedyAux G U L (greedyOrder G U r) (fun _ => none)

end Defs

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {L : V → Finset C}

/-! ### Distances -/

theorem distIn_le {r v : V} {p : List V} (hp : IsWalk G U p r v) :
    distIn G U r v + 1 ≤ p.length := by
  classical
  have h : ∃ n, ∃ p, IsWalk G U p r v ∧ p.length = n + 1 :=
    ⟨p.length - 1, p, hp, by have := hp.length_pos; omega⟩
  unfold distIn
  rw [dif_pos h]
  have := Nat.find_min' h (m := p.length - 1) ⟨p, hp, by have := hp.length_pos; omega⟩
  have := hp.length_pos
  omega

theorem exists_walk_distIn {r v : V} (h : ∃ p, IsWalk G U p r v) :
    ∃ p, IsWalk G U p r v ∧ p.length = distIn G U r v + 1 := by
  classical
  obtain ⟨p, hp⟩ := h
  have h' : ∃ n, ∃ p, IsWalk G U p r v ∧ p.length = n + 1 :=
    ⟨p.length - 1, p, hp, by have := hp.length_pos; omega⟩
  unfold distIn
  rw [dif_pos h']
  exact Nat.find_spec h'

theorem IsWalk.take_walk {S : Finset V} {p : List V} {a b : V} (hp : IsWalk G S p a b) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ p.length) :
    IsWalk G S (p.take k) a (p[k - 1]'(by omega)) := by
  refine ⟨?_, ?_, hp.2.2.1.take k, fun v hv => hp.2.2.2 v (List.mem_of_mem_take hv)⟩
  · rw [List.head?_take, if_neg (by omega)]
    exact hp.1
  · rw [List.getLast?_take, if_neg (by omega), List.getElem?_eq_getElem (by omega)]
    rfl

/-- Every vertex other than the root has a neighbour strictly closer to the root. -/
theorem exists_closer (hconn : ConnIn G U) {r v : V} (hr : r ∈ U) (hv : v ∈ U) (hvr : v ≠ r) :
    ∃ u ∈ nbr G U v, distIn G U r u < distIn G U r v := by
  obtain ⟨p, hp, hlen⟩ := exists_walk_distIn (hconn r hr v hv)
  set n := distIn G U r v with hn
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hlen1 : p.length = 1 := by omega
    have h1 := hp.getElem_zero
    have h2 := hp.getElem_last
    simp only [hlen1, Nat.sub_self] at h2
    exact hvr (h2.symm.trans h1)
  have hw := hp.take_walk (k := n) (by omega) (by omega)
  refine ⟨p[n - 1]'(by omega), ?_, ?_⟩
  · rw [mem_nbr]
    refine ⟨hp.2.2.2 _ (List.getElem_mem _), ?_⟩
    have hadj := hp.adj (n - 1) (by omega)
    have hlast := hp.getElem_last
    have e : p[n - 1 + 1]'(by omega) = p[p.length - 1]'(by omega) := by
      congr 1; omega
    rw [e, hlast] at hadj
    exact hadj.symm
  · have := distIn_le hw
    rw [List.length_take] at this
    omega

/-! ### The greedy invariant -/

theorem fill_of_blank_nbr {x : V → Option C} {v u : V} (hd : (nbr G U v).card ≤ (L v).card)
    (hu : u ∈ nbr G U v) (hxu : x u = none) : Fill G U L x v := by
  by_contra hf
  have h := (sat hd hf).1
  have : x u ∈ (L v).image some := h ▸ mem_image_of_mem x hu
  rw [hxu] at this
  simp at this

theorem pick_spec {x : V → Option C} {v : V} (hf : Fill G U L x v) :
    ∃ k ∈ L v, pick G U L x v = some k ∧ ∀ u ∈ nbr G U v, x u ≠ some k := by
  obtain ⟨c, hc, hcf⟩ := hf
  have hne : ((L v).filter (fun k => ∀ u ∈ nbr G U v, x u ≠ some k)).Nonempty :=
    ⟨c, mem_filter.mpr ⟨hc, hcf⟩⟩
  have hspec := mem_filter.mp hne.choose_spec
  refine ⟨hne.choose, hspec.1, ?_, hspec.2⟩
  unfold pick
  rw [dif_pos hne]

theorem greedyAux_spec (hd : DegList G U L) (d : V → ℕ) :
    ∀ (l : List V) (x : V → Option C),
      l.Pairwise (fun a b => d b ≤ d a) → l.Nodup → (∀ v ∈ l, v ∈ U) →
      (∀ v k, x v = some k → k ∈ L v) →
      (∀ a ∈ U, ∀ b ∈ U, G.Adj a b → ∀ k, x a = some k → x b ≠ some k) →
      (∀ v ∈ l, x v = none) →
      (∀ v ∈ l, ∃ u ∈ nbr G U v, d u < d v ∧ x u = none) →
      (∀ v k, greedyAux G U L l x v = some k → k ∈ L v) ∧
      (∀ a ∈ U, ∀ b ∈ U, G.Adj a b → ∀ k, greedyAux G U L l x a = some k →
        greedyAux G U L l x b ≠ some k) ∧
      (∀ v ∈ l, greedyAux G U L l x v ≠ none) ∧
      (∀ u, u ∉ l → greedyAux G U L l x u = x u) := by
  intro l
  induction l with
  | nil =>
    intro x _ _ _ hL hp _ _
    exact ⟨hL, hp, by simp, fun _ _ => rfl⟩
  | cons v t ih =>
    intro x hpw hnd hU hL hp hnone hpred
    have hpw' := List.pairwise_cons.mp hpw
    have hnd' := List.nodup_cons.mp hnd
    have hvU : v ∈ U := hU v (List.mem_cons_self ..)
    obtain ⟨u, hu, -, hxu⟩ := hpred v (List.mem_cons_self ..)
    obtain ⟨k, hk, hpick, havoid⟩ := pick_spec (fill_of_blank_nbr (hd v hvU) hu hxu)
    have hstep : greedyAux G U L (v :: t) x = greedyAux G U L t (Function.update x v (some k)) := by
      simp only [greedyAux, hpick]
    set x' := Function.update x v (some k) with hx'
    have hL' : ∀ w k', x' w = some k' → k' ∈ L w := by
      intro w k' hw
      by_cases hwv : w = v
      · subst hwv
        simp [hx'] at hw
        exact hw ▸ hk
      · rw [hx', Function.update_of_ne hwv] at hw
        exact hL w k' hw
    have hp' : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → ∀ k', x' a = some k' → x' b ≠ some k' := by
      intro a ha b hb hab k' hxa hxb
      by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := fun h => hab.ne h.symm
        rw [hx', Function.update_self] at hxa
        rw [hx', Function.update_of_ne hbv] at hxb
        cases hxa
        exact havoid b (mem_nbr.mpr ⟨hb, hab⟩) hxb
      · by_cases hbv : b = v
        · subst hbv
          rw [hx', Function.update_self] at hxb
          rw [hx', Function.update_of_ne hav] at hxa
          cases hxb
          exact havoid a (mem_nbr.mpr ⟨ha, hab.symm⟩) hxa
        · rw [hx', Function.update_of_ne hav] at hxa
          rw [hx', Function.update_of_ne hbv] at hxb
          exact hp a ha b hb hab k' hxa hxb
    have hnone' : ∀ w ∈ t, x' w = none := by
      intro w hw
      have hwv : w ≠ v := fun h => hnd'.1 (h ▸ hw)
      rw [hx', Function.update_of_ne hwv]
      exact hnone w (List.mem_cons_of_mem _ hw)
    have hpred' : ∀ w ∈ t, ∃ u ∈ nbr G U w, d u < d w ∧ x' u = none := by
      intro w hw
      obtain ⟨u, hu, hdu, hxu⟩ := hpred w (List.mem_cons_of_mem _ hw)
      have hdw := hpw'.1 w hw
      have huv : u ≠ v := by
        rintro rfl; omega
      refine ⟨u, hu, hdu, ?_⟩
      rw [hx', Function.update_of_ne huv]
      exact hxu
    obtain ⟨h1, h2, h3, h4⟩ := ih x' hpw'.2 hnd'.2 (fun w hw => hU w (List.mem_cons_of_mem _ hw))
      hL' hp' hnone' hpred'
    rw [hstep]
    refine ⟨h1, h2, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [h4 w hnd'.1, hx', Function.update_self]
        simp
      · exact h3 w hw
    · intro w hw
      have hwt : w ∉ t := fun h => hw (List.mem_cons_of_mem _ h)
      have hwv : w ≠ v := fun h => hw (h ▸ List.mem_cons_self ..)
      rw [h4 w hwt, hx', Function.update_of_ne hwv]

theorem greedyOrder_spec (r : V) :
    (greedyOrder G U r).Pairwise (fun a b => distIn G U r b ≤ distIn G U r a) ∧
      (greedyOrder G U r).Nodup ∧ ∀ v, v ∈ greedyOrder G U r ↔ v ∈ U.erase r := by
  have hperm := List.mergeSort_perm (U.erase r).toList
    (fun a b => decide (distIn G U r b ≤ distIn G U r a))
  refine ⟨?_, ?_, ?_⟩
  · have := List.pairwise_mergeSort
      (le := fun a b => decide (distIn G U r b ≤ distIn G U r a))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (U.erase r).toList
    exact this.imp (fun h => by simpa using h)
  · exact hperm.nodup_iff.mpr (Finset.nodup_toList _)
  · intro v
    rw [greedyOrder, hperm.mem_iff, Finset.mem_toList]

/-- The greedy coloring colors `U - r`, leaves `r` and the outside blank,
and is proper on `G[U]`. -/
theorem greedy_spec (hconn : ConnIn G U) {r : V} (hr : r ∈ U) (hd : DegList G U L) :
    greedy G U L r r = none ∧ (∀ v, v ∉ U → greedy G U L r v = none) ∧
      (∀ v ∈ U, v ≠ r → ∃ k ∈ L v, greedy G U L r v = some k) ∧
      ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ k, greedy G U L r u = some k →
        greedy G U L r v ≠ some k := by
  obtain ⟨hpw, hnd, hmem⟩ := greedyOrder_spec (G := G) (U := U) r
  obtain ⟨h1, h2, h3, h4⟩ := greedyAux_spec (L := L) hd (distIn G U r) (greedyOrder G U r)
    (fun _ => none) hpw hnd (fun v hv => (mem_erase.mp ((hmem v).mp hv)).2) (by simp) (by simp)
    (fun _ _ => rfl)
    (fun v hv => by
      obtain ⟨hvr, hvU⟩ := mem_erase.mp ((hmem v).mp hv)
      obtain ⟨u, hu, hdu⟩ := exists_closer hconn hr hvU hvr
      exact ⟨u, hu, hdu, rfl⟩)
  have hrl : r ∉ greedyOrder G U r := fun h => (mem_erase.mp ((hmem r).mp h)).1 rfl
  refine ⟨h4 r hrl, fun v hv => h4 v (fun h => hv (mem_erase.mp ((hmem v).mp h)).2), ?_, h2⟩
  intro v hv hvr
  have hvl : v ∈ greedyOrder G U r := (hmem v).mpr (mem_erase.mpr ⟨hvr, hv⟩)
  have hne := h3 v hvl
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨k, h1 v k hk, hk⟩

/-- On a component, the greedy coloring is a hard partial coloring whose
only blank in the component is `r`. -/
theorem greedy_comp (hd : DegList G univ L) (r : V) :
    HardP G L (greedy G (comp G r) L r) ∧ greedy G (comp G r) L r r = none ∧
      (∀ v ∈ comp G r, v ≠ r → greedy G (comp G r) L r v ≠ none) ∧
      ∀ v, v ∉ comp G r → greedy G (comp G r) L r v = none := by
  obtain ⟨h1, h2, h3, h4⟩ := greedy_spec (connIn_comp r) (self_mem_comp r) (degList_comp hd r)
    (L := L)
  refine ⟨⟨?_, ?_⟩, h1, ?_, h2⟩
  · intro v k hk
    by_cases hv : v ∈ comp G r
    · by_cases hvr : v = r
      · subst hvr; rw [h1] at hk; cases hk
      · obtain ⟨k', hk', he⟩ := h3 v hv hvr
        rw [he] at hk; cases hk; exact hk'
    · rw [h2 v hv] at hk; cases hk
  · intro u v huv k hu
    by_cases hum : u ∈ comp G r
    · exact h4 u hum v (comp_closed hum huv) huv k hu
    · rw [h2 u hum] at hu; cases hu
  · intro v hv hvr
    obtain ⟨k, -, he⟩ := h3 v hv hvr
    rw [he]; simp

/-- A vertex with a spare color makes a connected `G[U]` colorable. -/
theorem colorable_of_strict (hconn : ConnIn G U) (hd : DegList G U L) {v : V} (hv : v ∈ U)
    (hs : (nbr G U v).card < (L v).card) : Colorable G U L := by
  obtain ⟨h1, -, h3, h4⟩ := greedy_spec (L := L) hconn hv hd
  set x := greedy G U L v
  have hf : Fill G U L x v := by
    by_contra hf
    have h := (sat (hd v hv) hf).1
    have hc : ((L v).image some).card = (L v).card :=
      card_image_of_injective _ (Option.some_injective _)
    have := card_image_le (s := nbr G U v) (f := x)
    rw [h, hc] at this
    omega
  obtain ⟨k, hk, hkf⟩ := hf
  let σ : V → C := fun u => if u = v then k else (x u).getD k
  have hσv : σ v = k := if_pos rfl
  have hσu : ∀ u, u ≠ v → ∀ k', x u = some k' → σ u = k' := by
    intro u huv k' he
    simp only [σ, if_neg huv, he, Option.getD_some]
  refine ⟨σ, ?_, ?_⟩
  · intro u hu
    by_cases huv : u = v
    · rw [huv, hσv]; exact hk
    · obtain ⟨k', hk', he⟩ := h3 u hu huv
      rw [hσu u huv k' he]; exact hk'
  · intro a ha b hb hab
    by_cases hav : a = v
    · have hbv : b ≠ v := fun h => hab.ne (hav.trans h.symm)
      obtain ⟨k', -, he⟩ := h3 b hb hbv
      rw [hav, hσv, hσu b hbv k' he]
      intro hkk
      apply hkf b (mem_nbr.mpr ⟨hb, hav ▸ hab⟩)
      rw [hkk]; exact he
    · by_cases hbv : b = v
      · obtain ⟨k', -, he⟩ := h3 a ha hav
        rw [hbv, hσv, hσu a hav k' he]
        intro hkk
        apply hkf a (mem_nbr.mpr ⟨ha, hbv ▸ hab.symm⟩)
        rw [← hkk]; exact he
      · obtain ⟨ka, -, hea⟩ := h3 a ha hav
        obtain ⟨kb, -, heb⟩ := h3 b hb hbv
        rw [hσu a hav ka hea, hσu b hbv kb heb]
        intro hkk
        apply h4 a ha b hb hab ka hea
        rw [hkk]; exact heb

end Potts.Rotor
