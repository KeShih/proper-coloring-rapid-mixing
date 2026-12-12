import Endpoint.External.IslandRoute

/-! # Brute-force routes inside a set of sites

With a spare of two at every site, any two proper colourings that agree
off a set `S` are joined by a route that changes only sites of `S`, of
length at most `2 ^ |S|` (counting states). Remove one site `s` of `S`,
route the remaining sites on the graph without `s`, and lift: before a
neighbour of `s` takes the current colour of `s`, move `s` to another
legal colour avoiding the neighbour's old and new colours. Finally set
`s` to its target.

The induction keeps the graph fixed and shrinks the set `W` of sites
whose properness is required.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)

/-- Properness on the alive sites `W` only. -/
def ProperOn (W : Finset V) (y : V → ℕ) : Prop :=
  (∀ v ∈ W, y v ∈ L v) ∧ ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → y u ≠ y v

variable {G L}

theorem properOn_univ_iff (y : V → ℕ) : ProperOn G L univ y ↔ y ∈ Ω G L := by
  rw [mem_Ω_iff]
  unfold ProperOn IsProper
  simp only [mem_univ, forall_const]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem brute_properOn_mono {W W' : Finset V} (h : W' ⊆ W) {y : V → ℕ}
    (hy : ProperOn G L W y) : ProperOn G L W' y :=
  ⟨fun v hv => hy.1 v (h hv), fun u hu v hv huv => hy.2 u (h hu) v (h hv) huv⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem brute_properOn_congr {W : Finset V} {y z : V → ℕ}
    (hy : ProperOn G L W y) (hyz : ∀ v ∈ W, y v = z v) : ProperOn G L W z := by
  refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · rw [← hyz v hv]; exact hy.1 v hv
  · rw [← hyz u hu, ← hyz v hv]; exact hy.2 u hu v hv huv

omit [Fintype V] [DecidableRel G.Adj] in
private theorem brute_update_proper {W : Finset V} {s : V} (hs : s ∈ W) {y : V → ℕ} {κ : ℕ}
    (hy : ProperOn G L (W.erase s) y) (hκ : κ ∈ L s)
    (hn : ∀ w, G.Adj s w → y w ≠ κ) : ProperOn G L W (Function.update y s κ) := by
  refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · by_cases hvs : v = s
    · subst hvs; rw [Function.update_self]; exact hκ
    · rw [Function.update_of_ne hvs]; exact hy.1 v (mem_erase.2 ⟨hvs, hv⟩)
  · by_cases hus : u = s
    · subst hus
      have hvs : v ≠ u := (G.ne_of_adj huv).symm
      rw [Function.update_self, Function.update_of_ne hvs]
      exact (hn v huv).symm
    · by_cases hvs : v = s
      · subst hvs
        rw [Function.update_self, Function.update_of_ne hus]
        exact hn u huv.symm
      · rw [Function.update_of_ne hus, Function.update_of_ne hvs]
        exact hy.2 u (mem_erase.2 ⟨hus, hu⟩) v (mem_erase.2 ⟨hvs, hv⟩) huv

omit [Fintype V] in
private theorem brute_update_off {S : Finset V} {s : V} (hs : s ∈ S) {x y : V → ℕ} (κ : ℕ)
    (hy : ∀ v ∉ S, y v = x v) : ∀ v ∉ S, Function.update y s κ v = x v := by
  intro v hv
  have hvs : v ≠ s := fun h => hv (h ▸ hs)
  rw [Function.update_of_ne hvs]
  exact hy v hv

/-- Lifting a walk on `W.erase s` to a walk on `W`, moving `s` out of the way
before each step. -/
private theorem brute_lift (hL : ∀ v, G.degree v + 2 ≤ (L v).card) {W S : Finset V} {s : V}
    (hsW : s ∈ W) (hsS : s ∈ S) (x : V → ℕ) :
    ∀ (rest : List (V → ℕ)) (y0 : V → ℕ) (κ : ℕ), (y0 :: rest).IsChain OneSite →
      (∀ y ∈ y0 :: rest, ProperOn G L (W.erase s) y ∧ ∀ v ∉ S, y v = x v) →
      ProperOn G L W (Function.update y0 s κ) →
      ∃ (l : List (V → ℕ)) (κ' : ℕ), l.head? = some (Function.update y0 s κ) ∧
        l.getLast? = (y0 :: rest).getLast?.map (fun y => Function.update y s κ') ∧
        l.length + 1 ≤ 2 * (rest.length + 1) ∧ l.IsChain OneSite ∧
        ∀ y ∈ l, ProperOn G L W y ∧ ∀ v ∉ S, y v = x v := by
  intro rest
  induction rest with
  | nil =>
    intro y0 κ _ hall hy0
    refine ⟨[Function.update y0 s κ], κ, rfl, rfl, by simp, List.isChain_singleton _, ?_⟩
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact ⟨hy0, brute_update_off hsS κ (hall y0 (by simp)).2⟩
  | cons y1 rest ih =>
    intro y0 κ hch hall hy0
    rw [List.isChain_cons_cons] at hch
    obtain ⟨⟨w, hw⟩, hch'⟩ := hch
    have hcard : ((G.neighborFinset s).image y0 ∪ {y1 w}).card < (L s).card := by
      calc _ ≤ ((G.neighborFinset s).image y0).card + ({y1 w} : Finset ℕ).card :=
            card_union_le _ _
        _ ≤ G.degree s + 1 := by
          rw [card_singleton]
          gcongr
          exact card_image_le.trans (G.card_neighborFinset_eq_degree s).le
        _ < (L s).card := by have := hL s; omega
    obtain ⟨κ1, hκ1L, hκ1N⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hn0 : ∀ u, G.Adj s u → y0 u ≠ κ1 := by
      intro u hu h
      apply hκ1N
      rw [mem_union]; left
      exact mem_image.2 ⟨u, (G.mem_neighborFinset s u).2 hu, h⟩
    have hn1 : ∀ u, G.Adj s u → y1 u ≠ κ1 := by
      intro u hu h
      apply hκ1N
      rw [mem_union]
      by_cases huw : u = w
      · right; subst huw; rw [mem_singleton]; exact h.symm
      · left; exact mem_image.2 ⟨u, (G.mem_neighborFinset s u).2 hu, (hw u huw).trans h⟩
    have hall' : ∀ y ∈ y1 :: rest, ProperOn G L (W.erase s) y ∧ ∀ v ∉ S, y v = x v :=
      fun y hy => hall y (List.mem_cons_of_mem _ hy)
    have hy1 : ProperOn G L W (Function.update y1 s κ1) :=
      brute_update_proper hsW (hall' y1 (by simp)).1 hκ1L hn1
    have hy0' : ProperOn G L W (Function.update y0 s κ1) :=
      brute_update_proper hsW (hall y0 (by simp)).1 hκ1L hn0
    obtain ⟨l, κ', hh, hl, hlen, hc, hm⟩ := ih y1 κ1 hch' hall' hy1
    obtain ⟨l', rfl⟩ : ∃ l', l = Function.update y1 s κ1 :: l' := by
      cases l with
      | nil => simp at hh
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact ⟨t, by rw [hh]⟩
    refine ⟨Function.update y0 s κ :: Function.update y0 s κ1 :: Function.update y1 s κ1 :: l',
      κ', rfl, ?_, ?_, ?_, ?_⟩
    · simp only [List.getLast?_cons_cons] at hl ⊢
      exact hl
    · simp only [List.length_cons] at hlen ⊢
      omega
    · rw [List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨⟨s, fun u hu => ?_⟩, ⟨w, fun u hu => ?_⟩, hc⟩
      · rw [Function.update_of_ne hu, Function.update_of_ne hu]
      · by_cases hus : u = s
        · subst hus; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hus, Function.update_of_ne hus]
          exact hw u hu
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hy0, brute_update_off hsS κ (hall y0 (by simp)).2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hy0', brute_update_off hsS κ1 (hall y0 (by simp)).2⟩
      exact hm y hy

private theorem brute_walk_aux (hL : ∀ v, G.degree v + 2 ≤ (L v).card) (S : Finset V) :
    ∀ (W : Finset V) (x x' : V → ℕ), S ⊆ W → ProperOn G L W x → ProperOn G L W x' →
    (∀ v ∉ S, x v = x' v) →
    ∃ p : List (V → ℕ), p.head? = some x ∧ p.getLast? = some x' ∧ p.length ≤ 2 ^ S.card ∧
      p.IsChain OneSite ∧ ∀ y ∈ p, ProperOn G L W y ∧ ∀ v ∉ S, y v = x v := by
  induction S using Finset.induction_on with
  | empty =>
    intro W x x' _ hx _ hS
    have : x = x' := funext fun v => hS v (notMem_empty v)
    subst this
    refine ⟨[x], rfl, rfl, by simp, List.isChain_singleton _, fun y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact ⟨hx, fun _ _ => rfl⟩
  | insert s S' hs ih =>
    intro W x x' hSW hx hx' hS
    have hsW : s ∈ W := hSW (mem_insert_self s S')
    have hS'W : S' ⊆ W.erase s := fun v hv =>
      mem_erase.2 ⟨fun h => hs (h ▸ hv), hSW (mem_insert_of_mem hv)⟩
    have hxW' : ProperOn G L (W.erase s) x := brute_properOn_mono (erase_subset s W) hx
    have hx''W' : ProperOn G L (W.erase s) (Function.update x' s (x s)) :=
      brute_properOn_congr (brute_properOn_mono (erase_subset s W) hx')
        (fun v hv => (Function.update_of_ne (ne_of_mem_erase hv) _ _).symm)
    have hS' : ∀ v ∉ S', x v = Function.update x' s (x s) v := by
      intro v hv
      by_cases hvs : v = s
      · subst hvs; rw [Function.update_self]
      · rw [Function.update_of_ne hvs]
        exact hS v (by simp [hvs, hv])
    obtain ⟨p', hh, hl, hlen, hc, hm⟩ := ih (W.erase s) x _ hS'W hxW' hx''W' hS'
    obtain ⟨rest, rfl⟩ : ∃ rest, p' = x :: rest := by
      cases p' with
      | nil => simp at hh
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact ⟨t, by rw [hh]⟩
    have hm' : ∀ y ∈ x :: rest, ProperOn G L (W.erase s) y ∧ ∀ v ∉ insert s S', y v = x v :=
      fun y hy => ⟨(hm y hy).1, fun v hv => (hm y hy).2 v (fun h => hv (mem_insert_of_mem h))⟩
    obtain ⟨l, κ', lh, ll, llen, lc, lm⟩ := brute_lift hL hsW (mem_insert_self s S') x rest x
      (x s) hc hm' (by rw [Function.update_eq_self]; exact hx)
    rw [Function.update_eq_self] at lh
    rw [hl, Option.map_some, Function.update_idem] at ll
    refine ⟨l ++ [x'], ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append, lh]; rfl
    · rw [List.getLast?_append]; rfl
    · rw [List.length_append, List.length_singleton, card_insert_of_notMem hs, pow_succ]
      simp only [List.length_cons] at hlen
      omega
    · rw [List.isChain_append]
      refine ⟨lc, List.isChain_singleton _, fun a ha b hb => ?_⟩
      rw [ll, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha hb
      exact ⟨s, fun u hu => Function.update_of_ne hu _ _⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact lm y hy
      · rw [List.mem_singleton] at hy
        subst hy
        exact ⟨hx', fun v hv => (hS v hv).symm⟩

/-- The generalised brute-force walk, by induction on `S` with `W` varying. -/
theorem brute_walk (hL : ∀ v, G.degree v + 2 ≤ (L v).card) (S W : Finset V) (hSW : S ⊆ W)
    {x x' : V → ℕ} (hx : ProperOn G L W x) (hx' : ProperOn G L W x')
    (hS : ∀ v ∉ S, x v = x' v) :
    ∃ p : List (V → ℕ), p.head? = some x ∧ p.getLast? = some x' ∧ p.length ≤ 2 ^ S.card ∧
      p.IsChain OneSite ∧ ∀ y ∈ p, ProperOn G L W y ∧ ∀ v ∉ S, y v = x v :=
  brute_walk_aux hL S W x x' hSW hx hx' hS

/-- Brute-force route on the full space. -/
theorem brute_route (hL : ∀ v, G.degree v + 2 ≤ (L v).card) (S : Finset V) {x x' : V → ℕ}
    (hx : x ∈ Ω G L) (hx' : x' ∈ Ω G L) (hS : ∀ v ∉ S, x v = x' v) :
    ∃ p : List (V → ℕ), IsRoute G L x x' p ∧ p.length ≤ 2 ^ S.card ∧
      ∀ y ∈ p, ∀ v ∉ S, y v = x v := by
  obtain ⟨p, hh, hl, hlen, hc, hm⟩ := brute_walk hL S univ (subset_univ S)
    ((properOn_univ_iff x).2 hx) ((properOn_univ_iff x').2 hx') hS
  exact ⟨p, ⟨hh, hl, fun y hy => (properOn_univ_iff y).1 (hm y hy).1, hc⟩, hlen,
    fun y hy => (hm y hy).2⟩

end Endpoint.External
