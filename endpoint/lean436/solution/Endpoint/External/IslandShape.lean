import Endpoint.External.IslandRoute

/-! # Shape of one tree inversion

For an oriented inversion `(x, x')` of the full space let `T` be its
changed set and `r ∈ T` a root, `a = x r`, `b = x' r`. Every changed site
interchanges `a` and `b`, the two colour classes inside `T` are
independent, `T` induces a connected graph, and every neighbour of `T`
outside `T` avoids both names in `x` (and in `x'`, where it is unchanged).

Two uniqueness statements serve the decoding: a proper two-colouring of a
connected set is fixed by its value at one site, and a connected set
closed under adjacency inside a colour set is the component of any of
its sites.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
variable {x x' : V → ℕ}

theorem inv_proper (he : (x, x') ∈ Inv G L) : x ∈ Ω G L ∧ x' ∈ Ω G L :=
  (mem_Inv.mp he).1

theorem inv_connected (he : (x, x') ∈ Inv G L) :
    (G.induce (↑(changed univ x x') : Set V)).Connected :=
  (mem_Inv.mp he).2.1.connected

theorem inv_nonempty (he : (x, x') ∈ Inv G L) : (changed univ x x').Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := (inv_connected he).nonempty
  exact ⟨v, hv⟩

omit [DecidableEq V] in
theorem inv_ne {v : V} (hv : v ∈ changed univ x x') : x v ≠ x' v :=
  (mem_filter.mp hv).2

omit [DecidableEq V] in
theorem inv_agree {v : V} (hv : v ∉ changed univ x x') : x v = x' v := by
  by_contra h
  exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Every changed site interchanges the two names read at the root. -/
theorem inv_swap (he : (x, x') ∈ Inv G L) {r v : V} (hr : r ∈ changed univ x x')
    (hv : v ∈ changed univ x x') :
    (x v = x r ∧ x' v = x' r) ∨ (x v = x' r ∧ x' v = x r) :=
  (mem_Inv.mp he).2.2 r hr v hv

/-- Sites of `T` with the same name in `x` are not adjacent. -/
theorem inv_indep (he : (x, x') ∈ Inv G L) {u v : V} (_hu : u ∈ changed univ x x')
    (_hv : v ∈ changed univ x x') (huv : x u = x v) : ¬ G.Adj u v := by
  intro h
  exact ((mem_Ω_iff G L x).mp (inv_proper he).1).2 u v h huv

/-- A neighbour of `T` outside `T` avoids both names. -/
theorem inv_outside (he : (x, x') ∈ Inv G L) {r v w : V} (hr : r ∈ changed univ x x')
    (hv : v ∈ changed univ x x') (hw : w ∉ changed univ x x') (hvw : G.Adj v w) :
    x w ≠ x r ∧ x w ≠ x' r := by
  have hxw : x w = x' w := inv_agree hw
  have h1 : x v ≠ x w := ((mem_Ω_iff G L x).mp (inv_proper he).1).2 v w hvw
  have h2 : x' v ≠ x' w := ((mem_Ω_iff G L x').mp (inv_proper he).2).2 v w hvw
  rcases inv_swap he hr hv with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨fun h => h1 (e1.trans h.symm), fun h => h2 (e2.trans (h.symm.trans hxw))⟩
  · exact ⟨fun h => h2 (e2.trans (h.symm.trans hxw)), fun h => h1 (e1.trans h.symm)⟩

private theorem shape_walk_adj {W : Type*} {H : SimpleGraph W} :
    ∀ {a b : W} (_ : H.Walk a b), a ≠ b → ∃ c, H.Adj a c
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h _, _ => ⟨_, h⟩

/-- A changed set with at least two sites uses both names in `x`. -/
theorem inv_other (he : (x, x') ∈ Inv G L) (h2 : 2 ≤ (changed univ x x').card) {r : V}
    (hr : r ∈ changed univ x x') : ∃ v ∈ changed univ x x', x v = x' r := by
  obtain ⟨u, hu, hur⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two h2) r
  obtain ⟨p⟩ := (inv_connected he).preconnected ⟨r, hr⟩ ⟨u, hu⟩
  obtain ⟨⟨w, hw⟩, hadj⟩ := shape_walk_adj p (fun h => hur (congrArg Subtype.val h).symm)
  have hadj' : G.Adj r w := hadj
  have hne : x r ≠ x w := ((mem_Ω_iff G L x).mp (inv_proper he).1).2 r w hadj'
  refine ⟨w, hw, ?_⟩
  rcases inv_swap he hr hw with ⟨e1, _⟩ | ⟨e1, _⟩
  · exact absurd e1.symm hne
  · exact e1

/-- The changed set has at most `E + 2` sites, one class at most `E + 1`. -/
theorem inv_card_le (he : (x, x') ∈ Inv G L) {r : V} (hr : r ∈ changed univ x x') :
    (changed univ x x').card ≤ (Fintype.card V - (univ.image x).card) + 2 := by
  set S : Finset V := univ.filter fun v => x v = x r ∨ x v = x' r with hS
  have hT : changed univ x x' ⊆ S := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases inv_swap he hr hv with ⟨e1, _⟩ | ⟨e1, _⟩
    · exact Or.inl e1
    · exact Or.inr e1
  have him : univ.image x ⊆ insert (x r) (insert (x' r) (Sᶜ.image x)) := by
    intro c hc
    obtain ⟨v, -, rfl⟩ := mem_image.mp hc
    by_cases hv : v ∈ S
    · rcases (mem_filter.mp hv).2 with h | h
      · rw [h]; exact mem_insert_self _ _
      · rw [h]; exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_compl.mpr hv)))
  have c1 := card_le_card hT
  have c2 := card_le_card him
  have c3 : (insert (x r) (insert (x' r) (Sᶜ.image x))).card ≤ (Sᶜ.image x).card + 2 := by
    refine (card_insert_le _ _).trans ?_
    have := card_insert_le (x' r) (Sᶜ.image x)
    omega
  have c4 : (Sᶜ.image x).card ≤ Sᶜ.card := card_image_le
  have c5 : S.card + Sᶜ.card = Fintype.card V := card_add_card_compl S
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A proper two-colouring of a connected set is determined by one value. -/
theorem twoColour_unique {T : Finset V} (hc : (G.induce (↑T : Set V)).Connected)
    {y₁ y₂ : V → ℕ} {a b : ℕ}
    (h₁ : ∀ v ∈ T, y₁ v = a ∨ y₁ v = b) (h₂ : ∀ v ∈ T, y₂ v = a ∨ y₂ v = b)
    (p₁ : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → y₁ u ≠ y₁ v)
    (p₂ : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → y₂ u ≠ y₂ v)
    {r : V} (hr : r ∈ T) (he : y₁ r = y₂ r) : ∀ v ∈ T, y₁ v = y₂ v := by
  intro v hv
  let D := (↑T : Set V)
  have hrt : Relation.ReflTransGen (G.induce D).Adj (⟨r, hr⟩ : D) (⟨v, hv⟩ : D) :=
    (SimpleGraph.reachable_iff_reflTransGen ..).mp (hc.preconnected _ _)
  suffices h : ∀ k : D, Relation.ReflTransGen (G.induce D).Adj (⟨r, hr⟩ : D) k →
      y₁ k = y₂ k from h _ hrt
  intro k hk
  induction hk with
  | refl => exact he
  | @tail c d _ hcd ih =>
    have hcd' : G.Adj (c : V) d := hcd
    have n1 := p₁ c c.property d d.property hcd'
    have n2 := p₂ c c.property d d.property hcd'
    have a1 := h₁ d d.property
    have a2 := h₂ d d.property
    have a3 := h₁ c c.property
    omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem shape_sub {P : Finset ℕ} {y : V → ℕ} {S₁ S₂ : Finset V} {r : V}
    (hr₁ : r ∈ S₁) (hr₂ : r ∈ S₂)
    (hc₁ : (G.induce (↑S₁ : Set V)).Connected)
    (hs₁ : ∀ v ∈ S₁, y v ∈ P)
    (hcl₂ : ∀ v ∈ S₂, ∀ w, w ∉ S₂ → G.Adj v w → y w ∉ P) : S₁ ⊆ S₂ := by
  intro v hv
  let D := (↑S₁ : Set V)
  have hrt : Relation.ReflTransGen (G.induce D).Adj (⟨r, hr₁⟩ : D) (⟨v, hv⟩ : D) :=
    (SimpleGraph.reachable_iff_reflTransGen ..).mp (hc₁.preconnected _ _)
  suffices h : ∀ k : D, Relation.ReflTransGen (G.induce D).Adj (⟨r, hr₁⟩ : D) k →
      (k : V) ∈ S₂ from h _ hrt
  intro k hk
  induction hk with
  | refl => exact hr₂
  | @tail c d _ hcd ih =>
    have hcd' : G.Adj (c : V) d := hcd
    by_contra hd
    exact hcl₂ c ih d hd hcd' (hs₁ d d.property)

omit [Fintype V] [DecidableRel G.Adj] in
/-- A connected set inside a colour set and closed under adjacency within
it is determined by any of its sites. -/
theorem component_unique {P : Finset ℕ} {y : V → ℕ} {S₁ S₂ : Finset V} {r : V}
    (hr₁ : r ∈ S₁) (hr₂ : r ∈ S₂)
    (hc₁ : (G.induce (↑S₁ : Set V)).Connected) (hc₂ : (G.induce (↑S₂ : Set V)).Connected)
    (hs₁ : ∀ v ∈ S₁, y v ∈ P) (hs₂ : ∀ v ∈ S₂, y v ∈ P)
    (hcl₁ : ∀ v ∈ S₁, ∀ w, w ∉ S₁ → G.Adj v w → y w ∉ P)
    (hcl₂ : ∀ v ∈ S₂, ∀ w, w ∉ S₂ → G.Adj v w → y w ∉ P) : S₁ = S₂ :=
  Subset.antisymm (shape_sub hr₁ hr₂ hc₁ hs₁ hcl₂) (shape_sub hr₂ hr₁ hc₂ hs₂ hcl₁)

end Endpoint.External
