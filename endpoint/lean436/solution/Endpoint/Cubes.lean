import Endpoint.Tree

/-! # Orientation cubes of active two-color tree components -/

open Finset ColoringFiveQuarters

namespace Endpoint.Pinning

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (s : Finset V) (σ : V → C)

/-- A decomposition of the directed tree inversions by marked Boolean cube edges. -/
structure OrientationCubes where
  J : Type (max u v)
  I : J → Type u
  [fj : Fintype J]
  [fi : ∀ j, Fintype (I j)]
  [di : ∀ j, DecidableEq (I j)]
  name : ∀ j, I j ↪ Finset V
  lift : ∀ j, (I j → Bool) → ↥(pinned G L s σ)
  nonempty : ∀ j i, (name j i).Nonempty
  energy : ∀ (f : (V → C) → ℝ) (d : Finset V),
    (∑ e ∈ inversions G L s σ with changed s e.1 e.2 = d, (f e.1 - f e.2) ^ 2) =
      ∑ j, ∑ i with name j i = d, ∑ x : I j → Bool,
        (f (lift j x).val - f (lift j (Function.update x i (!x i))).val) ^ 2

attribute [instance] OrientationCubes.fj OrientationCubes.fi OrientationCubes.di

namespace Cube

set_option linter.unusedSectionVars false

def Active (x : V → C) (a b : C) (d : Finset V) : Prop :=
  d ⊆ s ∧ (G.induce (↑d : Set V)).IsTree ∧
  (∀ i ∈ d, (x i = a ∨ x i = b) ∧ a ∈ L i ∧ b ∈ L i) ∧
  ∀ i ∈ d, ∀ j, G.Adj i j → (x j = a ∨ x j = b) → j ∈ d

noncomputable def trees (x : V → C) (a b : C) : Finset (Finset V) := by
  classical
  exact s.powerset.filter (Active G L s x a b)

variable {G L s σ} {x y : V → C} {a b : C} {d e : Finset V}

lemma mem_trees : d ∈ trees G L s x a b ↔ Active G L s x a b d := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1, h⟩⟩

lemma Active.ne (h : Active G L s x a b d) : d.Nonempty := by
  obtain ⟨i, hi⟩ := h.2.1.connected.nonempty
  exact ⟨i, hi⟩

lemma Active.sub (h : Active G L s x a b d) (k : Active G L s x a b e)
    {i : V} (hi : i ∈ d) (he : i ∈ e) : d ⊆ e := by
  intro j hj
  let D := (↑d : Set V)
  have r : Relation.ReflTransGen (G.induce D).Adj (⟨i,hi⟩ : D) (⟨j,hj⟩ : D) :=
    (SimpleGraph.reachable_iff_reflTransGen ..).mp (h.2.1.connected.preconnected _ _)
  suffices H : ∀ v : D, Relation.ReflTransGen (G.induce D).Adj (⟨i,hi⟩ : D) v →
      (v : V) ∈ e from H _ r
  intro v hv
  induction hv with
  | refl => exact he
  | @tail u v _ huv ih => exact k.2.2.2 _ ih _ huv (h.2.2.1 _ v.property).1

abbrev Index (G : SimpleGraph V) (L : V → Finset C) (s : Finset V)
    (x : V → C) (a b : C) := ↥(trees G L s x a b)

lemma act (D : Index G L s x a b) : Active G L s x a b D.val := mem_trees.mp D.property

noncomputable def orient (t : Index G L s x a b → Bool) (i : V) : C := by
  classical
  exact if ∃ D, i ∈ D.val ∧ t D = true then Equiv.swap a b (x i) else x i

lemma inside (t : Index G L s x a b → Bool) (D : Index G L s x a b)
    {i : V} (hi : i ∈ D.val) :
    orient t i = if t D then Equiv.swap a b (x i) else x i := by
  have he : (∃ E, i ∈ E.val ∧ t E = true) ↔ t D = true := by
    refine ⟨?_, fun h => ⟨D, hi, h⟩⟩
    rintro ⟨E, hi', hE⟩
    have : E = D := Subtype.ext (Subset.antisymm ((act E).sub (act D) hi' hi)
      ((act D).sub (act E) hi hi'))
    exact this ▸ hE
  simp only [orient, he]

lemma outside (t : Index G L s x a b → Bool) {i : V}
    (hi : ∀ D : Index G L s x a b, i ∉ D.val) : orient t i = x i := by
  simp [orient, hi]

lemma in_pair (t : Index G L s x a b → Bool) (i : V) :
    (orient t i = a ∨ orient t i = b) ↔ (x i = a ∨ x i = b) := by
  by_cases hi : ∃ D : Index G L s x a b, i ∈ D.val
  · obtain ⟨D, hi⟩ := hi
    rw [inside t D hi]
    rcases ((act D).2.2.1 _ hi).1 with h | h <;> cases hD : t D <;> simp [h]
  · push Not at hi
    rw [outside t hi]

lemma stable (t : Index G L s x a b → Bool) :
    trees G L s (orient t) a b = trees G L s x a b := by
  ext D
  simp only [mem_trees, Active, in_pair]

lemma legal (hx : x ∈ pinned G L s σ) (t : Index G L s x a b → Bool) :
    orient t ∈ pinned G L s σ := by
  obtain ⟨hΩ, hp⟩ := mem_filter.mp hx
  obtain ⟨hl, hn⟩ := (mem_Ω_iff ..).mp hΩ
  rw [pinned, mem_filter, mem_Ω_iff]
  have hb (i j : V) (hij : G.Adj i j) (D : Index G L s x a b) (hi : i ∈ D.val) :
      orient t i ≠ orient t j := by
    by_cases hj : x j = a ∨ x j = b
    · have hd := (act D).2.2.2 _ hi _ hij hj
      rw [inside t D hi, inside t D hd]
      split
      · exact (Equiv.swap a b).injective.ne (hn _ _ hij)
      · exact hn _ _ hij
    · intro h
      exact hj ((in_pair t j).mp (h ▸ (in_pair t i).mpr ((act D).2.2.1 _ hi).1))
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun i hi => ?_⟩
  · by_cases hi : ∃ D : Index G L s x a b, i ∈ D.val
    · obtain ⟨D, hi⟩ := hi
      obtain ⟨h, ha, hb⟩ := (act D).2.2.1 _ hi
      rcases (in_pair t i).mpr h with e | e <;> simp [e, ha, hb]
    · push Not at hi
      rw [outside t hi]; exact hl i
  · by_cases hi : ∃ D : Index G L s x a b, i ∈ D.val
    · obtain ⟨D, hi⟩ := hi
      exact hb i j hij D hi
    by_cases hj : ∃ D : Index G L s x a b, j ∈ D.val
    · obtain ⟨D, hj⟩ := hj
      exact (hb j i hij.symm D hj).symm
    push Not at hi hj
    rw [outside t hi, outside t hj]
    exact hn i j hij
  · rw [outside t (fun D h => hi ((act D).1 h)), hp i hi]

noncomputable def root (D : Index G L s x a b) : V := (act D).ne.choose

lemma root_mem (D : Index G L s x a b) : root D ∈ D.val := (act D).ne.choose_spec

lemma root_eq (D : Index G L s x a b) (E : Index G L s y a b) (h : D.val = E.val) :
    root D = root E := by
  unfold root
  exact (show ∀ (d e : Finset V) (hd : d.Nonempty) (he : e.Nonempty),
    d = e → hd.choose = he.choose by rintro d e hd he rfl; rfl) _ _ _ _ h

noncomputable def bits (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (s : Finset V)
    (x : V → C) (a b : C) (D : Index G L s x a b) : Bool := decide (x (root D) = b)

noncomputable def base (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (s : Finset V)
    (x : V → C) (a b : C) := orient (bits G L s x a b)

lemma canonical (t : Index G L s x a b → Bool) (hab : a ≠ b) :
    base G L s (orient t) a b = base G L s x a b := by
  funext i
  unfold base
  by_cases hi : ∃ D : Index G L s x a b, i ∈ D.val
  · obtain ⟨D, hi⟩ := hi
    let E : Index G L s (orient t) a b := ⟨D.val, (stable t).symm ▸ D.property⟩
    rw [inside _ E hi, inside (bits G L s x a b) D hi]
    unfold bits
    rw [root_eq E D rfl, inside t D (root_mem D), inside t D hi]
    rcases ((act D).2.2.1 _ (root_mem D)).1 with h|h <;>
      cases ht : t D <;> simp [hab, h]
  · push Not at hi
    have he : ∀ E : Index G L s (orient t) a b, i ∉ E.val :=
      fun E => hi ⟨E.val, (stable t) ▸ E.property⟩
    rw [outside _ he, outside _ hi, outside _ hi]

lemma recover (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (s : Finset V)
    (x : V → C) (a b : C) :
    ∃ t : Index G L s (base G L s x a b) a b → Bool, orient t = x := by
  let z := bits G L s x a b
  let m := fun E : Index G L s (orient z) a b =>
    (⟨E.val, (stable z) ▸ E.property⟩ : Index G L s x a b)
  change ∃ t : Index G L s (orient z) a b → Bool, orient t = x
  refine ⟨fun E => z (m E), ?_⟩
  funext i
  by_cases hi : ∃ E : Index G L s (orient z) a b, i ∈ E.val
  · obtain ⟨E, hi⟩ := hi
    rw [inside _ E hi, inside z (m E) hi]
    cases ht : z (m E) <;> simp
  · push Not at hi
    rw [outside _ hi, outside z (fun D => hi ⟨D.val, (stable z).symm ▸ D.property⟩)]

def toggle (t : Index G L s x a b → Bool) (D : Index G L s x a b) :=
  Function.update t D (!t D)

lemma on_toggle (t : Index G L s x a b → Bool) (D : Index G L s x a b)
    {i : V} (hi : i ∈ D.val) :
    (orient t i = a ∧ orient (toggle t D) i = b) ∨
    (orient t i = b ∧ orient (toggle t D) i = a) := by
  rw [inside t D hi, inside (toggle t D) D hi]
  rcases ((act D).2.2.1 _ hi).1 with h|h <;> cases ht : t D <;> simp [h, toggle, ht]

lemma change_toggle (hab : a ≠ b) (t : Index G L s x a b → Bool)
    (D : Index G L s x a b) : changed s (orient t) (orient (toggle t D)) = D.val := by
  ext i
  rw [changed, mem_filter]
  by_cases hi : i ∈ D.val
  · exact iff_of_true ⟨(act D).1 hi, by
      rcases on_toggle t D hi with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> exact (by tauto)⟩ hi
  have he : orient t i = orient (toggle t D) i := by
    by_cases h : ∃ E : Index G L s x a b, i ∈ E.val
    · obtain ⟨E, hE⟩ := h
      have hne : E ≠ D := by rintro rfl; contradiction
      rw [inside _ E hE, inside (toggle t D) E hE, toggle, Function.update_of_ne hne]
    · push Not at h
      rw [outside t h, outside (toggle t D) h]
  simp [he, hi]

lemma tree_toggle (hab : a ≠ b) (t : Index G L s x a b → Bool) (D : Index G L s x a b) :
    TreeFlip G s (orient t) (orient (toggle t D)) := by
  unfold TreeFlip
  rw [change_toggle hab]
  refine ⟨(act D).2.1, fun i hi j hj => ?_⟩
  rcases on_toggle t D hi with ⟨h,k⟩|⟨h,k⟩ <;>
    rcases on_toggle t D hj with ⟨l,m⟩|⟨l,m⟩ <;> simp [h,k,l,m]

noncomputable def pick (a b : C) : C :=
  (show ({a,b} : Finset C).Nonempty from ⟨a, by simp⟩).choose

lemma pick_comm (a b : C) : pick a b = pick b a := by
  unfold pick
  exact (show ∀ (d e : Finset C) (hd : d.Nonempty) (he : e.Nonempty),
    d = e → hd.choose = he.choose by rintro d e hd he rfl; rfl) _ _ _ _ (by ext; simp [or_comm])

lemma pick_mem (a b : C) : pick a b = a ∨ pick a b = b := by
  have h : pick a b ∈ ({a,b} : Finset C) :=
    (show ({a,b} : Finset C).Nonempty from ⟨a, by simp⟩).choose_spec
  simpa using h

variable (G L s σ)

noncomputable def catalog : Finset ((V → C) × C × C) := by
  classical
  let A := univ.biUnion L
  exact ((pinned G L s σ) ×ˢ (A ×ˢ A)).filter fun p =>
    p.2.1 ≠ p.2.2 ∧ pick p.2.1 p.2.2 = p.2.1 ∧ base G L s p.1 p.2.1 p.2.2 = p.1

abbrev J := ↥(catalog G L s σ)
abbrev I (j : J G L s σ) := Index G L s j.val.1 j.val.2.1 j.val.2.2
abbrev Edge := Σ j : J G L s σ, I G L s σ j × (I G L s σ j → Bool)

variable {G L s σ}

lemma spec (j : J G L s σ) : j.val.1 ∈ pinned G L s σ ∧ j.val.2.1 ≠ j.val.2.2 ∧
    pick j.val.2.1 j.val.2.2 = j.val.2.1 ∧ base G L s j.val.1 j.val.2.1 j.val.2.2 = j.val.1 := by
  classical
  have h := mem_filter.mp j.property
  exact ⟨(mem_product.mp h.1).1, h.2⟩

noncomputable def edge (p : Edge G L s σ) : (V → C) × (V → C) :=
  (orient p.2.2, orient (toggle p.2.2 p.2.1))

lemma edge_mem (p : Edge G L s σ) : edge p ∈ inversions G L s σ := by
  have h := spec p.1
  exact mem_inversions.mpr ⟨⟨legal h.1 _, legal h.1 _⟩, tree_toggle h.2.1 _ _⟩

lemma edge_changed (p : Edge G L s σ) :
    changed s (edge p).1 (edge p).2 = p.2.1.val :=
  change_toggle (spec p.1).2.1 _ _

lemma same_index {p q : Edge G L s σ} (h : edge p = edge q) : p.1 = q.1 := by
  have hd := (edge_changed p).symm.trans ((congrArg
    (fun e : (V → C) × (V → C) => changed s e.1 e.2) h).trans (edge_changed q))
  obtain ⟨i, hi⟩ := (act p.2.1).ne
  have hq : i ∈ q.2.1.val := hd ▸ hi
  have key (r : Edge G L s σ) (hr : i ∈ r.2.1.val) :
      r.1.val.2.1 = pick ((edge r).1 i) ((edge r).2 i) ∧
      (r.1.val.2.1 = (edge r).1 i ∧ r.1.val.2.2 = (edge r).2 i ∨
       r.1.val.2.1 = (edge r).2 i ∧ r.1.val.2.2 = (edge r).1 i) := by
    have hp := (spec r.1).2.2.1
    unfold edge
    dsimp only
    rcases on_toggle r.2.2 r.2.1 hr with ⟨u,v⟩ | ⟨u,v⟩
    · simp [u,v,hp]
    · rw [u,v,pick_comm,hp]; simp
  have h₁ := key p hi
  rw [h] at h₁
  have h₂ := key q hq
  have ha := h₁.1.trans h₂.1.symm
  have hb : p.1.val.2.2 = q.1.val.2.2 := by
    rcases h₁.2 with ⟨_,_⟩|⟨_,_⟩ <;> rcases h₂.2 with ⟨_,_⟩|⟨_,_⟩ <;> grind
  have rep (r : Edge G L s σ) :
      base G L s (edge r).1 r.1.val.2.1 r.1.val.2.2 = r.1.val.1 :=
    (canonical r.2.2 (spec r.1).2.1).trans (spec r.1).2.2.2
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ha hb))
  rw [← rep p, ← rep q, h, ha, hb]

lemma edge_inj : Function.Injective (edge (G := G) (L := L) (s := s) (σ := σ)) := by
  rintro ⟨j,D,t⟩ ⟨k,E,u⟩ h
  obtain rfl : j = k := same_index h
  have h' := congrArg (fun e : (V → C) × (V → C) => changed s e.1 e.2) h
  rw [edge_changed, edge_changed] at h'
  obtain rfl : D = E := Subtype.ext h'
  have ht : orient t = orient u := congrArg Prod.fst h
  have : t = u := by
    funext F
    obtain ⟨i, hi⟩ := (act F).ne
    have hi' := congrFun ht i
    rw [inside t F hi, inside u F hi] at hi'
    have hn := (spec j).2.1
    rcases ((act F).2.2.1 _ hi).1 with hi|hi <;>
      cases h₁ : t F <;> cases h₂ : u F <;> simp_all only [Bool.false_eq_true,
        if_false, if_true, Equiv.swap_apply_left, Equiv.swap_apply_right] <;> grind
  rw [this]

set_option maxHeartbeats 2000000 in
lemma edge_surj_pair (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ)
    (h : TreeFlip G s x y) (hab : a ≠ b) (hp : pick a b = a)
    (hc : ∀ i ∈ changed s x y, (x i = a ∧ y i = b) ∨ (x i = b ∧ y i = a)) :
    ∃ p : Edge G L s σ, edge p = (x,y) := by
  classical
  have hx' := (mem_Ω_iff ..).mp (mem_filter.mp hx).1
  have hy' := (mem_Ω_iff ..).mp (mem_filter.mp hy).1
  have hd : Active G L s x a b (changed s x y) := by
    refine ⟨filter_subset _ _, h.1, fun i hi => ?_, fun i hi j hij hj => ?_⟩
    · have h₁ := hx'.1 i
      have h₂ := hy'.1 i
      rcases hc i hi with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> rw [h₃] at h₁ <;>
        rw [h₄] at h₂ <;> simp [h₁,h₂,h₃]
    · have hn : x j ≠ y j := by
        have h₁ := hx'.2 _ _ hij
        have h₂ := hy'.2 _ _ hij
        rcases hc i hi with ⟨_,_⟩|⟨_,_⟩ <;> grind
      refine mem_filter.mpr ⟨?_,hn⟩
      by_contra hn'
      exact hn (((mem_filter.mp hx).2 j hn').trans ((mem_filter.mp hy).2 j hn').symm)
  obtain ⟨i,hi⟩ := hd.ne
  obtain ⟨_,ha,hb⟩ := hd.2.2.1 i hi
  let z := base G L s x a b
  have hz : z ∈ pinned G L s σ := legal hx _
  have hj : (z,a,b) ∈ catalog G L s σ :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hz, mem_product.mpr
      ⟨mem_biUnion.mpr ⟨i,mem_univ _,ha⟩,mem_biUnion.mpr ⟨i,mem_univ _,hb⟩⟩⟩,
        hab,hp,canonical (bits G L s x a b) hab⟩
  let j : J G L s σ := ⟨(z,a,b),hj⟩
  have he : changed s x y ∈ trees G L s z a b := by
    rw [show trees G L s z a b = trees G L s x a b from stable _]
    exact mem_trees.mpr hd
  let D : Index G L s z a b := ⟨_,he⟩
  obtain ⟨t, ht⟩ := recover G L s x a b
  have htree := tree_toggle hab t D
  rw [ht] at htree
  have hc' := on_toggle t D (i := i) hi
  rw [ht] at hc'
  refine ⟨⟨j,D,t⟩,Prod.ext ht ?_⟩
  change orient (toggle t D) = y
  exact treeFlip_unique hx (legal hz _) hy htree h (hd.1 hi)
    (by have := hc i hi; grind) (by have := hc i hi; grind)

lemma edge_surj {e} (h : e ∈ inversions G L s σ) : ∃ p : Edge G L s σ, edge p = e := by
  obtain ⟨x,y⟩ := e
  obtain ⟨⟨hx,hy⟩, hf⟩ := mem_inversions.mp h
  change TreeFlip G s x y at hf
  obtain ⟨i,hi⟩ := hf.1.connected.nonempty
  have hn := (mem_filter.mp hi).2
  rcases pick_mem (x i) (y i) with h₁|h₂
  · exact edge_surj_pair hx hy hf hn h₁ (hf.2 i hi)
  · exact edge_surj_pair hx hy hf hn.symm ((pick_comm ..).trans h₂)
      (fun j hj => (hf.2 i hi j hj).symm)

lemma sum_edge (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (s : Finset V) (σ : V → C) (F : (V → C) × (V → C) → ℝ) (d : Finset V) :
    (∑ e ∈ inversions G L s σ with changed s e.1 e.2 = d, F e) =
      ∑ j : J G L s σ, ∑ D : I G L s σ j with D.val = d,
        ∑ t : I G L s σ j → Bool, F (edge (G := G) (L := L) (s := s) (σ := σ) ⟨j,D,t⟩) := by
  classical
  have h : (∑ p : Edge G L s σ with p.2.1.val = d, F (edge p)) =
      ∑ e ∈ inversions G L s σ with changed s e.1 e.2 = d, F e := by
    refine sum_bij (fun p _ => edge p) ?_ (fun _ _ _ _ h => edge_inj h) ?_ (fun _ _ => rfl)
    · intro p hp
      exact mem_filter.mpr ⟨edge_mem p,(edge_changed p).trans (mem_filter.mp hp).2⟩
    · intro e he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp he
      obtain ⟨p,rfl⟩ := edge_surj h₁
      exact ⟨p,mem_filter.mpr ⟨mem_univ _,(edge_changed p).symm.trans h₂⟩,rfl⟩
  rw [← h, sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun D _ => ?_
  by_cases hd : D.val = d <;> simp [hd]

end Cube

open Cube in
/-- The canonical decomposition into all orientations of all active trees. -/
noncomputable def orientationCubes : OrientationCubes G L s σ where
  J := J G L s σ
  I := I G L s σ
  name := fun _ => ⟨Subtype.val,Subtype.val_injective⟩
  lift := fun j t => ⟨orient t,legal (spec j).1 t⟩
  nonempty := fun _ D => (act D).ne
  energy := fun f d => sum_edge G L s σ (fun e => (f e.1 - f e.2)^2) d
end Endpoint.Pinning
