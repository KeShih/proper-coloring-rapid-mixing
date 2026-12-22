import NoSpare.FlagCubes

/-! # Each flag instance inside the full instance

The modes of a flag instance are exactly the full modes with `req κ ⊆ B`,
with the same rows, coefficients, trees and masses. The forest curvature
inequality and the tree energy identity of the flag instance are restated
in terms of full modes. Only the spare factors depend on the flags.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Pinning Endpoint.Forest

namespace NoSpare.Flags

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ}

noncomputable section

set_option linter.unusedSectionVars false

namespace Embed

/-! ### Two lists with the same active trees -/

section Same

variable {L L' : V → Finset ℕ} {s : Finset V} {x : V → ℕ} {a b : ℕ}

/-- Tree indices of two lists with the same tree set. -/
def ie (h : Cube.trees G L s x a b = Cube.trees G L' s x a b) :
    Cube.Index G L s x a b ≃ Cube.Index G L' s x a b :=
  Equiv.subtypeEquivRight (fun d => by rw [h])

theorem orient_ie (h : Cube.trees G L s x a b = Cube.trees G L' s x a b)
    (t : Cube.Index G L s x a b → Bool) :
    Cube.orient t = Cube.orient (t ∘ (ie h).symm) := by
  funext i
  unfold Cube.orient
  have hiff : (∃ D : Cube.Index G L s x a b, i ∈ D.val ∧ t D = true) ↔
      (∃ E : Cube.Index G L' s x a b, i ∈ E.val ∧ (t ∘ (ie h).symm) E = true) := by
    constructor
    · rintro ⟨D, hD, ht⟩
      exact ⟨ie h D, hD, by simpa using ht⟩
    · rintro ⟨E, hE, ht⟩
      exact ⟨(ie h).symm E, hE, ht⟩
  by_cases hc : ∃ D : Cube.Index G L s x a b, i ∈ D.val ∧ t D = true
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

theorem root_ie (h : Cube.trees G L s x a b = Cube.trees G L' s x a b)
    (D : Cube.Index G L s x a b) : Cube.root D = Cube.root (ie h D) := by
  unfold Cube.root
  exact (show ∀ (d e : Finset V) (hd : d.Nonempty) (he : e.Nonempty),
    d = e → hd.choose = he.choose by rintro d e hd he rfl; rfl) _ _ _ _ rfl

theorem base_ie (h : Cube.trees G L s x a b = Cube.trees G L' s x a b) :
    Cube.base G L s x a b = Cube.base G L' s x a b := by
  unfold Cube.base
  rw [orient_ie h]
  congr 1

/-- Rows of a mode as functions of all assignments, by summing over its cube. -/
def R {σ : V → ℕ} (C : OrientationCubes G L s σ) (k : Walsh.Mode C) (y : V → ℕ) : ℝ :=
  ∑ t, if (C.lift k.1 t).val = y then Walsh.row k.2.val t else 0

theorem rows_R {σ : V → ℕ} (C : OrientationCubes G L s σ) (k : Walsh.Mode C)
    (z : ↥(pinned G L s σ)) : Walsh.rows C k z = R C k z.val := by
  unfold Walsh.rows Walsh.extend R
  rw [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : (C.lift k.1 t).val = z.val
  · rw [if_pos (Subtype.ext h), if_pos h]
  · rw [if_neg (fun h' => h (congrArg Subtype.val h')), if_neg h]

theorem R_zero {σ : V → ℕ} (C : OrientationCubes G L s σ) (k : Walsh.Mode C) {y : V → ℕ}
    (hy : y ∉ pinned G L s σ) : R C k y = 0 :=
  sum_eq_zero fun t _ => if_neg (fun (h : (C.lift k.1 t).val = y) => hy (h ▸ (C.lift k.1 t).property))

/-- A mask over the trees of a cube; its trees carry both colors. -/
theorem mask_colors {z : V → ℕ} (m : Walsh.Mask (Cube.Index G L s z a b)) :
    ∃ i, a ∈ L i ∧ b ∈ L i := by
  obtain ⟨D, _⟩ := m.property
  obtain ⟨i, hi⟩ := (Cube.act D).ne
  exact ⟨i, ((Cube.act D).2.2.1 i hi).2⟩

/-- Rows of a cube transported along equal tree sets. -/
theorem R_generic {z : V → ℕ} (h : Cube.trees G L s z a b = Cube.trees G L' s z a b)
    (m : Walsh.Mask (Cube.Index G L s z a b)) (y : V → ℕ) :
    (∑ t : Cube.Index G L' s z a b → Bool,
      if Cube.orient t = y then Walsh.row (Walsh.maskEquiv (ie h) m).val t else 0) =
    ∑ t : Cube.Index G L s z a b → Bool,
      if Cube.orient t = y then Walsh.row m.val t else 0 := by
  refine (Fintype.sum_equiv (Equiv.arrowCongr (ie h) (Equiv.refl Bool)) _ _ fun t => ?_).symm
  rw [orient_ie h t, Walsh.row_equiv (ie h) m.val t]
  rfl

theorem trees_generic {z : V → ℕ} (h : Cube.trees G L s z a b = Cube.trees G L' s z a b)
    (m : Walsh.Mask (Cube.Index G L s z a b)) :
    Walsh.marked (⟨Subtype.val, Subtype.val_injective⟩ : Cube.Index G L' s z a b ↪ Finset V)
      (Walsh.maskEquiv (ie h) m) =
    Walsh.marked (⟨Subtype.val, Subtype.val_injective⟩ : Cube.Index G L s z a b ↪ Finset V) m :=
  (Walsh.marked_equiv (ie h) _ _ (fun _ => rfl) m).symm

theorem mem_catalog {σ : V → ℕ} {z : V → ℕ} {i : V}
    (hz : z ∈ pinned G L s σ) (ha : a ∈ L i) (hb : b ∈ L i) (hab : a ≠ b)
    (hp : Cube.pick a b = a) (hbase : Cube.base G L s z a b = z) :
    (z, a, b) ∈ Cube.catalog G L s σ := by
  classical
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hz, mem_product.mpr
    ⟨mem_biUnion.mpr ⟨i, mem_univ _, ha⟩, mem_biUnion.mpr ⟨i, mem_univ _, hb⟩⟩⟩,
    hab, hp, hbase⟩

end Same

/-! ### Flag lists inside the full lists -/

section Flag

variable {B : Finset V}

theorem flag_sub (v : V) : flagList A p B v ⊆ fullList A p v := by
  intro c hc
  rcases mem_flagList.mp hc with ⟨rfl, _⟩ | hc
  · exact mem_fullList.mpr (Or.inl rfl)
  · exact mem_fullList.mpr (Or.inr hc)

/-- A color available somewhere in a flag instance is the blank only of flagged sites. -/
theorem blank_flag (hA : ∀ v, A v ⊆ range p) {c : ℕ} {i₀ : V}
    (h₀ : c ∈ flagList A p B i₀) (i : V) (hi : c = blank p i) : i ∈ B := by
  subst hi
  rcases mem_flagList.mp h₀ with ⟨he, hB⟩ | h₀
  · rwa [blank_injective p he]
  · exact absurd h₀ (blank_notMem hA i i₀)

theorem flag_of_full {c : ℕ} {i : V} (hc : ∀ i, c = blank p i → i ∈ B)
    (h : c ∈ fullList A p i) : c ∈ flagList A p B i := by
  rcases mem_fullList.mp h with h | h
  · exact mem_flagList.mpr (Or.inl ⟨h, hc i h⟩)
  · exact mem_flagList.mpr (Or.inr h)

theorem trees_eq_of {z : V → ℕ} {a b : ℕ} (ha : ∀ i, a = blank p i → i ∈ B)
    (hb : ∀ i, b = blank p i → i ∈ B) :
    Cube.trees G (flagList A p B) univ z a b = Cube.trees G (fullList A p) univ z a b := by
  ext d
  rw [Cube.mem_trees, Cube.mem_trees]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun i hi => ⟨(h3 i hi).1, flag_sub i (h3 i hi).2.1,
      flag_sub i (h3 i hi).2.2⟩, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun i hi => ⟨(h3 i hi).1, flag_of_full ha (h3 i hi).2.1,
      flag_of_full hb (h3 i hi).2.2⟩, h4⟩

theorem pinned_flag_full {σ z : V → ℕ} (h : z ∈ pinned G (flagList A p B) univ σ) :
    z ∈ pinned G (fullList A p) univ σ := by
  obtain ⟨hz, hp⟩ := mem_filter.mp h
  obtain ⟨hl, hn⟩ := (mem_Ω_iff ..).mp hz
  exact mem_filter.mpr ⟨(mem_Ω_iff ..).mpr ⟨fun v => flag_sub v (hl v), hn⟩, hp⟩

theorem pinned_full_flag {σ z : V → ℕ} (h : z ∈ pinned G (fullList A p) univ σ)
    (hb : ∀ i, z i = blank p i → i ∈ B) : z ∈ pinned G (flagList A p B) univ σ := by
  obtain ⟨hz, hp⟩ := mem_filter.mp h
  obtain ⟨hl, hn⟩ := (mem_Ω_iff ..).mp hz
  refine mem_filter.mpr ⟨(mem_Ω_iff ..).mpr ⟨fun v => ?_, hn⟩, hp⟩
  rcases mem_fullList.mp (hl v) with h | h
  · exact mem_flagList.mpr (Or.inl ⟨h, hb v h⟩)
  · exact mem_flagList.mpr (Or.inr h)

theorem blanks_of_flag (hA : ∀ v, A v ⊆ range p) {σ z : V → ℕ}
    (h : z ∈ pinned G (flagList A p B) univ σ) (i : V) (hi : z i = blank p i) : i ∈ B :=
  blank_flag hA (((mem_Ω_iff ..).mp (mem_filter.mp h).1).1 i) i hi

end Flag

/-! ### The embedding of flag modes into full modes -/

section Modes

variable {B : Finset V}

theorem tree_eq_mk (hA : ∀ v, A v ⊆ range p) {z : V → ℕ} {a b : ℕ}
    (m : Walsh.Mask (Cube.Index G (flagList A p B) univ z a b)) :
    Cube.trees G (flagList A p B) univ z a b = Cube.trees G (fullList A p) univ z a b := by
  obtain ⟨i, ha, hb⟩ := mask_colors m
  exact trees_eq_of (blank_flag hA ha) (blank_flag hA hb)

theorem jmem_mk (hA : ∀ v, A v ⊆ range p) {z : V → ℕ} {a b : ℕ}
    (hj : (z, a, b) ∈ Cube.catalog G (flagList A p B) univ (blank p))
    (m : Walsh.Mask (Cube.Index G (flagList A p B) univ z a b)) :
    (z, a, b) ∈ Cube.catalog G (fullList A p) univ (blank p) := by
  have hs := Cube.spec (⟨(z, a, b), hj⟩ : Cube.J G (flagList A p B) univ (blank p))
  have hz : z ∈ pinned G (flagList A p B) univ (blank p) := hs.1
  have hab : a ≠ b := hs.2.1
  have hp : Cube.pick a b = a := hs.2.2.1
  have hbase : Cube.base G (flagList A p B) univ z a b = z := hs.2.2.2
  obtain ⟨i, ha, hb⟩ := mask_colors m
  exact mem_catalog (pinned_flag_full hz) (flag_sub i ha) (flag_sub i hb) hab hp
    ((base_ie (tree_eq_mk hA m)).symm.trans hbase)

theorem jmem_back {z : V → ℕ} {a b : ℕ}
    (hj : (z, a, b) ∈ Cube.catalog G (fullList A p) univ (blank p))
    (m : Walsh.Mask (Cube.Index G (fullList A p) univ z a b))
    (ha : ∀ i, a = blank p i → i ∈ B) (hb : ∀ i, b = blank p i → i ∈ B)
    (hzB : ∀ i, z i = blank p i → i ∈ B) :
    (z, a, b) ∈ Cube.catalog G (flagList A p B) univ (blank p) := by
  have hs := Cube.spec (⟨(z, a, b), hj⟩ : Cube.J G (fullList A p) univ (blank p))
  have hz : z ∈ pinned G (fullList A p) univ (blank p) := hs.1
  have hab : a ≠ b := hs.2.1
  have hp : Cube.pick a b = a := hs.2.2.1
  have hbase : Cube.base G (fullList A p) univ z a b = z := hs.2.2.2
  obtain ⟨i, ha', hb'⟩ := mask_colors m
  exact mem_catalog (pinned_full_flag hz hzB) (flag_of_full ha ha') (flag_of_full hb hb') hab hp
    ((base_ie (trees_eq_of (G := G) (z := z) ha hb)).trans hbase)

/-- A flag mode as a full mode: same cube, same marked trees. -/
def emb (hA : ∀ v, A v ⊆ range p) : Walsh.Mode (cubes G A p B) → FMode G A p
  | ⟨⟨(z, a, b), hj⟩, m⟩ => ⟨⟨(z, a, b), jmem_mk hA hj m⟩, Walsh.maskEquiv (ie (tree_eq_mk hA m)) m⟩

theorem emb_mk (hA : ∀ v, A v ⊆ range p) {z : V → ℕ} {a b : ℕ}
    (hj : (z, a, b) ∈ Cube.catalog G (flagList A p B) univ (blank p))
    (m : Walsh.Mask (Cube.Index G (flagList A p B) univ z a b)) :
    emb hA (⟨⟨(z, a, b), hj⟩, m⟩ : Walsh.Mode (cubes G A p B)) =
      ⟨⟨(z, a, b), jmem_mk hA hj m⟩, Walsh.maskEquiv (ie (tree_eq_mk hA m)) m⟩ := rfl

theorem req_emb (hA : ∀ v, A v ⊆ range p) (k : Walsh.Mode (cubes G A p B)) :
    req G A p (emb hA k) ⊆ B := by
  rcases k with ⟨⟨⟨z, a, b⟩, hj⟩, m⟩
  rw [emb_mk hA hj m]
  have hz : z ∈ pinned G (flagList A p B) univ (blank p) :=
    (Cube.spec (⟨(z, a, b), hj⟩ : Cube.J G (flagList A p B) univ (blank p))).1
  obtain ⟨i₀, ha, hb⟩ := mask_colors (z := z) (a := a) (b := b) m
  intro i hi
  simp only [req, priv, mem_union, mem_blanks, mem_filter, mem_univ, true_and] at hi
  rcases hi with h | h | h
  · exact blanks_of_flag hA hz i h
  · exact blank_flag hA ha i h
  · exact blank_flag hA hb i h

/-- A full mode requiring only flagged blanks as a flag mode. -/
def back : {κ : FMode G A p // req G A p κ ⊆ B} → Walsh.Mode (cubes G A p B)
  | ⟨⟨⟨(z, a, b), hj⟩, m⟩, hr⟩ =>
    ⟨⟨(z, a, b), jmem_back hj m
      (fun _ h => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)))
      (fun _ h => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)))
      (fun _ h => hr (mem_union_left _ (mem_blanks.mpr h)))⟩,
    (Walsh.maskEquiv (ie (trees_eq_of (G := G) (z := z)
      (fun _ h => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)))
      (fun _ h => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)))))).symm m⟩

theorem back_mk {z : V → ℕ} {a b : ℕ}
    (hj : (z, a, b) ∈ Cube.catalog G (fullList A p) univ (blank p))
    (m : Walsh.Mask (Cube.Index G (fullList A p) univ z a b))
    (hr : req G A p ⟨⟨(z, a, b), hj⟩, m⟩ ⊆ B)
    (hj' : (z, a, b) ∈ Cube.catalog G (flagList A p B) univ (blank p))
    (h : Cube.trees G (flagList A p B) univ z a b = Cube.trees G (fullList A p) univ z a b) :
    back ⟨⟨⟨(z, a, b), hj⟩, m⟩, hr⟩ =
      (⟨⟨(z, a, b), hj'⟩, (Walsh.maskEquiv (ie h)).symm m⟩ : Walsh.Mode (cubes G A p B)) :=
  rfl

def embEquiv (hA : ∀ v, A v ⊆ range p) (B : Finset V) :
    Walsh.Mode (cubes G A p B) ≃ {κ : FMode G A p // req G A p κ ⊆ B} where
  toFun k := ⟨emb hA k, req_emb hA k⟩
  invFun := back
  left_inv := by
    rintro ⟨⟨⟨z, a, b⟩, hj⟩, m⟩
    have h := tree_eq_mk hA (z := z) (a := a) (b := b) m
    have hj' := jmem_mk hA hj m
    have hr : req G A p ⟨⟨(z, a, b), hj'⟩, Walsh.maskEquiv (ie h) m⟩ ⊆ B := by
      rw [← emb_mk hA hj m]
      exact req_emb hA _
    have e : (⟨emb hA ⟨⟨(z, a, b), hj⟩, m⟩, req_emb hA _⟩ :
        {κ : FMode G A p // req G A p κ ⊆ B}) =
        ⟨⟨⟨(z, a, b), hj'⟩, Walsh.maskEquiv (ie h) m⟩, hr⟩ :=
      Subtype.ext (emb_mk hA hj m)
    show back ⟨emb hA ⟨⟨(z, a, b), hj⟩, m⟩, req_emb hA _⟩ = _
    rw [e, back_mk hj' _ hr hj h]
    exact congrArg (fun t => (⟨⟨(z, a, b), hj⟩, t⟩ : Walsh.Mode (cubes G A p B)))
      ((Walsh.maskEquiv (ie h)).symm_apply_apply m)
  right_inv := by
    rintro ⟨⟨⟨⟨z, a, b⟩, hj⟩, m⟩, hr⟩
    have ha : ∀ i, a = blank p i → i ∈ B :=
      fun i h => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩))
    have hb : ∀ i, b = blank p i → i ∈ B :=
      fun i h => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩))
    have hzB : ∀ i, z i = blank p i → i ∈ B :=
      fun i h => hr (mem_union_left _ (mem_blanks.mpr h))
    have h : Cube.trees G (flagList A p B) univ z a b =
        Cube.trees G (fullList A p) univ z a b := trees_eq_of ha hb
    have hj' := jmem_back hj m ha hb hzB
    apply Subtype.ext
    show emb hA (back ⟨⟨⟨(z, a, b), hj⟩, m⟩, hr⟩) = ⟨⟨(z, a, b), hj⟩, m⟩
    rw [back_mk hj m hr hj' h, emb_mk hA hj' _]
    exact congrArg (fun t => (⟨⟨(z, a, b), hj⟩, t⟩ : FMode G A p))
      ((Walsh.maskEquiv (ie h)).apply_symm_apply m)

theorem sum_emb (hA : ∀ v, A v ⊆ range p) (B : Finset V) (g : FMode G A p → ℝ) :
    ∑ k : Walsh.Mode (cubes G A p B), g (emb hA k) =
      ∑ κ, if req G A p κ ⊆ B then g κ else 0 := by
  rw [← sum_filter, sum_subtype (univ.filter fun κ => req G A p κ ⊆ B)
    (p := fun κ => req G A p κ ⊆ B) (fun κ => by simp) g]
  exact Fintype.sum_equiv (embEquiv hA B) _ _ (fun k => rfl)

theorem frow_R (κ : FMode G A p) (y : V → ℕ) : frow G A p κ y = R (full G A p) κ y := by
  unfold frow
  split_ifs with h
  · exact rows_R _ κ ⟨y, h⟩
  · exact (R_zero _ κ h).symm

theorem R_emb (hA : ∀ v, A v ⊆ range p) (k : Walsh.Mode (cubes G A p B)) (y : V → ℕ) :
    R (full G A p) (emb hA k) y = R (cubes G A p B) k y := by
  rcases k with ⟨⟨⟨z, a, b⟩, hj⟩, m⟩
  rw [emb_mk hA hj m]
  exact R_generic (tree_eq_mk hA m) m y

theorem coeff_emb (hA : ∀ v, A v ⊆ range p) (k : Walsh.Mode (cubes G A p B))
    (F : (V → ℕ) → ℝ) :
    fcoef G A p (emb hA k) F = coeff (Walsh.rows (cubes G A p B)) (fun z => F z.val) k := by
  unfold fcoef coeff
  simp_rw [frow_R, R_emb, rows_R]
  rw [sum_coe_sort (pinned G (flagList A p B) univ (blank p))
    (fun y => R (cubes G A p B) k y * F y)]
  symm
  refine sum_subset (fun y hy => ?_) (fun y _ hy => ?_)
  · rw [← pinned_full]
    exact pinned_flag_full hy
  · rw [R_zero _ k hy, zero_mul]

theorem trees_emb (hA : ∀ v, A v ⊆ range p) (k : Walsh.Mode (cubes G A p B)) :
    ftrees G A p (emb hA k) = Walsh.trees (cubes G A p B) k := by
  rcases k with ⟨⟨⟨z, a, b⟩, hj⟩, m⟩
  rw [emb_mk hA hj m]
  exact trees_generic (tree_eq_mk hA m) m

theorem mass_emb (hA : ∀ v, A v ⊆ range p) (k : Walsh.Mode (cubes G A p B)) (w : V → ℝ) :
    fmass G A p w (emb hA k) = Palette.mass G (flagList A p B) univ (blank p) w k := by
  unfold fmass Palette.mass
  exact (show ∀ (T T' : Finset (Finset V)) (hT : T.Nonempty) (hT' : T'.Nonempty), T = T' →
    T.inf' hT (fun D => ∑ v ∈ D, w v) = T'.inf' hT' (fun D => ∑ v ∈ D, w v) by
      rintro T T' hT hT' rfl; rfl) _ _ _ _ (trees_emb hA k)

end Modes

theorem fmass_wins {w : V → ℝ} {c : FMode G A p → Finset V}
    (hc : Wins (ftrees G A p) (fun d => ∑ i ∈ d, w i) c) (κ : FMode G A p) :
    fmass G A p w κ = ∑ i ∈ c κ, w i := by
  unfold fmass Palette.mass
  exact le_antisymm (inf'_le _ (hc κ).1) (le_inf' _ _ (hc κ).2)

theorem pinned_univ (L : V → Finset ℕ) (σ : V → ℕ) : pinned G L univ σ = Ω G L := by
  ext x; simp [pinned]

/-- The weighted forest curvature of `SpareOne.Coercivity`, on any pinned space. -/
theorem weighted_curv (L : V → Finset ℕ) (s : Finset V) (σ : V → ℕ)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Palette.Generic w)
    (c : Walsh.Mode (Palette.B G L s σ) → Finset V)
    (hc : Wins (Walsh.trees (Palette.B G L s σ)) (fun d => ∑ i ∈ d, w i) c)
    (f : ↥(pinned G L s σ) → ℝ) :
    cost (fun k => ∑ i ∈ c k, spare G L s σ i)
      (slow (Walsh.rows (Palette.B G L s σ)) (Palette.mass G L s σ w) f) ≤
    2 * ∑ x, (total (Walsh.rows (Palette.B G L s σ))
      (slow (Walsh.rows (Palette.B G L s σ)) (Palette.mass G L s σ w) f) x)^2 := by
  let Q := (univ.biUnion L) ∪ range 3
  have hQ : 3 ≤ Q.card := by
    simpa only [card_range] using card_le_card (show range 3 ⊆ Q from subset_union_right)
  have hsub : ∀ i, L i ⊆ Q := fun i _ hi =>
    mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  refine Palette.weighted_bound G L s σ w c f hQ hsub hc ?_ ?_
  · exact fun T hT e => double_energy.remaining.weighted G L s σ T e
      (mem_powersetCard.mp hT).2 w hw hg
  · exact fun _ _ _ _ hd => Palette.disjoint_mass G L s σ w f hd hw

end Embed

open Embed

/-- The weighted forest curvature inequality of the flag instance `B`, at generic masses. -/
theorem flag_curvature (hA : ∀ v, A v ⊆ range p) (B : Finset V) {w : V → ℝ}
    (hw : ∀ i, 0 < w i) (hg : Palette.Generic w) {c : FMode G A p → Finset V}
    (hc : Wins (ftrees G A p) (fun d => ∑ i ∈ d, w i) c) (F : (V → ℕ) → ℝ) :
    ∑ κ, (if req G A p κ ⊆ B then
      (∑ i ∈ c κ, (((flagList A p B i).card : ℝ) - G.degree i)) *
        (fcoef G A p κ F / fmass G A p w κ) ^ 2 else 0) ≤
    2 * ∑ x ∈ Ω G (flagList A p B),
      (∑ κ, if req G A p κ ⊆ B then
        frow G A p κ x * (fcoef G A p κ F / fmass G A p w κ) else 0) ^ 2 := by
  let L := flagList A p B
  let rows := Walsh.rows (cubes G A p B)
  let mass := Palette.mass G L univ (blank p) w
  let f : ↥(pinned G L univ (blank p)) → ℝ := fun z => F z.val
  have hc' : Wins (Walsh.trees (cubes G A p B)) (fun d => ∑ i ∈ d, w i)
      (fun k => c (emb hA k)) := fun k => by
    rw [← trees_emb hA k]
    exact hc (emb hA k)
  have h : cost (fun k => ∑ i ∈ c (emb hA k), spare G L univ (blank p) i)
      (slow rows mass f) ≤ 2 * ∑ x, (total rows (slow rows mass f) x) ^ 2 :=
    weighted_curv L univ (blank p) w hw hg _ hc' f
  have e1 : cost (fun k => ∑ i ∈ c (emb hA k), spare G L univ (blank p) i)
      (slow rows mass f) =
      ∑ k : Walsh.Mode (cubes G A p B), (∑ i ∈ c (emb hA k), (((flagList A p B i).card : ℝ) - G.degree i)) *
        (fcoef G A p (emb hA k) F / fmass G A p w (emb hA k)) ^ 2 := by
    unfold cost
    refine sum_congr rfl fun k _ => ?_
    simp only [slow, SimpleModes.spare_eq_degree, coeff_emb, mass_emb, rows, mass, f, L]
  have e2 (x : ↥(pinned G L univ (blank p))) :
      total rows (slow rows mass f) x =
      ∑ k : Walsh.Mode (cubes G A p B), frow G A p (emb hA k) x.val *
        (fcoef G A p (emb hA k) F / fmass G A p w (emb hA k)) := by
    unfold total
    refine sum_congr rfl fun k _ => ?_
    rw [frow_R, R_emb, ← rows_R, coeff_emb, mass_emb]
    rfl
  calc _ = ∑ k : Walsh.Mode (cubes G A p B), (∑ i ∈ c (emb hA k), (((flagList A p B i).card : ℝ) - G.degree i)) *
        (fcoef G A p (emb hA k) F / fmass G A p w (emb hA k)) ^ 2 :=
        (sum_emb hA B (fun κ => (∑ i ∈ c κ, (((flagList A p B i).card : ℝ) - G.degree i)) *
          (fcoef G A p κ F / fmass G A p w κ) ^ 2)).symm
    _ ≤ 2 * ∑ x, (total rows (slow rows mass f) x) ^ 2 := e1 ▸ h
    _ = _ := by
      congr 1
      simp_rw [e2]
      rw [sum_coe_sort (pinned G L univ (blank p)) (fun y => (∑ k : Walsh.Mode (cubes G A p B), frow G A p (emb hA k) y *
        (fcoef G A p (emb hA k) F / fmass G A p w (emb hA k))) ^ 2), pinned_univ]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_emb hA B (fun κ => frow G A p κ y * (fcoef G A p κ F / fmass G A p w κ))]

/-- The tree energy of the flag instance dominates its forest energy. -/
theorem flag_energy (hA : ∀ v, A v ⊆ range p) (B : Finset V) {w : V → ℝ}
    (hw : ∀ i, 0 < w i) {c : FMode G A p → Finset V}
    (hc : Wins (ftrees G A p) (fun d => ∑ i ∈ d, w i) c) (F : (V → ℕ) → ℝ) :
    4 * ∑ κ, (if req G A p κ ⊆ B then (fcoef G A p κ F) ^ 2 / fmass G A p w κ else 0) ≤
      ∑ e ∈ inversions G (flagList A p B) univ (blank p),
        (F e.1 - F e.2) ^ 2 / ∑ i ∈ changed univ e.1 e.2, w i := by
  have hct : ∀ k, c (emb hA k) ∈ Walsh.trees (cubes G A p B) k := fun k => by
    rw [← trees_emb hA k]
    exact (hc (emb hA k)).1
  have h := charge_trees (inversions G (flagList A p B) univ (blank p))
    (fun e => changed univ e.1 e.2) (Walsh.trees (cubes G A p B)) (fun k => c (emb hA k)) hct
    (coeff (Walsh.rows (cubes G A p B)) (fun t => F t.val)) (fun d => ∑ i ∈ d, w i)
    (fun d => sum_nonneg fun i _ => (hw i).le) (fun e => F e.1 - F e.2)
    (Walsh.by_tree (cubes G A p B) F)
  calc _ = 4 * ∑ k : Walsh.Mode (cubes G A p B), (fcoef G A p (emb hA k) F) ^ 2 / fmass G A p w (emb hA k) :=
        congrArg (4 * ·)
          (sum_emb hA B (fun κ => (fcoef G A p κ F) ^ 2 / fmass G A p w κ)).symm
    _ = 4 * ∑ k : Walsh.Mode (cubes G A p B), (coeff (Walsh.rows (cubes G A p B)) (fun t => F t.val) k) ^ 2 /
          ∑ i ∈ c (emb hA k), w i := by
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [coeff_emb, fmass_wins hc]
    _ ≤ _ := h

end
end NoSpare.Flags
