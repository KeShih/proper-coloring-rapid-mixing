import Potts.Forest.Defs

/-! # Helper lemmas for enabling a private label

General facts used in `Potts.Forest.Blank`:

* activity of a tree depends on the lists only through the admission of
  the two labels of the pair, and is symmetric in the two labels;
* the pair operator and the per-pair current at a state whose only active
  tree is a singleton `{i}`;
* the unordered pairs of a palette with one new label `c` are the old pairs
  together with one pair `{d, c}` for every old label `d`;
* the trees of the pairs `{d, c}` after enabling `c` at the site `i`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

section General

variable {H : SimpleGraph V} [DecidableRel H.Adj]

theorem mem_trees_iff {L : V → Finset ℕ} {x : V → ℕ} {a b : ℕ} {D : Finset V} :
    D ∈ trees H L x a b ↔ Endpoint.Pinning.Cube.Active H L univ x a b D :=
  Endpoint.Pinning.Cube.mem_trees

/-- Activity depends on the lists only through admission of the two labels. -/
theorem trees_congr_lists {L L' : V → Finset ℕ} (x : V → ℕ) {a b : ℕ}
    (h : ∀ j, (a ∈ L j ∧ b ∈ L j) ↔ (a ∈ L' j ∧ b ∈ L' j)) :
    trees H L x a b = trees H L' x a b := by
  ext D
  rw [mem_trees_iff, mem_trees_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun j hj => ⟨(h3 j hj).1, (h j).1 (h3 j hj).2⟩, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun j hj => ⟨(h3 j hj).1, (h j).2 (h3 j hj).2⟩, h4⟩

/-- Active trees do not depend on the order of the two labels. -/
theorem trees_symm (L : V → Finset ℕ) (x : V → ℕ) (a b : ℕ) :
    trees H L x a b = trees H L x b a := by
  ext D
  rw [mem_trees_iff, mem_trees_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun j hj => ⟨(h3 j hj).1.symm, (h3 j hj).2.2, (h3 j hj).2.1⟩,
      fun j hj k hjk hk => h4 j hj k hjk hk.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun j hj => ⟨(h3 j hj).1.symm, (h3 j hj).2.2, (h3 j hj).2.1⟩,
      fun j hj k hjk hk => h4 j hj k hjk hk.symm⟩

theorem flip_symm (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) :
    flip x a b T = flip x b a T := by
  unfold flip
  rw [Equiv.swap_comm]

theorem hat_symm (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ)
    (S : Finset (Finset V)) : hat H L f x a b S = hat H L f x b a S := by
  unfold hat
  rw [trees_symm L x a b]
  simp only [flip_symm x a b]

theorem pairOp_symm (L : V → Finset ℕ) (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ)
    (a b : ℕ) : pairOp H L w f x a b = pairOp H L w f x b a := by
  unfold pairOp
  rw [trees_symm L x a b]
  simp only [hat_symm L f x a b]

/-- The per-pair summand of the current `cur`. -/
def pairCur (L : V → Finset ℕ) (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V) (x : V → ℕ)
    (a b : ℕ) : ℝ :=
  ∑ S ∈ (trees H L x a b).powerset, ∑ D ∈ S,
    if Wins w S D ∧ i ∈ D then hat H L f x a b S ^ 2 / mass w D ^ 2 else 0

theorem cur_eq_sum_pairCur (L : V → Finset ℕ) (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V)
    (x : V → ℕ) : cur H L w f i x = ∑ p ∈ pairs L, pairCur (H := H) L w f i x p.1 p.2 :=
  rfl

theorem pairCur_symm (L : V → Finset ℕ) (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V)
    (x : V → ℕ) (a b : ℕ) : pairCur (H := H) L w f i x a b = pairCur (H := H) L w f i x b a := by
  unfold pairCur
  rw [trees_symm L x a b]
  simp only [hat_symm L f x a b]

/-- The pair operator only sees the lists through the active trees. -/
theorem pairOp_congr {L L' : V → Finset ℕ} (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ)
    {a b : ℕ} (h : trees H L x a b = trees H L' x a b) :
    pairOp H L w f x a b = pairOp H L' w f x a b := by
  unfold pairOp hat
  rw [h]

theorem pairCur_congr {L L' : V → Finset ℕ} (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V)
    (x : V → ℕ) {a b : ℕ} (h : trees H L x a b = trees H L' x a b) :
    pairCur (H := H) L w f i x a b = pairCur (H := H) L' w f i x a b := by
  unfold pairCur hat
  rw [h]

/-- No current at `i` from a pair none of whose active trees contains `i`. -/
theorem pairCur_eq_zero {L : V → Finset ℕ} (w : V → ℝ) (f : (V → ℕ) → ℝ) {i : V}
    {x : V → ℕ} {a b : ℕ} (h : ∀ D ∈ trees H L x a b, i ∉ D) :
    pairCur (H := H) L w f i x a b = 0 := by
  unfold pairCur
  refine sum_eq_zero fun S hS => sum_eq_zero fun D hD => ?_
  rw [if_neg]
  exact fun hw => h D (mem_powerset.mp hS hD) hw.2

theorem pairOp_of_trees_empty {L : V → Finset ℕ} (w : V → ℝ) (f : (V → ℕ) → ℝ)
    {x : V → ℕ} {a b : ℕ} (h : trees H L x a b = ∅) : pairOp H L w f x a b = 0 := by
  unfold pairOp
  rw [h]
  simp [mmin]

theorem pairCur_of_trees_empty {L : V → Finset ℕ} (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V)
    {x : V → ℕ} {a b : ℕ} (h : trees H L x a b = ∅) : pairCur (H := H) L w f i x a b = 0 :=
  pairCur_eq_zero w f (by simp [h])

theorem sum_powerset_singleton {β : Type*} [AddCommMonoid β] (D : Finset V)
    (g : Finset (Finset V) → β) :
    ∑ S ∈ ({D} : Finset (Finset V)).powerset, g S = g ∅ + g {D} := by
  rw [← (insert_empty : insert D (∅ : Finset (Finset V)) = {D}),
    sum_powerset_insert (notMem_empty D)]
  simp

theorem flip_singleton (x : V → ℕ) (a b : ℕ) (i : V) :
    flip x a b {{i}} = Function.update x i (Equiv.swap a b (x i)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flip]
  · simp [flip, hj]

theorem flip_empty' (x : V → ℕ) (a b : ℕ) : flip x a b ∅ = x := by
  funext j
  simp [flip]

theorem mmin_singleton (w : V → ℝ) (i : V) : mmin w {{i}} = w i := by
  simp [mmin, mass]

theorem hat_singleton {L : V → Finset ℕ} (f : (V → ℕ) → ℝ) {x : V → ℕ} {a b : ℕ} {i : V}
    (h : trees H L x a b = {{i}}) :
    hat H L f x a b {{i}} = (f x - f (flip x a b {{i}})) / 2 := by
  unfold hat
  rw [h, sum_powerset_singleton]
  simp [chi, flip_empty']
  ring

/-- The pair operator when the only active tree is the singleton `{i}`. -/
theorem pairOp_of_trees_singleton {L : V → Finset ℕ} (w : V → ℝ) (f : (V → ℕ) → ℝ)
    {x : V → ℕ} {a b : ℕ} {i : V} (h : trees H L x a b = {{i}}) :
    pairOp H L w f x a b = (f x - f (flip x a b {{i}})) / (2 * w i) := by
  have hs := hat_singleton (H := H) f h
  unfold pairOp
  rw [h, sum_powerset_singleton, mmin_singleton]
  simp only [mmin, Finset.not_nonempty_empty, dite_false, div_zero, zero_add]
  rw [hs, div_div]

/-- The current at `i` of a pair whose only active tree is the singleton `{i}`. -/
theorem pairCur_of_trees_singleton {L : V → Finset ℕ} (w : V → ℝ) (f : (V → ℕ) → ℝ)
    {x : V → ℕ} {a b : ℕ} {i : V} (h : trees H L x a b = {{i}}) :
    pairCur (H := H) L w f i x a b = ((f x - f (flip x a b {{i}})) / 2) ^ 2 / w i ^ 2 := by
  have hs := hat_singleton (H := H) f h
  unfold pairCur
  rw [h, sum_powerset_singleton]
  have hw : Wins w {{i}} {i} := ⟨mem_singleton_self _, fun E hE => by rw [mem_singleton.mp hE]⟩
  simp [hw, hs, mass]

end General

section Pairs

/-- Unordered pairs of a palette with one new label `c`: the old pairs and
one pair `{d, c}` per old label `d`. -/
theorem sum_pairs_insert {β : Type*} [AddCommMonoid β] {P : Finset ℕ} {c : ℕ} (hc : c ∉ P)
    (F : ℕ → ℕ → β) (hF : ∀ a b, F a b = F b a) :
    ∑ p ∈ (insert c P ×ˢ insert c P).filter (fun p => p.1 < p.2), F p.1 p.2 =
      ∑ p ∈ (P ×ˢ P).filter (fun p => p.1 < p.2), F p.1 p.2 + ∑ d ∈ P, F d c := by
  rw [← sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 = c ∨ p.2 = c), add_comm]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_insert, not_or]
    constructor
    · rintro ⟨⟨⟨ha | ha, hb | hb⟩, hab⟩, hac, hbc⟩
      all_goals first
        | exact absurd ha hac
        | exact absurd hb hbc
        | exact ⟨⟨ha, hb⟩, hab⟩
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩, fun e => hc (e ▸ ha), fun e => hc (e ▸ hb)⟩
  · have himg : ((insert c P ×ˢ insert c P).filter (fun p => p.1 < p.2)).filter
        (fun p : ℕ × ℕ => p.1 = c ∨ p.2 = c) = P.image (fun d => (min d c, max d c)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_insert, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hac | hbc⟩
        · subst hac
          rcases hb with hb | hb
          · exact absurd (hb ▸ hab) (lt_irrefl _)
          · exact ⟨b, hb, by omega, by omega⟩
        · subst hbc
          rcases ha with ha | ha
          · exact absurd (ha ▸ hab) (lt_irrefl _)
          · exact ⟨a, ha, by omega, by omega⟩
      · rintro ⟨d, hd, hmin, hmax⟩
        have hdc : d ≠ c := fun e => hc (e ▸ hd)
        rcases lt_or_gt_of_ne hdc with h | h
        · rw [min_eq_left h.le] at hmin
          rw [max_eq_right h.le] at hmax
          subst hmin hmax
          exact ⟨⟨⟨Or.inr hd, Or.inl rfl⟩, h⟩, Or.inr rfl⟩
        · rw [min_eq_right h.le] at hmin
          rw [max_eq_left h.le] at hmax
          subst hmin hmax
          exact ⟨⟨⟨Or.inl rfl, Or.inr hd⟩, h⟩, Or.inl rfl⟩
    rw [himg, sum_image]
    · refine sum_congr rfl fun d _ => ?_
      rcases le_total d c with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, hF]
    · intro d _ e _ hde
      simp only [Prod.mk.injEq] at hde
      have h1 := min_add_max d c
      have h2 := min_add_max e c
      omega

end Pairs

section AddLabel

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)

/-- Enable the label `c` at the site `i` (same as `Potts.addLabel`). -/
def addLabel' (L : V → Finset ℕ) (i : V) (c : ℕ) : V → Finset ℕ :=
  Function.update L i (insert c (L i))

variable {L} {i : V} {c : ℕ}

theorem mem_addLabel' {d : ℕ} {j : V} :
    d ∈ addLabel' L i c j ↔ d ∈ L j ∨ (j = i ∧ d = c) := by
  by_cases hj : j = i
  · subst hj; simp [addLabel', or_comm]
  · simp [addLabel', hj]

theorem mem_addLabel'_of_ne {d : ℕ} (hd : d ≠ c) {j : V} : d ∈ addLabel' L i c j ↔ d ∈ L j := by
  rw [mem_addLabel']
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exact absurd h hd
  · exact Or.inl

theorem palette_addLabel' : palette (addLabel' L i c) = insert c (palette L) := by
  ext d
  simp only [palette, mem_biUnion, mem_univ, true_and, mem_insert, mem_addLabel']
  constructor
  · rintro ⟨j, hj | ⟨_, hj⟩⟩
    · exact Or.inr ⟨j, hj⟩
    · exact Or.inl hj
  · rintro (h | ⟨j, hj⟩)
    · exact ⟨i, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨j, Or.inl hj⟩

theorem notMem_palette (hc : ∀ j, c ∉ L j) : c ∉ palette L := by
  simp [palette, hc]

theorem ne_of_mem_palette (hc : ∀ j, c ∉ L j) {d : ℕ} (hd : d ∈ palette L) : d ≠ c :=
  fun e => notMem_palette hc (e ▸ hd)

/-- Sums over the pairs after enabling `c`. -/
theorem sum_pairs_addLabel' (hc : ∀ j, c ∉ L j) {β : Type*} [AddCommMonoid β]
    (F : ℕ → ℕ → β) (hF : ∀ a b, F a b = F b a) :
    ∑ p ∈ pairs (addLabel' L i c), F p.1 p.2 =
      ∑ p ∈ pairs L, F p.1 p.2 + ∑ d ∈ palette L, F d c := by
  unfold pairs
  rw [palette_addLabel']
  exact sum_pairs_insert (notMem_palette hc) F hF

/-- Pairs avoiding `c` keep their trees. -/
theorem trees_addLabel'_of_ne (x : V → ℕ) {a b : ℕ} (ha : a ≠ c) (hb : b ≠ c) :
    trees H (addLabel' L i c) x a b = trees H L x a b :=
  trees_congr_lists x fun _ => by rw [mem_addLabel'_of_ne ha, mem_addLabel'_of_ne hb]

theorem isTree_induce_singleton (i : V) : (H.induce (↑({i} : Finset V) : Set V)).IsTree := by
  rw [coe_singleton]
  exact SimpleGraph.IsTree.of_subsingleton

/-- The only possible active tree of a pair `{d, c}` is the singleton `{i}`. -/
theorem active_addLabel'_iff (hc : ∀ j, c ∉ L j) (x : V → ℕ) {d : ℕ} (hd : d ≠ c)
    {D : Finset V} :
    Endpoint.Pinning.Cube.Active H (addLabel' L i c) univ x d c D ↔
      D = {i} ∧ (x i = d ∨ x i = c) ∧ d ∈ L i ∧ ∀ j, H.Adj i j → ¬ (x j = d ∨ x j = c) := by
  constructor
  · intro hA
    have hsub : ∀ j ∈ D, j = i := by
      intro j hj
      have := (hA.2.2.1 j hj).2.2
      rw [mem_addLabel'] at this
      rcases this with h | ⟨h, _⟩
      · exact absurd h (hc j)
      · exact h
    obtain ⟨k, hk⟩ := hA.ne
    have hiD : i ∈ D := hsub k hk ▸ hk
    have hD : D = {i} := eq_singleton_iff_unique_mem.mpr ⟨hiD, hsub⟩
    refine ⟨hD, (hA.2.2.1 i hiD).1, (mem_addLabel'_of_ne hd).mp (hA.2.2.1 i hiD).2.1,
      fun j hij hj => ?_⟩
    have := hA.2.2.2 i hiD j hij hj
    rw [hD, mem_singleton] at this
    exact hij.ne this.symm
  · rintro ⟨rfl, hx, hdi, hnb⟩
    refine ⟨subset_univ _, isTree_induce_singleton H i, fun j hj => ?_, fun j hj k hjk hk => ?_⟩
    · rw [mem_singleton] at hj
      subst hj
      exact ⟨hx, (mem_addLabel'_of_ne hd).mpr hdi, mem_addLabel'.mpr (Or.inr ⟨rfl, rfl⟩)⟩
    · rw [mem_singleton] at hj
      subst hj
      exact absurd hk (hnb k hjk)

theorem trees_addLabel'_c (hc : ∀ j, c ∉ L j) (x : V → ℕ) {d : ℕ} (hd : d ≠ c) :
    trees H (addLabel' L i c) x d c =
      if (x i = d ∨ x i = c) ∧ d ∈ L i ∧ ∀ j, H.Adj i j → ¬ (x j = d ∨ x j = c)
      then {{i}} else ∅ := by
  ext D
  rw [mem_trees_iff, active_addLabel'_iff H hc x hd]
  split_ifs with h
  · exact ⟨fun h' => mem_singleton.mpr h'.1, fun h' => ⟨mem_singleton.mp h', h⟩⟩
  · exact ⟨fun h' => absurd h'.2 h, fun h' => absurd h' (notMem_empty _)⟩

theorem mem_Ω_iff' {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {x : V → ℕ} :
    x ∈ Ω G L ↔ (∀ v, x v ∈ L v) ∧ ∀ u v, G.Adj u v → x u ≠ x v :=
  mem_Ω_iff G L x

theorem mem_Ω_addLabel'_iff_of_ne {x : V → ℕ} (hxi : x i ≠ c) :
    x ∈ Ω H (addLabel' L i c) ↔ x ∈ Ω H L := by
  rw [mem_Ω_iff', mem_Ω_iff']
  have h : ∀ v, x v ∈ addLabel' L i c v ↔ x v ∈ L v := fun v => by
    rw [mem_addLabel']
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact h
      · exact absurd h hxi
    · exact Or.inl
  simp only [h]

/-- States of the enlarged instance that do not use `c` at `i` are the old states. -/
theorem filter_Ω_addLabel' (hc : ∀ j, c ∉ L j) :
    (Ω H (addLabel' L i c)).filter (fun x => ¬ x i = c) = Ω H L := by
  ext x
  rw [mem_filter]
  constructor
  · rintro ⟨hx, hxi⟩
    exact (mem_Ω_addLabel'_iff_of_ne H hxi).mp hx
  · intro hx
    have hxi : x i ≠ c := fun e => hc i (by rw [← e]; exact (mem_Ω_iff'.mp hx).1 i)
    exact ⟨(mem_Ω_addLabel'_iff_of_ne H hxi).mpr hx, hxi⟩

theorem update_mem_Ω_addLabel' (hc : ∀ j, c ∉ L j) {y : V → ℕ} (hy : y ∈ Ω H L) :
    Function.update y i c ∈ Ω H (addLabel' L i c) := by
  obtain ⟨hl, hp⟩ := mem_Ω_iff'.mp hy
  refine mem_Ω_iff'.mpr ⟨fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : v = i
    · subst hv
      rw [Function.update_self]
      exact mem_addLabel'.mpr (Or.inr ⟨rfl, rfl⟩)
    · rw [Function.update_of_ne hv]
      exact mem_addLabel'.mpr (Or.inl (hl v))
  · by_cases hu : u = i
    · subst hu
      rw [Function.update_self, Function.update_of_ne huv.ne.symm]
      exact fun e => hc v (by rw [e]; exact hl v)
    · by_cases hv : v = i
      · subst hv
        rw [Function.update_self, Function.update_of_ne hu]
        exact fun e => hc u (by rw [← e]; exact hl u)
      · rw [Function.update_of_ne hu, Function.update_of_ne hv]
        exact hp u v huv

theorem update_mem_Ω_of_legal {x : V → ℕ} (hx : x ∈ Ω H (addLabel' L i c)) {d : ℕ}
    (hd : d ∈ L i) (hleg : ∀ j, H.Adj i j → x j ≠ d) : Function.update x i d ∈ Ω H L := by
  obtain ⟨hl, hp⟩ := mem_Ω_iff'.mp hx
  refine mem_Ω_iff'.mpr ⟨fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : v = i
    · subst hv
      rw [Function.update_self]
      exact hd
    · rw [Function.update_of_ne hv]
      rcases mem_addLabel'.mp (hl v) with h | ⟨h, _⟩
      · exact h
      · exact absurd h hv
  · by_cases hu : u = i
    · subst hu
      rw [Function.update_self, Function.update_of_ne huv.ne.symm]
      exact fun e => hleg v huv e.symm
    · by_cases hv : v = i
      · subst hv
        rw [Function.update_self, Function.update_of_ne hu]
        exact fun e => hleg u huv.symm e
      · rw [Function.update_of_ne hu, Function.update_of_ne hv]
        exact hp u v huv

/-- At an old state the pair `{d, c}` has the singleton tree `{i}` iff `d = x i`. -/
theorem trees_addLabel'_c_public (hc : ∀ j, c ∉ L j) {x : V → ℕ} (hx : x ∈ Ω H L) {d : ℕ}
    (hd : d ≠ c) :
    trees H (addLabel' L i c) x d c = if x i = d then {{i}} else ∅ := by
  rw [trees_addLabel'_c H hc x hd]
  refine if_congr ?_ rfl rfl
  obtain ⟨hl, hp⟩ := mem_Ω_iff'.mp hx
  constructor
  · rintro ⟨h | h, _⟩
    · exact h
    · exact absurd (h ▸ hl i) (hc i)
  · intro h
    refine ⟨Or.inl h, h ▸ hl i, fun j hij hj => ?_⟩
    rcases hj with e | e
    · exact hp i j hij (h.trans e.symm)
    · exact hc j (by rw [← e]; exact hl j)

/-- At a state with `c` at `i`, the pair `{d, c}` has the singleton tree `{i}`
iff `d` is admissible at `i` and carried by no neighbour. -/
theorem trees_addLabel'_c_private (hc : ∀ j, c ∉ L j) {x : V → ℕ}
    (hx : x ∈ Ω H (addLabel' L i c)) (hxi : x i = c) {d : ℕ} (hd : d ≠ c) :
    trees H (addLabel' L i c) x d c =
      if d ∈ L i ∧ ∀ j, H.Adj i j → x j ≠ d then {{i}} else ∅ := by
  rw [trees_addLabel'_c H hc x hd]
  refine if_congr ?_ rfl rfl
  have hl := (mem_Ω_iff'.mp hx).1
  constructor
  · rintro ⟨_, hdi, hnb⟩
    exact ⟨hdi, fun j hij e => hnb j hij (Or.inl e)⟩
  · rintro ⟨hdi, hnb⟩
    refine ⟨Or.inr hxi, hdi, fun j hij hj => ?_⟩
    rcases hj with e | e
    · exact hnb j hij e
    · rcases mem_addLabel'.mp (hl j) with h | ⟨h, _⟩
      · exact hc j (by rw [← e]; exact h)
      · exact hij.ne h.symm

/-- A site lies in no active tree of a pair not containing its label. -/
theorem notMem_tree_of_ne {L' : V → Finset ℕ} {x : V → ℕ} {a b : ℕ} (hxa : x i ≠ a)
    (hxb : x i ≠ b) : ∀ D ∈ trees H L' x a b, i ∉ D := by
  intro D hD hiD
  rcases ((mem_trees_iff.mp hD).2.2.1 i hiD).1 with h | h
  · exact hxa h
  · exact hxb h

end AddLabel

end

end Potts
