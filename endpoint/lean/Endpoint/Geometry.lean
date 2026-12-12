import ColoringFiveQuarters.Defs

/-! # Two nested families of dense islands

Use a maximal family of disjoint seed cores. Every seed meets one of these
cores, so it is enough to absorb vertices directly into the representatives.
The same representatives work for every admissible absorption threshold.
-/

namespace Endpoint.Geometry

open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def size (S : Finset V) : ℝ := S.card

omit [Fintype V] [DecidableEq V] in
lemma size_nonneg (A : Finset V) : 0 ≤ size A := Nat.cast_nonneg _

omit [Fintype V] [DecidableEq V] in
lemma size_mono {A B : Finset V} (h : A ⊆ B) : size A ≤ size B :=
  Nat.cast_le.mpr (card_le_card h)

omit [Fintype V] in
lemma split_size (A B : Finset V) : size (A ∩ B) + size (A \ B) = size A := by
  unfold size
  exact_mod_cast card_inter_add_card_sdiff A B

omit [Fintype V] in
lemma through (A B C : Finset V) : size (A \ B) ≤ size (A \ C) + size (C \ B) := by
  have h : A \ B ⊆ (A \ C) ∪ (C \ B) := by
    intro x hx
    simp only [mem_union, mem_sdiff] at *
    tauto
  apply (size_mono h).trans
  unfold size
  exact_mod_cast card_union_le _ _

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbors of a vertex in a given set. -/
def degreeIn (S : Finset V) (x : V) : ℝ := size (G.neighborFinset x ∩ S)

/-- Ordered adjacency count, equal to twice the number of edges for A = B. -/
def edges (A B : Finset V) : ℝ := ∑ x ∈ A, degreeIn G B x

def closed (v : V) := insert v (G.neighborFinset v)

lemma degreeIn_nonneg (S : Finset V) (x : V) : 0 ≤ degreeIn G S x := size_nonneg _

lemma degreeIn_le (S : Finset V) (x : V) : degreeIn G S x ≤ size S :=
  size_mono (inter_subset_right)

lemma degreeIn_mono {A B : Finset V} (h : A ⊆ B) (x : V) :
    degreeIn G A x ≤ degreeIn G B x := size_mono (inter_subset_inter (Subset.refl _) h)

lemma degreeIn_closed (S : Finset V) (x : V) :
    size (closed G x ∩ S) = degreeIn G S x + if x ∈ S then 1 else 0 := by
  unfold degreeIn size closed
  by_cases hx : x ∈ S
  · have h : x ∉ G.neighborFinset x ∩ S := by simp
    rw [insert_inter_of_mem hx, card_insert_of_notMem h, if_pos hx, Nat.cast_add, Nat.cast_one]
  · rw [insert_inter_of_notMem hx, if_neg hx, add_zero]

lemma closed_size (x : V) : size (closed G x) = (G.degree x : ℝ) + 1 := by
  simp [closed, size, card_insert_of_notMem]

lemma edges_comm (A B : Finset V) : edges G A B = edges G B A := by
  have h : ∀ x : V, ∀ S : Finset V,
      degreeIn G S x = ∑ y ∈ S, if G.Adj x y then (1 : ℝ) else 0 := by
    intro x S
    have he : S.filter (G.Adj x) = G.neighborFinset x ∩ S := by
      ext y
      simp [and_comm]
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp only [edges, h]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [SimpleGraph.adj_comm]

lemma edges_mono_left {A B : Finset V} (h : A ⊆ B) (S : Finset V) :
    edges G A S ≤ edges G B S :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => degreeIn_nonneg _ _ _)

lemma edges_mono_right (A : Finset V) {B C : Finset V} (h : B ⊆ C) :
    edges G A B ≤ edges G A C :=
  sum_le_sum fun x _ => degreeIn_mono _ h x

lemma edges_upper (A B : Finset V) : edges G A B ≤ size A * size B := by
  simpa [size, edges] using (sum_le_sum (s := A) (f := degreeIn G B) (g := fun _ => size B)
    (fun x _ => degreeIn_le G B x))

lemma degree_split (S : Finset V) (x : V) :
    degreeIn G S x + degreeIn G Sᶜ x = (G.degree x : ℝ) := by
  have h : G.neighborFinset x ∩ Sᶜ = G.neighborFinset x \ S := by ext; simp
  unfold degreeIn
  rw [h, split_size, size, SimpleGraph.card_neighborFinset_eq_degree]

variable {G} {q t a : ℝ}

structure Scale (q t a : ℝ) : Prop where
  qpos : 0 < q
  tpos : 0 < t
  tsmall : t ≤ a / 100
  small : a < 1 / 10

lemma Scale.apos (h : Scale q t a) : 0 < a := by linarith [h.tpos, h.tsmall]

lemma Scale.sq (h : Scale q t a) : t ^ 2 ≤ t := by
  have : t ≤ 1 := by linarith [h.tsmall, h.small]
  nlinarith [mul_nonneg h.tpos.le (sub_nonneg.mpr this)]

def Bounded (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) : Prop :=
  ∀ x, (G.degree x : ℝ) + 2 ≤ q

lemma Bounded.closed_le (hd : Bounded G q) (x : V) : size (closed G x) ≤ q := by
  rw [closed_size]
  linarith [hd x]

lemma Bounded.row (hd : Bounded G q) (S : Finset V) (x : V) : degreeIn G S x ≤ q := by
  linarith [degree_split G S x, degreeIn_nonneg G Sᶜ x, hd x]

lemma Bounded.edges (hd : Bounded G q) (A B : Finset V) : edges G A B ≤ size A * q := by
  simpa [size, Geometry.edges] using (sum_le_sum (s := A) (f := degreeIn G B)
    (g := fun _ => q) fun x _ => hd.row B x)

def Seed (G : SimpleGraph V) [DecidableRel G.Adj] (q t : ℝ) (v : V) : Prop :=
  (1 - t ^ 2) * q ^ 2 ≤ edges G (G.neighborFinset v) (G.neighborFinset v)

lemma Seed.dense {v : V} (hs : Seed G q t v) :
    (1 - t ^ 2) * q ^ 2 ≤ edges G (closed G v) (closed G v) := by
  have h : G.neighborFinset v ⊆ closed G v := subset_insert _ _
  exact hs.trans ((edges_mono_left G h _).trans (edges_mono_right G _ h))

lemma Seed.large {v : V} (hs : Seed G q t v) (hd : Bounded G q) (hq : 0 < q) :
    (1 - t ^ 2) * q ≤ size (closed G v) := by
  apply le_of_mul_le_mul_right _ hq
  rw [mul_assoc, ← sq]
  exact hs.dense.trans (hd.edges _ _)

lemma Seed.boundary {v : V} (hs : Seed G q t v) (hd : Bounded G q) (hq : 0 < q) :
    edges G (closed G v) (closed G v)ᶜ ≤ t ^ 2 * q ^ 2 := by
  let H := closed G v
  have he : edges G H H + edges G H Hᶜ ≤ size H * q := by
    unfold edges
    rw [← sum_add_distrib]
    have h : ∀ x : V, degreeIn G H x + degreeIn G Hᶜ x ≤ q := by
      intro x
      rw [degree_split]
      linarith [hd x]
    simpa [size] using (sum_le_sum (s := H) (g := fun _ => q) fun x _ => h x)
  dsimp [H] at he
  linarith only [he, hs.dense, mul_le_mul_of_nonneg_right (hd.closed_le v) hq.le]

lemma Seed.deficit {v : V} (hs : Seed G q t v) (hd : Bounded G q) (hq : 0 < q) :
    ∑ x ∈ closed G v, size (closed G v \ closed G x) ≤ t ^ 2 * q ^ 2 := by
  let H := closed G v
  have he : (∑ x ∈ H, size (H \ closed G x)) + edges G H H ≤ size H * q := by
    unfold edges
    rw [← sum_add_distrib]
    have h : ∀ x ∈ H, size (H \ closed G x) + degreeIn G H x ≤ q := by
      intro x hx
      have hsplit := split_size H (closed G x)
      rw [inter_comm, degreeIn_closed, if_pos hx] at hsplit
      have hh : size H ≤ q := hd.closed_le v
      linarith
    simpa [size] using (sum_le_sum (s := H) (g := fun _ => q) h)
  dsimp [H] at he
  linarith only [he, hs.dense, mul_le_mul_of_nonneg_right (hd.closed_le v) hq.le]

variable {v w x : V}

lemma Seed.count {A : Finset V} {c : ℝ} (hs : Seed G q t v) (hd : Bounded G q)
    (hq : 0 < q) (hA : A ⊆ closed G v)
    (h : ∀ x ∈ A, c ≤ size (closed G v \ closed G x)) :
    size A * c ≤ t ^ 2 * q ^ 2 := by
  have H := (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg hA
    (fun _ _ _ => size_nonneg _)).trans (hs.deficit hd hq))
  simpa [size] using H

def core (G : SimpleGraph V) [DecidableRel G.Adj] (q t : ℝ) (v : V) :=
  (closed G v).filter fun x => size (closed G v \ closed G x) ≤ t * q

lemma core_subset : core G q t v ⊆ closed G v := filter_subset _ _

lemma Seed.core_large (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a) :
    (1 - 2 * t) * q ≤ size (core G q t v) := by
  have h := hs.count (A := closed G v \ core G q t v) (c := t * q)
    hd p.qpos sdiff_subset (by
      intro x hx
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      exact le_of_not_ge (fun he => hn (mem_filter.mpr ⟨hx, he⟩)))
  have hc : size (closed G v \ core G q t v) ≤ t * q := by
    apply le_of_mul_le_mul_right _ (mul_pos p.tpos p.qpos)
    rw [← sq, mul_pow]
    exact h
  have hi := split_size (closed G v) (core G q t v)
  rw [inter_eq_right.mpr core_subset] at hi
  linarith only [hi, hc, hs.large hd p.qpos, mul_le_mul_of_nonneg_right p.sq p.qpos.le]

/-- A site is absorbed when enough of the representative core lies in its closed neighborhood. -/
def island (G : SimpleGraph V) [DecidableRel G.Adj] (q t a : ℝ) (v : V) : Finset V :=
  univ.filter fun x => (1 - a) * q ≤ size (closed G x ∩ core G q t v)

lemma mem_island : x ∈ island G q t a v ↔
    (1 - a) * q ≤ size (closed G x ∩ core G q t v) := by simp [island]

lemma Seed.core_in (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a) :
    core G q t v ⊆ island G q t a v := by
  intro y hy
  have h : size (core G q t v \ closed G y) ≤ t * q :=
    (size_mono (sdiff_subset_sdiff core_subset (Subset.refl _))).trans (mem_filter.mp hy).2
  rw [mem_island, inter_comm]
  linarith only [h, split_size (core G q t v) (closed G y), hs.core_large hd p,
    mul_le_mul_of_nonneg_right p.tsmall p.qpos.le, mul_pos p.tpos p.qpos]

lemma Seed.absorb (hs : Seed G q t v) (hw : Seed G q t w)
    (hd : Bounded G q) (p : Scale q t a) (hx : x ∈ core G q t v) (hy : x ∈ core G q t w) :
    w ∈ island G q t a v := by
  have h1 : size (core G q t v \ closed G x) ≤ t * q :=
    (size_mono (sdiff_subset_sdiff core_subset (Subset.refl _))).trans (mem_filter.mp hx).2
  have h2 := split_size (closed G w) (closed G x)
  rw [inter_comm] at h2
  have h3 : size (closed G x \ closed G w) ≤ 2 * t * q := by
    linarith only [h2, split_size (closed G x) (closed G w), hd.closed_le x,
      hw.large hd p.qpos, (mem_filter.mp hy).2, mul_le_mul_of_nonneg_right p.sq p.qpos.le]
  rw [mem_island, inter_comm]
  linarith only [h1, h3, through (core G q t v) (closed G w) (closed G x),
    split_size (core G q t v) (closed G w), hs.core_large hd p,
    mul_le_mul_of_nonneg_right p.tsmall p.qpos.le, mul_pos p.tpos p.qpos]

lemma island_disjoint (hd : Bounded G q) (p : Scale q t a)
    (h : Disjoint (core G q t v) (core G q t w)) :
    Disjoint (island G q t a v) (island G q t a w) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have he : size (closed G x ∩ core G q t v) + size (closed G x ∩ core G q t w) ≤ q := by
    unfold size
    rw [← Nat.cast_add, ← card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)]
    exact (size_mono (union_subset inter_subset_left inter_subset_left)).trans (hd.closed_le x)
  linarith only [he, mem_island.mp hx, mem_island.mp hy,
    mul_lt_mul_of_pos_right p.small p.qpos, p.qpos]

lemma Seed.added (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a) :
    size (island G q t a v \ closed G v) ≤ 2 * t ^ 2 * q := by
  let A := island G q t a v \ closed G v
  have h : ∀ x ∈ A, q / 2 ≤ degreeIn G (closed G v) x := by
    intro x hx
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hx
    have hle := (mem_island.mp hy).trans
      (size_mono (inter_subset_inter (Subset.refl _) (core_subset (G := G) (v := v))))
    rw [degreeIn_closed, if_neg hn] at hle
    linarith only [hle, mul_lt_mul_of_pos_right p.small p.qpos, p.qpos]
  have hA : A ⊆ (closed G v)ᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have he : size A * (q / 2) ≤ edges G (closed G v)ᶜ (closed G v) := by
    apply le_trans _ (edges_mono_left G hA _)
    simpa [size, edges] using sum_le_sum h
  rw [edges_comm] at he
  change size A ≤ _
  apply le_of_mul_le_mul_right _ p.qpos
  linarith only [he, hs.boundary hd p.qpos]

lemma Seed.omitted (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a) :
    size (closed G v \ island G q t a v) ≤ 2 / a * t ^ 2 * q := by
  have h := hs.count (A := closed G v \ island G q t a v) (c := a * q / 2)
    hd p.qpos sdiff_subset (by
      intro x hx
      have hfail := lt_of_not_ge (mt mem_island.mpr (mem_sdiff.mp hx).2)
      have hle : size (core G q t v \ closed G x) ≤ size (closed G v \ closed G x) :=
        size_mono (sdiff_subset_sdiff core_subset (Subset.refl _))
      rw [inter_comm] at hfail
      linarith only [hfail, hle, hs.core_large hd p, split_size (core G q t v) (closed G x),
        mul_le_mul_of_nonneg_right p.tsmall p.qpos.le, mul_pos p.tpos p.qpos])
  apply le_of_mul_le_mul_right _ (mul_pos p.apos p.qpos)
  rw [show 2 / a * t ^ 2 * q * (a * q) = 2 * t ^ 2 * q ^ 2 by
    field_simp [p.apos.ne']]
  linarith only [h]

lemma Seed.cross (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a)
    (B : Finset V) :
    edges G (island G q t a v) B ≤ 3 * t ^ 2 * q ^ 2 + size (B ∩ closed G v) * q := by
  let Y := island G q t a v
  let H := closed G v
  have h1 : edges G (Y ∩ H) B ≤ edges G H B := edges_mono_left G inter_subset_right _
  have h2 : edges G (Y \ H) B ≤ 2 * t ^ 2 * q * q :=
    (hd.edges _ _).trans (mul_le_mul_of_nonneg_right (hs.added hd p) p.qpos.le)
  have h3 : edges G (B \ H) H ≤ t ^ 2 * q ^ 2 := by
    rw [edges_comm]
    exact (edges_mono_right G _ (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)).trans
      (hs.boundary hd p.qpos)
  rw [edges_comm G H B] at h1
  change edges G Y B ≤ 3 * t ^ 2 * q ^ 2 + size (B ∩ H) * q
  have h4 := hd.edges (B ∩ H) H
  unfold edges at *
  linarith only [h1, h2, h3, h4, sum_inter_add_sum_sdiff Y H (degreeIn G B),
    sum_inter_add_sum_sdiff B H (degreeIn G H)]

theorem Seed.island_boundary (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a) :
    edges G (island G q t a v) (island G q t a v)ᶜ ≤ (3 + 2 / a) * t ^ 2 * q ^ 2 := by
  apply (hs.cross hd p _).trans
  rw [show (island G q t a v)ᶜ ∩ closed G v = closed G v \ island G q t a v by
    ext x; simp [and_comm]]
  linarith only [mul_le_mul_of_nonneg_right (hs.omitted hd p) p.qpos.le]

theorem Seed.small_attachment (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a)
    {B : Finset V} (hB : ∀ x ∈ B, degreeIn G (island G q t a v) x < q / 100)
    (hdis : Disjoint B (island G q t a v)) :
    edges G (island G q t a v) B ≤ 5 * t ^ 2 * q ^ 2 := by
  have he := hs.count (A := B ∩ closed G v) (c := q / 2) hd p.qpos inter_subset_right (by
    intro x hx
    have hxB := (mem_inter.mp hx).1
    have h1 : x ∉ core G q t v := fun h => disjoint_left.mp hdis hxB (hs.core_in hd p h)
    have h2 := split_size (core G q t v) (closed G x)
    rw [inter_comm, degreeIn_closed, if_neg h1] at h2
    have hle : size (core G q t v \ closed G x) ≤ size (closed G v \ closed G x) :=
      size_mono (sdiff_subset_sdiff core_subset (Subset.refl _))
    linarith only [hle, h2, hs.core_large hd p, degreeIn_mono G (hs.core_in hd p) x, hB x hxB,
      mul_le_mul_of_nonneg_right p.tsmall p.qpos.le, mul_lt_mul_of_pos_right p.small p.qpos, p.qpos])
  linarith only [hs.cross hd p B, he]

lemma Seed.upper (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a) :
    size (island G q t a v) ≤ (1 + 2 * t ^ 2) * q := by
  let Y := island G q t a v
  have hle : size (Y ∩ closed G v) ≤ q :=
    (size_mono inter_subset_right).trans (hd.closed_le v)
  have he : size (Y \ closed G v) ≤ 2 * t ^ 2 * q := hs.added hd p
  change size Y ≤ _
  linarith only [hle, he, split_size Y (closed G v)]

lemma Seed.separation (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a)
    (hx : x ∉ island G q t a v) : degreeIn G (island G q t a v) x < (1 - a / 2) * q := by
  let Y := island G q t a v
  let C := core G q t v
  have hi : C ⊆ Y := hs.core_in hd p
  have hxC : x ∉ C := fun h => hx (hi h)
  have fail : size (closed G x ∩ C) < (1 - a) * q := lt_of_not_ge (mt mem_island.mpr hx)
  rw [degreeIn_closed, if_neg hxC] at fail
  have hspl := split_size Y C
  rw [inter_eq_right.mpr hi] at hspl
  have he : degreeIn G Y x ≤ degreeIn G C x + size (Y \ C) := by
    have h := split_size (G.neighborFinset x ∩ Y) C
    rw [inter_assoc, inter_eq_right.mpr hi] at h
    exact h.ge.trans (add_le_add le_rfl (size_mono
      (sdiff_subset_sdiff inter_subset_right (Subset.refl _))))
  change degreeIn G Y x < _
  have h₁ : size Y ≤ (1 + 2 * t ^ 2) * q := hs.upper hd p
  have h₂ : (1 - 2 * t) * q ≤ size C := hs.core_large hd p
  linarith only [h₁, h₂, he, hspl, fail, mul_le_mul_of_nonneg_right p.sq p.qpos.le,
    mul_le_mul_of_nonneg_right p.tsmall p.qpos.le, mul_pos p.tpos p.qpos]

theorem Seed.rows (hs : Seed G q t v) (hd : Bounded G q) (p : Scale q t a) :
    let Y := island G q t a v
    (1 - 2 * a) * q ≤ size Y ∧ size Y ≤ (1 + 2 * a) * q ∧
    ∀ x ∈ Y, size Y - 1 - degreeIn G Y x ≤ 2 * a * q ∧ degreeIn G Yᶜ x ≤ a * q := by
  have h₁ := mul_le_mul_of_nonneg_right p.sq p.qpos.le
  have h₂ := mul_le_mul_of_nonneg_right p.tsmall p.qpos.le
  have h₃ := mul_pos p.tpos p.qpos
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h₂, h₃, (hs.core_large hd p).trans (size_mono (hs.core_in hd p))]
  · linarith only [h₁, h₂, h₃, hs.upper hd p]
  · intro x hx
    have h := (mem_island.mp hx).trans (size_mono
      (inter_subset_inter (Subset.refl _) (hs.core_in hd p)))
    rw [degreeIn_closed, if_pos hx] at h
    constructor
    · linarith only [h, hs.upper hd p, h₁, h₂, h₃]
    · linarith only [h, degree_split G (island G q t a v) x, hd x]

/-- A single choice of seeds works at both scales. -/
structure Representatives (G : SimpleGraph V) [DecidableRel G.Adj]
    (q t : ℝ) (I : Finset V) : Prop where
  seed : ∀ v ∈ I, Seed G q t v
  separate : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → Disjoint (core G q t v) (core G q t w)
  cover : ∀ w, Seed G q t w → w ∈ I ∨
    ∃ v ∈ I, ∃ x ∈ core G q t v, x ∈ core G q t w

theorem representatives_exist (G : SimpleGraph V) [DecidableRel G.Adj] (q t : ℝ) :
    ∃ I : Finset V, Representatives G q t I := by
  classical
  let P (I : Finset V) := (∀ v ∈ I, Seed G q t v) ∧
    ∀ v ∈ I, ∀ w ∈ I, v ≠ w → Disjoint (core G q t v) (core G q t w)
  let F := univ.filter P
  have hn : F.Nonempty := ⟨∅, by simp [F, P]⟩
  obtain ⟨I, hI, hm⟩ := exists_max_image F Finset.card hn
  obtain ⟨hs, hd⟩ := (mem_filter.mp hI).2
  refine ⟨I, hs, hd, ?_⟩
  intro w hw
  by_cases hi : w ∈ I
  · exact Or.inl hi
  right
  by_contra! h
  have hdw : ∀ v ∈ I, Disjoint (core G q t v) (core G q t w) :=
    fun v hv => disjoint_left.mpr (fun x hx => h v hv x hx)
  have hw' : insert w I ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | h'
      · exact hw
      · exact hs _ h'
    · intro y hy z hz hne
      rcases mem_insert.mp hy with rfl | hyI
      · rcases mem_insert.mp hz with he | hz
        · exact (hne he.symm).elim
        · exact (hdw z hz).symm
      · rcases mem_insert.mp hz with rfl | hz
        · exact hdw y hyI
        · exact hd y hyI z hz hne
  have hc := hm _ hw'
  rw [card_insert_of_notMem hi] at hc
  omega

def leftover (G : SimpleGraph V) [DecidableRel G.Adj] (q t a : ℝ) (I : Finset V) :=
  (I.biUnion (island G q t a))ᶜ

def weak (G : SimpleGraph V) [DecidableRel G.Adj] (q t a : ℝ) (I : Finset V) :=
  (leftover G q t a I).filter fun x => ∀ v ∈ I, degreeIn G (island G q t a v) x < q / 100

variable {I : Finset V} {b : ℝ}

lemma mem_leftover :
    x ∈ leftover G q t a I ↔ ∀ v ∈ I, x ∉ island G q t a v := by
  simp [leftover]

theorem Representatives.sparse (h : Representatives G q t I) (hd : Bounded G q)
    (p : Scale q t a) (hx : x ∈ leftover G q t a I) :
    edges G (G.neighborFinset x) (G.neighborFinset x) < (1 - t ^ 2) * q ^ 2 := by
  apply lt_of_not_ge
  intro hseed
  rcases h.cover x hseed with hi | ⟨v, hv, z, hz, hz'⟩
  · apply mem_leftover.mp hx x hi
    apply (h.seed x hi).core_in hd p
    apply mem_filter.mpr
    exact ⟨mem_insert_self _ _, by simpa [size] using (mul_pos p.tpos p.qpos).le⟩
  · exact mem_leftover.mp hx v hv ((h.seed v hv).absorb hseed hd p hz hz')

lemma island_mono (hab : a ≤ b) (hq : 0 < q) :
    island G q t a v ⊆ island G q t b v := by
  intro x hx
  rw [mem_island] at *
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hab 1) hq.le).trans hx

lemma leftover_anti (hab : a ≤ b) (hq : 0 < q) :
    leftover G q t b I ⊆ leftover G q t a I := by
  intro x hx
  exact mem_leftover.mpr fun v hv hi => mem_leftover.mp hx v hv (island_mono hab hq hi)

theorem Representatives.weak_subset (h : Representatives G q t I)
    (hd : Bounded G q) (p : Scale q t a) (pb : Scale q t b) :
    weak G q t a I ⊆ leftover G q t b I := by
  intro x hx
  obtain ⟨hl, hw⟩ := mem_filter.mp hx
  apply mem_leftover.mpr
  intro v hv hxb
  have hi := (h.seed v hv).core_in hd p
  have hxC : x ∉ core G q t v := fun hh => mem_leftover.mp hl v hv (hi hh)
  rw [mem_island, degreeIn_closed, if_neg hxC] at hxb
  linarith only [hxb, degreeIn_mono G hi x, hw v hv,
    mul_lt_mul_of_pos_right pb.small p.qpos, p.qpos]

theorem Representatives.weak_boundary (h : Representatives G q t I)
    (hd : Bounded G q) (p : Scale q t a) (hv : v ∈ I) :
    edges G (island G q t a v) (weak G q t a I) ≤ 5 * t ^ 2 * q ^ 2 := by
  apply (h.seed v hv).small_attachment hd p (B := weak G q t a I)
    (fun x hx => (mem_filter.mp hx).2 v hv)
  exact disjoint_left.mpr fun _ hx => mem_leftover.mp (mem_filter.mp hx).1 v hv

/-- The conclusions at a single threshold, with ordered edge count on links. -/
structure Partition (G : SimpleGraph V) [DecidableRel G.Adj] (q t a : ℝ) (I : Finset V) :
    Prop where
  disjoint : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → Disjoint (island G q t a v) (island G q t a w)
  rows : ∀ v ∈ I, let Y := island G q t a v
    (1 - 2 * a) * q ≤ size Y ∧ size Y ≤ (1 + 2 * a) * q ∧
    ∀ x ∈ Y, size Y - 1 - degreeIn G Y x ≤ 2 * a * q ∧ degreeIn G Yᶜ x ≤ a * q
  sparse : ∀ s ∈ leftover G q t a I,
    edges G (G.neighborFinset s) (G.neighborFinset s) < (1 - t ^ 2) * q ^ 2
  attachment : ∀ v ∈ I, ∀ s ∈ leftover G q t a I,
    degreeIn G (island G q t a v) s < (1 - a / 2) * q
  boundary : ∀ v ∈ I, edges G (island G q t a v) (island G q t a v)ᶜ ≤
    (3 + 2 / a) * t ^ 2 * q ^ 2

theorem Representatives.partition (h : Representatives G q t I)
    (hd : Bounded G q) (p : Scale q t a) : Partition G q t a I where
  disjoint v hv w hw hne := island_disjoint hd p (h.separate v hv w hw hne)
  rows v hv := (h.seed v hv).rows hd p
  sparse _ hs := h.sparse hd p hs
  attachment v hv _ hs := (h.seed v hv).separation hd p (mem_leftover.mp hs v hv)
  boundary v hv := (h.seed v hv).island_boundary hd p

/-- Simultaneous extraction with seed deficit t². The coefficient 5 is independent of a. -/
theorem nested_islands {k : ℕ} (hk : ∀ v, G.degree v + 2 ≤ k)
    (hkpos : 0 < k) (ht : 0 < t) (hta : t ≤ a / 100) (hab : a ≤ b) (hb : b < 1 / 10) :
    ∃ I : Finset V, Partition G k t a I ∧ Partition G k t b I ∧
      (∀ v ∈ I, island G k t a v ⊆ island G k t b v) ∧
      leftover G k t b I ⊆ leftover G k t a I ∧
      weak G k t a I ⊆ leftover G k t b I ∧
      ∀ v ∈ I, edges G (island G k t a v) (weak G k t a I) ≤ 5 * t ^ 2 * (k : ℝ) ^ 2 := by
  have hd : Bounded G k := by intro v; exact_mod_cast hk v
  have p : Scale k t a := ⟨by exact_mod_cast hkpos, ht, hta, hab.trans_lt hb⟩
  have pb : Scale k t b := ⟨p.qpos, ht, by linarith, hb⟩
  obtain ⟨I, h⟩ := representatives_exist G k t
  exact ⟨I, h.partition hd p, h.partition hd pb, fun _ _ => island_mono hab p.qpos,
    leftover_anti hab p.qpos, h.weak_subset hd p pb, fun _ hv => h.weak_boundary hd p hv⟩

end
end Endpoint.Geometry
