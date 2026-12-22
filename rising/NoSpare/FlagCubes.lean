import NoSpare.FlagsProb
import SpareOne.Coercivity
import SpareOne.Connectivity
import Endpoint.SimpleModes

/-! # Walsh modes of the instance with every blank available

All flag instances are compared with the single instance `fullList A p`,
in which every private blank is available. A full mode is public when its
two colors are public labels, and private at `i` when one color is the
blank of `i`. `req κ` collects the blanks of the base of its cube and its
private site; a flag instance contains the mode exactly when `req κ ⊆ B`.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Pinning Endpoint.Forest

namespace NoSpare.Flags

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ)

noncomputable section

/-- Orientation cubes of a flag instance, all sites live. -/
abbrev cubes (B : Finset V) := Palette.B G (flagList A p B) univ (blank p)

/-- Orientation cubes of the instance with every blank available. -/
abbrev full := Palette.B G (fullList A p) univ (blank p)

abbrev FMode := Walsh.Mode (full G A p)

/-- Marked trees of a full mode. -/
abbrev ftrees (κ : FMode G A p) : Finset (Finset V) := Walsh.trees (full G A p) κ

/-- Sites whose private blank is one of the two colors of the mode. -/
def priv (κ : FMode G A p) : Finset V :=
  univ.filter fun i => κ.1.val.2.1 = blank p i ∨ κ.1.val.2.2 = blank p i

/-- Flags required by the mode: blanks of the cube and its private site. -/
def req (κ : FMode G A p) : Finset V := blanks p κ.1.val.1 ∪ priv G A p κ

/-- The normalized Walsh row on all assignments, zero off the coloring space. -/
def frow (κ : FMode G A p) (x : V → ℕ) : ℝ :=
  if h : x ∈ pinned G (fullList A p) univ (blank p) then
    Walsh.rows (full G A p) κ ⟨x, h⟩ else 0

/-- Walsh coefficient in counting measure. -/
def fcoef (κ : FMode G A p) (F : (V → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ Ω G (fullList A p), frow G A p κ x * F x

/-- Minimum mass of a marked tree. -/
def fmass (w : V → ℝ) (κ : FMode G A p) : ℝ :=
  Palette.mass G (fullList A p) univ (blank p) w κ

variable {G A p}

theorem pinned_full : pinned G (fullList A p) univ (blank p) = Ω G (fullList A p) := by
  ext x; simp [pinned]

/-- A state with a nonzero row value is a coloring in the cube of the mode. -/
theorem frow_cube {κ : FMode G A p} {x : V → ℕ} (h : frow G A p κ x ≠ 0) :
    x ∈ Ω G (fullList A p) ∧
      ∃ t : Cube.I G (fullList A p) univ (blank p) κ.1 → Bool,
        Cube.orient (G := G) (L := fullList A p) (s := univ) t = x := by
  unfold frow at h
  split_ifs at h with hx
  · refine ⟨by rw [← pinned_full]; exact hx, ?_⟩
    unfold Walsh.rows Walsh.extend at h
    obtain ⟨t, ht, _⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨t, congrArg Subtype.val (mem_filter.mp ht).2⟩
  · exact absurd rfl h

/-- Off the private sites, the cube states have the blanks of the base. -/
theorem orient_blank {κ : FMode G A p}
    (t : Cube.I G (fullList A p) univ (blank p) κ.1 → Bool) {i : V}
    (hi : i ∉ priv G A p κ) :
    Cube.orient t i = blank p i ↔ κ.1.val.1 i = blank p i := by
  have ha : κ.1.val.2.1 ≠ blank p i := fun h => hi (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
  have hb : κ.1.val.2.2 ≠ blank p i := fun h => hi (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
  unfold Cube.orient
  split_ifs
  · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
  · rfl

/-- On its cube the base and the states differ only on trees colored by the pair. -/
theorem frow_support {κ : FMode G A p} {x : V → ℕ} (h : frow G A p κ x ≠ 0) :
    x ∈ Ω G (fullList A p) ∧ req G A p κ = blanks p x ∪ priv G A p κ := by
  obtain ⟨hx, t, rfl⟩ := frow_cube h
  refine ⟨hx, ?_⟩
  ext i
  simp only [req, mem_union, mem_blanks]
  by_cases hi : i ∈ priv G A p κ
  · simp [hi]
  · rw [orient_blank t hi]

/-- If one color of the pair is the blank of `i`, every active tree lies in `{i}`. -/
theorem tree_at (hA : ∀ v, A v ⊆ range p) {z : V → ℕ} {a b : ℕ}
    (D : Cube.Index G (fullList A p) univ z a b) {k i : V} (hk : k ∈ D.val)
    (hi : a = blank p i ∨ b = blank p i) : k = i := by
  obtain ⟨-, ha, hb⟩ := (Cube.act D).2.2.1 k hk
  rcases hi with rfl | rfl
  · rcases mem_fullList.mp ha with h | h
    · exact (blank_injective p h).symm
    · exact absurd h (blank_notMem hA i k)
  · rcases mem_fullList.mp hb with h | h
    · exact (blank_injective p h).symm
    · exact absurd h (blank_notMem hA i k)

/-- At a private site every active tree is the singleton of that site. -/
theorem tree_eq (hA : ∀ v, A v ⊆ range p) {κ : FMode G A p} {i : V}
    (hi : i ∈ priv G A p κ) (E : Cube.I G (fullList A p) univ (blank p) κ.1) :
    E.val = {i} :=
  (Finset.Nonempty.subset_singleton_iff (Cube.act E).ne).mp
    (fun _ hk => mem_singleton.mpr (tree_at hA E hk (mem_filter.mp hi).2))

/-- A mode is public, or private at exactly one site whose singleton is its only tree. -/
theorem priv_cases (hA : ∀ v, A v ⊆ range p) (κ : FMode G A p) :
    priv G A p κ = ∅ ∨ ∃ i, priv G A p κ = {i} ∧ ftrees G A p κ = {{i}} := by
  by_cases h : priv G A p κ = ∅
  · exact Or.inl h
  right
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨D, hD⟩ := κ.2.property
  have hiD : i ∈ (D : Cube.I G (fullList A p) univ (blank p) κ.1).val := by
    rw [tree_eq hA hi D]; exact mem_singleton_self i
  refine ⟨i, ?_, ?_⟩
  · ext k
    refine ⟨fun hk => mem_singleton.mpr (tree_at hA D hiD (mem_filter.mp hk).2).symm, ?_⟩
    intro hk
    rw [mem_singleton.mp hk]
    exact hi
  · ext d
    simp only [ftrees, Walsh.trees, Walsh.marked, mem_map, mem_filter, mem_univ, true_and,
      mem_singleton]
    constructor
    · rintro ⟨E, -, rfl⟩
      exact tree_eq hA hi E
    · rintro rfl
      exact ⟨D, hD, tree_eq hA hi D⟩

/-- The trees of a public mode carry public colors. -/
theorem public_disjoint {κ : FMode G A p} (hκ : priv G A p κ = ∅) {d : Finset V}
    (hd : d ∈ ftrees G A p κ) : Disjoint d (req G A p κ) := by
  obtain ⟨E, -, rfl⟩ := mem_map.mp hd
  rw [req, hκ, union_empty, disjoint_left]
  intro k hk hb
  have hz := ((Cube.act (E : Cube.I G (fullList A p) univ (blank p) κ.1)).2.2.1 k hk).1
  rw [mem_blanks] at hb
  have hk' : k ∈ priv G A p κ := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hz with h | h
    · exact Or.inl (h.symm.trans hb)
    · exact Or.inr (h.symm.trans hb)
  rw [hκ] at hk'
  exact notMem_empty _ hk'

/-- A private mode containing a public state at its site: the pair is that state's color
and the blank, the base is recovered from the state, and the cube has a single tree. -/
theorem private_data (hA : ∀ v, A v ⊆ range p) {κ : FMode G A p} {i : V} {x : V → ℕ}
    (hx : i ∉ blanks p x) (hκ : priv G A p κ = {i}) (h : frow G A p κ x ≠ 0) :
    (κ.1.val.2.1 = blank p i ∧ κ.1.val.2.2 = x i ∨
      κ.1.val.2.1 = x i ∧ κ.1.val.2.2 = blank p i) ∧
    Cube.base G (fullList A p) univ x κ.1.val.2.1 κ.1.val.2.2 = κ.1.val.1 ∧
    ∀ E E' : Cube.I G (fullList A p) univ (blank p) κ.1, E = E' := by
  have hi : i ∈ priv G A p κ := hκ ▸ mem_singleton_self i
  have hp : κ.1.val.2.1 = blank p i ∨ κ.1.val.2.2 = blank p i := (mem_filter.mp hi).2
  obtain ⟨-, t, rfl⟩ := frow_cube h
  obtain ⟨D, -⟩ := κ.2.property
  have hiD : i ∈ (D : Cube.I G (fullList A p) univ (blank p) κ.1).val := by
    rw [tree_eq hA hi D]; exact mem_singleton_self i
  have hxi : Cube.orient t i ≠ blank p i := fun e => hx (mem_blanks.mpr e)
  have hin := (Cube.in_pair t i).mpr ((Cube.act D).2.2.1 i hiD).1
  refine ⟨?_, ?_, fun E E' => Subtype.ext ((tree_eq hA hi E).trans (tree_eq hA hi E').symm)⟩
  · rcases hp with hp | hp
    · refine Or.inl ⟨hp, ?_⟩
      rcases hin with e | e
      · exact absurd (e.trans hp) hxi
      · exact e.symm
    · refine Or.inr ⟨?_, hp⟩
      rcases hin with e | e
      · exact e.symm
      · exact absurd (e.trans hp) hxi
  · exact (Cube.canonical t (Cube.spec κ.1).2.1).trans (Cube.spec κ.1).2.2.2

/-- At a public site at most one private mode of that site contains a given state. -/
theorem private_unique (hA : ∀ v, A v ⊆ range p) {κ κ' : FMode G A p} {i : V} {x : V → ℕ}
    (hx : i ∉ blanks p x) (hκ : priv G A p κ = {i}) (hκ' : priv G A p κ' = {i})
    (h : frow G A p κ x ≠ 0) (h' : frow G A p κ' x ≠ 0) : κ = κ' := by
  obtain ⟨hp, hb, hs⟩ := private_data hA hx hκ h
  obtain ⟨hp', hb', hs'⟩ := private_data hA hx hκ' h'
  obtain ⟨j, T⟩ := κ
  obtain ⟨j', T'⟩ := κ'
  have hxi : x i ≠ blank p i := fun e => hx (mem_blanks.mpr e)
  have pa := (Cube.spec j).2.2.1
  have pa' := (Cube.spec j').2.2.1
  have hab : j.val.2.1 = j'.val.2.1 ∧ j.val.2.2 = j'.val.2.2 := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
    · rw [h1, h2] at pa
      rw [h3, h4, Cube.pick_comm, pa] at pa'
      exact absurd pa'.symm hxi
    · rw [h1, h2, Cube.pick_comm] at pa
      rw [h3, h4, pa] at pa'
      exact absurd pa' hxi
    · exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  have hj : j = j' := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext hab.1 hab.2))
    simp only at hb hb'
    rw [← hb, ← hb', hab.1, hab.2]
  subst hj
  have hT : T = T' := by
    apply Subtype.ext
    funext E
    obtain ⟨D, hD⟩ := T.property
    obtain ⟨D', hD'⟩ := T'.property
    rw [hs E D, hD, hs D D']
    exact hD'.symm
  subst hT
  rfl

/-- The cube of a private mode has exactly one tree, the singleton of its site. -/
theorem private_tree (hA : ∀ v, A v ⊆ range p) {κ : FMode G A p} {i : V}
    (hκ : priv G A p κ = {i}) :
    ∃ D : Cube.I G (fullList A p) univ (blank p) κ.1, i ∈ D.val ∧ ∀ E, E = D := by
  have hi : i ∈ priv G A p κ := hκ ▸ mem_singleton_self i
  obtain ⟨D, -⟩ := κ.2.property
  refine ⟨D, ?_, fun E => Subtype.ext ((tree_eq hA hi E).trans (tree_eq hA hi D).symm)⟩
  rw [tree_eq hA hi D]
  exact mem_singleton_self i

/-- In the cube of a private mode only one state is public at its site. -/
theorem private_coord (hA : ∀ v, A v ⊆ range p) {κ : FMode G A p} {i : V}
    (hκ : priv G A p κ = {i})
    {t t' : Cube.I G (fullList A p) univ (blank p) κ.1 → Bool}
    (ht : Cube.orient (G := G) (L := fullList A p) (s := univ) t i ≠ blank p i)
    (ht' : Cube.orient (G := G) (L := fullList A p) (s := univ) t' i ≠ blank p i) :
    t = t' := by
  have hi : i ∈ priv G A p κ := hκ ▸ mem_singleton_self i
  have hp : κ.1.val.2.1 = blank p i ∨ κ.1.val.2.2 = blank p i := (mem_filter.mp hi).2
  obtain ⟨D, hiD, hs⟩ := private_tree hA hκ
  have hz := ((Cube.act D).2.2.1 i hiD).1
  rw [Cube.inside t D hiD] at ht
  rw [Cube.inside t' D hiD] at ht'
  funext E
  rw [hs E]
  rcases hz with hz | hz <;> rcases hp with hp | hp <;>
    cases h1 : t D <;> cases h2 : t' D <;>
    simp only [h1, h2, hz, hp, if_true, if_false, Bool.false_eq_true, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ne_eq, not_true_eq_false] at ht ht' ⊢

theorem row_sq {I : Type*} [Fintype I] [DecidableEq I] (T x : I → Bool) :
    Walsh.row T x ^ 2 = 1 / (Fintype.card (I → Bool) : ℝ) := by
  unfold Walsh.row
  rw [div_pow, Real.sq_sqrt (by positivity), ← prod_pow]
  simp [Walsh.sign, apply_ite (fun a : ℝ => a ^ 2)]

/-- A private mode has one public end, of squared row value one half. -/
theorem private_end (hA : ∀ v, A v ⊆ range p) {κ : FMode G A p} {i : V}
    (hκ : priv G A p κ = {i}) {a : ℝ} (ha : 0 ≤ a) :
    a * ∑ x ∈ Ω G (fullList A p),
      (if i ∈ blanks p x then 0 else wt p a x * frow G A p κ x ^ 2) ≤
      a ^ (req G A p κ).card / 2 := by
  by_cases hex : ∃ y ∈ Ω G (fullList A p), i ∉ blanks p y ∧ frow G A p κ y ≠ 0
  · obtain ⟨y, hyΩ, hyi, hy⟩ := hex
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : (full G A p).I κ.1 → Bool,
        Cube.orient (G := G) (L := fullList A p) (s := univ) t₀ = y := (frow_cube hy).2
    have ht₀i : Cube.orient (G := G) (L := fullList A p) (s := univ) t₀ i ≠ blank p i := by
      rw [ht₀]; exact fun e => hyi (mem_blanks.mpr e)
    have hsum : ∑ x ∈ Ω G (fullList A p),
        (if i ∈ blanks p x then 0 else wt p a x * frow G A p κ x ^ 2) =
        wt p a y * frow G A p κ y ^ 2 := by
      rw [sum_eq_single_of_mem y hyΩ, if_neg hyi]
      intro x _ hne
      split_ifs with hxi
      · rfl
      · have : frow G A p κ x = 0 := by
          by_contra hx
          obtain ⟨-, t, ht⟩ := frow_cube hx
          have hti : Cube.orient (G := G) (L := fullList A p) (s := univ) t i ≠ blank p i := by
            rw [ht]; exact fun e => hxi (mem_blanks.mpr e)
          rw [private_coord hA hκ hti ht₀i] at ht
          exact hne (ht.symm.trans ht₀)
        rw [this]; ring
    have hrow : frow G A p κ y ^ 2 = 1 / 2 := by
      have hyp : y ∈ pinned G (fullList A p) univ (blank p) := by rw [pinned_full]; exact hyΩ
      have hf : frow G A p κ y = Walsh.row κ.2.val t₀ := by
        rw [frow, dif_pos hyp]
        unfold Walsh.rows Walsh.extend
        refine sum_eq_single_of_mem t₀ (mem_filter.mpr ⟨mem_univ _, Subtype.ext ht₀⟩) ?_
        intro t ht hne
        exfalso
        have ht' : Cube.orient (G := G) (L := fullList A p) (s := univ) t = y :=
          congrArg Subtype.val (mem_filter.mp ht).2
        exact hne (private_coord hA hκ
          (by rw [ht']; exact fun e => hyi (mem_blanks.mpr e)) ht₀i)
      obtain ⟨D, -, hs⟩ := private_tree hA hκ
      have hc1 : Fintype.card ((full G A p).I κ.1) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨D, hs⟩
      rw [hf]
      refine (row_sq κ.2.val t₀).trans ?_
      rw [Fintype.card_fun, Fintype.card_bool, hc1]
      norm_num
    have hcard : (req G A p κ).card = (blanks p y).card + 1 := by
      rw [(frow_support hy).2, hκ, union_comm, ← insert_eq, card_insert_of_notMem hyi]
    rw [hsum, hrow, hcard, wt, pow_succ]
    apply le_of_eq
    ring
  · push Not at hex
    have h0 : ∑ x ∈ Ω G (fullList A p),
        (if i ∈ blanks p x then 0 else wt p a x * frow G A p κ x ^ 2) = 0 :=
      sum_eq_zero fun x hx => by
        split_ifs with h
        · rfl
        · rw [hex x hx h]; ring
    rw [h0, mul_zero]
    positivity

/-- The coefficient in counting measure is the coefficient of the Walsh rows. -/
theorem fcoef_eq (κ : FMode G A p) (F : (V → ℕ) → ℝ) :
    fcoef G A p κ F = coeff (Walsh.rows (full G A p)) (fun z => F z.val) κ := by
  unfold fcoef coeff
  rw [← pinned_full, ← sum_coe_sort]
  refine sum_congr rfl fun z _ => ?_
  rw [frow, dif_pos z.property]

/-- Every nonconstant row is orthogonal to constants. -/
theorem fcoef_one (κ : FMode G A p) : fcoef G A p κ (fun _ => 1) = 0 := by
  rw [fcoef_eq]
  change coeff (Walsh.extend ((full G A p).lift κ.1)) (fun _ => (1 : ℝ)) κ.2 = 0
  rw [Walsh.coeff_extend]
  have h0 : ∀ t : (full G A p).I κ.1 → Bool, Walsh.row (fun _ => false) t =
      1 / Real.sqrt (Fintype.card ((full G A p).I κ.1 → Bool)) := by
    intro t; simp [Walsh.row, Walsh.sign]
  have ho := Walsh.orthogonal κ.2.val (fun _ => false)
  have hne : κ.2.val ≠ fun _ => false := by
    obtain ⟨D, hD⟩ := κ.2.property
    intro h
    rw [h] at hD
    exact Bool.false_ne_true hD
  rw [if_neg hne] at ho
  simp_rw [h0, ← sum_mul] at ho
  have hc : 1 / Real.sqrt (Fintype.card ((full G A p).I κ.1 → Bool)) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  simp only [coeff, mul_one]
  exact (mul_eq_zero.mp ho).resolve_right hc

theorem fcoef_add (κ : FMode G A p) (F H : (V → ℕ) → ℝ) :
    fcoef G A p κ (fun x => F x + H x) = fcoef G A p κ F + fcoef G A p κ H := by
  simp [fcoef, mul_add, sum_add_distrib]

theorem fcoef_smul (κ : FMode G A p) (c : ℝ) (F : (V → ℕ) → ℝ) :
    fcoef G A p κ (fun x => c * F x) = c * fcoef G A p κ F := by
  simp [fcoef, mul_sum, mul_left_comm]

/-- Functions with no Walsh coefficient are constant: every tree flip of the
full instance is detected, and the full instance has one spare label. -/
theorem kernel_const (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    (F : (V → ℕ) → ℝ) (h : ∀ κ, fcoef G A p κ F = 0) {x y : V → ℕ}
    (hx : x ∈ Ω G (fullList A p)) (hy : y ∈ Ω G (fullList A p)) : F x = F y := by
  have hL : ∀ i, G.degree i + 1 ≤ (fullList A p i).card := fun i => by
    rw [card_fullList hA]; exact Nat.add_le_add_right (hd i) 1
  refine SpareOne.constant_on_colorings hL F (fun u hu w hw hf => ?_) hx hy
  have he : (u, w) ∈ Pinning.inversions G (fullList A p) univ (blank p) := by
    rw [Pinning.mem_inversions, pinned_full]
    exact ⟨⟨hu, hw⟩, hf⟩
  have hsum := Walsh.by_tree (full G A p) F (Pinning.changed univ u w)
  have hz : ∑ k : FMode G A p with Pinning.changed univ u w ∈ Walsh.trees (full G A p) k,
      (coeff (Walsh.rows (full G A p)) (fun t => F t.val) k) ^ 2 = 0 :=
    sum_eq_zero fun k _ => by rw [← fcoef_eq, h k]; ring
  rw [hz, mul_zero] at hsum
  have h0 := (sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg (F e.1 - F e.2))).mp hsum
    (u, w) (mem_filter.mpr ⟨he, rfl⟩)
  have h1 : F u - F w = 0 := pow_eq_zero_iff two_ne_zero |>.mp h0
  exact sub_eq_zero.mp h1

theorem fmass_eq {w : V → ℝ} {c : FMode G A p → Finset V}
    (hc : Wins (ftrees G A p) (fun d => ∑ i ∈ d, w i) c) (κ : FMode G A p) :
    fmass G A p w κ = ∑ i ∈ c κ, w i := by
  unfold fmass Palette.mass
  exact le_antisymm (inf'_le _ (hc κ).1) (le_inf' _ _ (hc κ).2)

theorem fmass_pos {w : V → ℝ} (hw : ∀ i, 0 < w i) (κ : FMode G A p) :
    0 < fmass G A p w κ :=
  SpareOne.mass_pos G (fullList A p) univ (blank p) hw κ

theorem winner_nonempty {w : V → ℝ} {c : FMode G A p → Finset V}
    (hc : Wins (ftrees G A p) (fun d => ∑ i ∈ d, w i) c) (κ : FMode G A p) :
    (c κ).Nonempty := by
  obtain ⟨E, _, hE⟩ := mem_map.mp (hc κ).1
  rw [← hE]
  exact (full G A p).nonempty _ _

end
end NoSpare.Flags
