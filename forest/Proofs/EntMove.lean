import Targets.Mixing
import Optimal.Base
import ColoringFiveQuarters.StarOperators

/-! Entropies on `Fin n → Fin q` read as entropies on proper colorings `Fin n → ℕ`. -/
set_option autoImplicit false
open ColoringFiveQuarters
noncomputable section
open scoped Classical
namespace Forest.Ent

lemma avail_sub {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : V → Finset ℕ) (σ : V → ℕ) (v : V) : avail H L σ v ⊆ L v :=
  Finset.filter_subset _ _

variable {n q : ℕ} {G : Graph n}

/-- A coloring with values read as natural numbers. -/
def up (x : Coloring n q) : Fin n → ℕ := fun i => (x i).val

/-- A test on colorings, extended by zero. -/
def spread (f : Coloring n q → ℝ) (z : Fin n → ℕ) : ℝ :=
  if h : ∀ i, z i < q then f fun i => ⟨z i, h i⟩ else 0

lemma spread_up (f : Coloring n q → ℝ) (x : Coloring n q) : spread f (up x) = f x := by
  have h : ∀ i, up x i < q := fun i => (x i).isLt
  unfold spread
  rw [dif_pos h]
  rfl

lemma up_inj : Function.Injective (up (n := n) (q := q)) := fun _ _ h =>
  funext fun i => Fin.ext (congrFun h i)

/-- Proper colorings, in the archived form. -/
abbrev good (G : Graph n) (q : ℕ) : Finset (Fin n → ℕ) := Ω G (unifList q)

lemma up_good (x : Coloring n q) : up x ∈ good G q ↔ ∀ i j, G.Adj i j → x i ≠ x j := by
  rw [mem_Ω_iff]
  constructor
  · exact fun h i j hij he => h.2 i j hij (congrArg Fin.val he)
  · exact fun h => ⟨fun i => Finset.mem_range.mpr (x i).isLt,
      fun i j hij he => h i j hij (Fin.ext he)⟩

lemma weight_good (x : Coloring n q) :
    pottsWeight G q 0 x = if up x ∈ good G q then 1 else 0 := by
  have h : mono G x = 0 ↔ up x ∈ good G q := by
    rw [up_good, mono, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h i j hij he
      rcases lt_or_gt_of_ne hij.ne with hl | hl
      · exact h (x := (i, j)) (by simp [edges, hl, hij]) he
      · exact h (x := (j, i)) (by simp [edges, hl, hij.symm]) he.symm
    · intro h e he
      exact h _ _ (Finset.mem_filter.mp he).2.2
  unfold pottsWeight
  split_ifs with hg
  · rw [h.mpr hg, pow_zero]
  · exact zero_pow fun hz => hg (h.mp hz)

lemma good_lift {z : Fin n → ℕ} (hz : z ∈ good G q) : ∃ x : Coloring n q, up x = z :=
  ⟨fun i => ⟨z i, Finset.mem_range.mp (((mem_Ω_iff _ _ _).mp hz).1 i)⟩, rfl⟩

lemma sum_good {g : Coloring n q → ℝ} {F : (Fin n → ℕ) → ℝ}
    (h : ∀ x, up x ∈ good G q → g x = F (up x)) :
    ∑ x, pottsWeight G q 0 x * g x = ∑ z ∈ good G q, F z := by
  have himg : good G q = (Finset.univ.filter fun x : Coloring n q => up x ∈ good G q).image up := by
    ext z
    rw [Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := good_lift hz
      exact ⟨x, by simpa using hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [himg, Finset.sum_image up_inj.injOn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weight_good]
  split_ifs with hx
  · rw [one_mul, h x hx]
  · rw [zero_mul]

lemma expect_good {g : Coloring n q → ℝ} {F : (Fin n → ℕ) → ℝ}
    (h : ∀ x, up x ∈ good G q → g x = F (up x)) :
    expect (pottsWeight G q 0) g = finE (good G q) F := by
  have hm : mass (pottsWeight G q 0) = (good G q).card := by
    have := sum_good (G := G) (q := q) (g := fun _ => 1) (F := fun _ => 1) (fun _ _ => rfl)
    simpa [mass] using this
  unfold expect prob finE
  rw [← sum_good h, ← hm, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The fiber sum at one site runs over the available colors. -/
lemma sum_fiber (i : Fin n) {x : Coloring n q} (hx : up x ∈ good G q)
    {g : Coloring n q → ℝ} {F : (Fin n → ℕ) → ℝ} (h : ∀ y, g y = F (up y)) :
    ∑ y, (if agreeOff {i} x y then pottsWeight G q 0 y else 0) * g y =
      ∑ c ∈ avail G (unifList q) (up x) i, F (recolor (up x) i c) := by
  have hup (c : Fin q) : up (Function.update x i c) = recolor (up x) i c.val := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [up, recolor]
    · simp [up, recolor, hj]
  have hav (c : Fin q) : up (Function.update x i c) ∈ good G q ↔
      c.val ∈ avail G (unifList q) (up x) i := by
    rw [hup]
    constructor
    · intro hc
      have := self_mem_avail hc i
      rwa [avail_recolor_same, recolor, Function.update_self] at this
    · exact recolor_mem_Ω hx
  calc
    _ = ∑ y ∈ Finset.univ.filter (agreeOff {i} x), pottsWeight G q 0 y * g y := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    _ = ∑ c : Fin q, pottsWeight G q 0 (Function.update x i c) * g (Function.update x i c) := by
      have hback (y : Coloring n q) (hy : y ∈ Finset.univ.filter (agreeOff {i} x)) :
          Function.update x i (y i) = y := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]
          exact (Finset.mem_filter.mp hy).2 j (by simpa using hj)
      refine Finset.sum_bij' (fun y _ => y i) (fun c _ => Function.update x i c)
        (fun _ _ => Finset.mem_univ _) ?_ hback (fun c _ => Function.update_self ..) ?_
      · intro c _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
        rw [Function.update_of_ne (by simpa using hj)]
      · intro y hy
        rw [hback y hy]
    _ = ∑ c : Fin q, if c.val ∈ avail G (unifList q) (up x) i
          then F (recolor (up x) i c.val) else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [weight_good, h, ite_mul, one_mul, zero_mul]
      exact if_congr (hav c) (by rw [hup]) rfl
    _ = ∑ c ∈ Finset.range q, if c ∈ avail G (unifList q) (up x) i
          then F (recolor (up x) i c) else 0 :=
      Fin.sum_univ_eq_sum_range (fun c => if c ∈ avail G (unifList q) (up x) i
          then F (recolor (up x) i c) else 0) q
    _ = _ := by
      have hsub : avail G (unifList q) (up x) i ⊆ Finset.range q :=
        avail_sub G (unifList q) (up x) i
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

lemma expect_fiber (i : Fin n) {x : Coloring n q} (hx : up x ∈ good G q)
    {g : Coloring n q → ℝ} {F : (Fin n → ℕ) → ℝ} (h : ∀ y, g y = F (up y)) :
    expect (redraw (pottsWeight G q 0) {i} x) g = Pv G (unifList q) i F (up x) := by
  have hZ : (∑ z, if agreeOff {i} x z then pottsWeight G q 0 z else 0) =
      (availCard G (unifList q) (up x) i : ℝ) := by
    have := sum_fiber i hx (g := fun _ => 1) (F := fun _ => 1) (fun _ => rfl)
    simpa [availCard] using this
  have hZ0 : (availCard G (unifList q) (up x) i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (availCard_pos hx i).ne'
  have hr (y : Coloring n q) : redraw (pottsWeight G q 0) {i} x y =
      (if agreeOff {i} x y then pottsWeight G q 0 y else 0) /
        (availCard G (unifList q) (up x) i : ℝ) := by
    unfold redraw
    rw [hZ]
    split_ifs <;> simp
  have hm : mass (redraw (pottsWeight G q 0) {i} x) = 1 := by
    unfold mass
    simp only [hr]
    rw [← Finset.sum_div, hZ, div_self hZ0]
  unfold expect prob Pv
  rw [hm, ← sum_fiber i hx h, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by rw [hr]; ring

theorem entropy_good (f : Coloring n q → ℝ) :
    entropy (pottsWeight G q 0) f = Optimal.ent (good G q) (spread f) := by
  unfold entropy Optimal.ent
  rw [expect_good (F := fun z => Optimal.phi (spread f z))
      (fun x _ => by rw [spread_up]; rfl),
    expect_good (F := spread f) (fun x _ => (spread_up f x).symm)]
  rfl

theorem site_good (f : Coloring n q → ℝ) (i : Fin n) :
    siteEntropy (pottsWeight G q 0) f i = Optimal.site G q (good G q) i (spread f) := by
  unfold siteEntropy
  rw [expect_good (F := fun z => Pv G (unifList q) i (fun w => Optimal.phi (spread f w)) z -
    Optimal.phi (Pv G (unifList q) i (spread f) z))]
  · unfold Optimal.site
    rw [finE_sub, finE_Pv_eq, finE_sub]
  · intro x hx
    unfold entropy
    rw [expect_fiber i hx (F := fun w => Optimal.phi (spread f w))
        (fun y => by rw [spread_up]; rfl),
      expect_fiber i hx (F := spread f) (fun y => (spread_up f y).symm)]
    rfl

/-- The archived inequality in the form of the target. -/
theorem tensorizes_of_at {C : ℝ} (h : Optimal.AT G q C) :
    tensorizes (pottsWeight G q 0) Finset.univ C := by
  intro f hf
  simp only [entropy_good, site_good]
  refine h _ fun x _ => ?_
  unfold spread
  split_ifs
  · exact hf _
  · exact le_rfl

theorem maxDegree_eq : G.maxDegree ≤ degMax G := by
  refine G.maxDegree_le_of_forall_degree_le _ fun i => ?_
  have h : (nbr G i).card = G.degree i := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [nbr]
  rw [← h]
  exact Finset.le_sup (f := fun i => (nbr G i).card) (Finset.mem_univ i)

end Forest.Ent
