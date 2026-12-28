import Proofs.LowerNoise
import Mathlib.Algebra.Order.Ring.Pow

/-! Edge-product weights: positivity, color symmetry, and the bound on the
probability of a specified color inside a block. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.Low

variable {n q : ℕ}

/-- The factor contributed by a set of (ordered) pairs. -/
def pw (β : ℝ) (E : Finset (Fin n × Fin n)) (z : Coloring n q) : ℝ :=
  β ^ (E.filter fun e => z e.1 = z e.2).card

variable {β : ℝ} {E F : Finset (Fin n × Fin n)} {x y z c : Coloring n q}

theorem pw_nn (h0 : 0 ≤ β) : 0 ≤ pw β E z := pow_nonneg h0 _

theorem pw_le_one (h0 : 0 ≤ β) (h1 : β ≤ 1) : pw β E z ≤ 1 := pow_le_one₀ h0 h1

theorem pw_union (h : Disjoint E F) : pw β (E ∪ F) z = pw β E z * pw β F z := by
  unfold pw
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h), pow_add]

theorem pw_congr (h : ∀ e ∈ E, (y e.1 = y e.2 ↔ z e.1 = z e.2)) : pw β E y = pw β E z := by
  unfold pw
  rw [filter_congr h]

theorem one_sub_pw (h0 : 0 ≤ β) :
    1 - pw β E z ≤ (1-β) * ∑ e ∈ E, if z e.1 = z e.2 then (1:ℝ) else 0 := by
  have h := one_add_mul_le_pow (show -2 ≤ β-1 by linarith)
    (E.filter fun e => z e.1 = z e.2).card
  rw [sum_boole]
  unfold pw
  rw [show 1 + (β-1) = β by ring] at h
  linarith

theorem weight_eq (G : Graph n) (z : Coloring n q) : pottsWeight G q β z = pw β (edges G) z := rfl

/-- Given everything else, a block color has probability at most 1/S. -/
theorem fiber_mass (h0 : 0 ≤ β) (h1 : β ≤ 1) (G : Graph n) (hE : E ⊆ edges G)
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) (x : Coloring n q) (a : Fin q) :
    ((q:ℝ) - (1-β) * degMax G) *
        ∑ c ∈ univ.filter (fun c => agreeOff s x c), (if c i = a then pw β E c else 0) ≤
      ∑ c ∈ univ.filter (fun c => agreeOff s x c), pw β E c := by
  set T := univ.filter (fun c : Coloring n q => agreeOff s x c) with hT
  -- Pairs meeting i, and the others.
  let E₁ := E.filter fun e => e.1 = i ∨ e.2 = i
  let E₂ := E.filter fun e => ¬ (e.1 = i ∨ e.2 = i)
  have hsplit : ∀ z : Coloring n q, pw β E z = pw β E₁ z * pw β E₂ z := by
    intro z
    rw [← pw_union (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  have hirr : ∀ e ∈ E, e.1 ≠ e.2 := fun e he => by
    have := hE he
    simp only [edges, mem_filter, mem_univ, true_and] at this
    exact this.2.ne
  have hE₂ : ∀ (c : Coloring n q) (b : Fin q), pw β E₂ (Function.update c i b) = pw β E₂ c := by
    intro c b
    refine pw_congr fun e he => ?_
    have := (mem_filter.mp he).2
    push Not at this
    rw [Function.update_of_ne this.1, Function.update_of_ne this.2]
  have hcard : (E₁.card : ℝ) ≤ degMax G := by
    have h2 : E₁.card ≤ (nbr G i).card := by
      refine card_le_card_of_injOn (fun e => if e.1 = i then e.2 else e.1) ?_ ?_
      · intro e he
        obtain ⟨he1, he2⟩ := mem_filter.mp he
        have h3 := hE he1
        simp only [edges, mem_filter, mem_univ, true_and] at h3
        simp only [nbr, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        split_ifs with h4
        · exact h4 ▸ h3.2
        · exact (he2.resolve_left h4) ▸ h3.2.symm
      · intro e he e' he' hee
        obtain ⟨he1, he2⟩ := mem_filter.mp he
        obtain ⟨he1', he2'⟩ := mem_filter.mp he'
        have h3 := hE he1
        have h3' := hE he1'
        simp only [edges, mem_filter, mem_univ, true_and] at h3 h3'
        dsimp only at hee
        split_ifs at hee with h4 h5 h5
        · exact Prod.ext (h4.trans h5.symm) hee
        · have h6 := he2'.resolve_left h5
          exact absurd (h4 ▸ hee ▸ h3.1) (by rw [← h6]; exact not_lt.mpr h3'.1.le)
        · have h6 := he2.resolve_left h4
          exact absurd (h5 ▸ hee ▸ h3'.1) (by rw [← h6]; exact not_lt.mpr h3.1.le)
        · exact Prod.ext hee ((he2.resolve_left h4).trans (he2'.resolve_left h5).symm)
    exact_mod_cast h2.trans (le_sup (f := fun j => (nbr G j).card) (mem_univ i))
  -- The sum of the local factors over the colors at i.
  have hlocal : ∀ c : Coloring n q,
      (q:ℝ) - (1-β) * degMax G ≤ ∑ b : Fin q, pw β E₁ (Function.update c i b) := by
    intro c
    have h2 : ∀ b : Fin q, 1 - (1-β) * ∑ e ∈ E₁,
        (if Function.update c i b e.1 = Function.update c i b e.2 then (1:ℝ) else 0) ≤
          pw β E₁ (Function.update c i b) := fun b => by
      linarith [one_sub_pw (E := E₁) (z := Function.update c i b) h0]
    refine le_trans ?_ (sum_le_sum fun b _ => h2 b)
    rw [sum_sub_distrib, ← mul_sum, sum_comm]
    have h3 : ∀ e ∈ E₁, ∑ b : Fin q,
        (if Function.update c i b e.1 = Function.update c i b e.2 then (1:ℝ) else 0) ≤ 1 := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_filter.mp he
      have hne := hirr e he1
      rcases he2 with h4 | h4
      · have h5 : e.2 ≠ i := fun h => hne (h4.trans h.symm)
        have : ∀ b : Fin q, (if Function.update c i b e.1 = Function.update c i b e.2
            then (1:ℝ) else 0) = if b = c e.2 then 1 else 0 := by
          intro b; rw [h4, Function.update_self, Function.update_of_ne h5]
        simp only [this, sum_ite_eq', mem_univ, if_true, le_refl]
      · have h5 : e.1 ≠ i := fun h => hne (h.trans h4.symm)
        have : ∀ b : Fin q, (if Function.update c i b e.1 = Function.update c i b e.2
            then (1:ℝ) else 0) = if c e.1 = b then 1 else 0 := by
          intro b; rw [h4, Function.update_self, Function.update_of_ne h5]
        simp only [this, sum_ite_eq, mem_univ, if_true, le_refl]
    have h4 := sum_le_sum h3
    rw [sum_const, nsmul_eq_mul, mul_one] at h4
    have h5 : (1-β) * ∑ e ∈ E₁, ∑ b : Fin q,
        (if Function.update c i b e.1 = Function.update c i b e.2 then (1:ℝ) else 0) ≤
        (1-β) * degMax G := mul_le_mul_of_nonneg_left (h4.trans hcard) (by linarith)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  -- Reindex the fiber by the color at i.
  have hreindex : ∑ c ∈ T, pw β E c =
      ∑ c ∈ T, if c i = a then ∑ b : Fin q, pw β E (Function.update c i b) else 0 := by
    rw [← sum_filter]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => Function.update p.1 i p.2) (fun c => (Function.update c i a, c i))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c, b⟩ hc
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true, hT] at hc ⊢
      intro j hj
      rw [Function.update_of_ne (fun h : j = i => hj (by rw [h]; exact hi))]
      exact hc.1 j hj
    · intro c hc
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true, hT,
        Function.update_self] at hc ⊢
      intro j hj
      rw [Function.update_of_ne (fun h : j = i => hj (by rw [h]; exact hi))]
      exact hc j hj
    · rintro ⟨c, b⟩ hc
      simp only [mem_product, mem_filter, mem_univ, and_true] at hc
      simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
      rw [← hc.2, Function.update_eq_self]
    · intro c _
      simp only [Function.update_idem, Function.update_eq_self]
    · rintro ⟨c, b⟩ _; rfl
  rw [hreindex, mul_sum]
  refine sum_le_sum fun c _ => ?_
  split_ifs with hca
  · simp only [hsplit, hE₂, ← sum_mul]
    calc ((q:ℝ) - (1-β) * degMax G) * (pw β E₁ c * pw β E₂ c)
        = (((q:ℝ) - (1-β) * degMax G) * pw β E₁ c) * pw β E₂ c := by ring
      _ ≤ (∑ b : Fin q, pw β E₁ (Function.update c i b)) * pw β E₂ c := by
          refine mul_le_mul_of_nonneg_right ?_ (pw_nn h0)
          have h2 : 0 ≤ ∑ b : Fin q, pw β E₁ (Function.update c i b) :=
            sum_nonneg fun b _ => pw_nn h0
          rcases le_total 0 ((q:ℝ) - (1-β) * degMax G) with h3 | h3
          · exact (mul_le_of_le_one_right h3 (pw_le_one h0 h1)).trans (hlocal c)
          · exact (mul_nonpos_of_nonpos_of_nonneg h3 (pw_nn h0)).trans h2
  · rw [mul_zero]

/-- A proper coloring exists when the palette exceeds the degree. -/
theorem exists_proper (G : Graph n) (hq : degMax G < q) :
    ∃ x : Coloring n q, ∀ i j, G.Adj i j → x i ≠ x j := by
  have key : ∀ s : Finset (Fin n), ∃ x : Coloring n q,
      ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → x i ≠ x j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | insert a s ha ih =>
      obtain ⟨x, hx⟩ := ih
      have hc : ((nbr G a).image x).card < (univ : Finset (Fin q)).card := by
        rw [card_univ, Fintype.card_fin]
        exact card_image_le.trans_lt
          ((le_sup (f := fun j => (nbr G j).card) (mem_univ a)).trans_lt hq)
      obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card hc
      have hb' : ∀ j, G.Adj a j → x j ≠ b := fun j hj h =>
        hb (mem_image.mpr ⟨j, by simp [nbr, hj], h⟩)
      refine ⟨Function.update x a b, ?_⟩
      intro i hi j hj hij
      by_cases h1 : i = a
      · subst h1
        rw [Function.update_self, Function.update_of_ne hij.ne']
        exact (hb' j hij).symm
      · by_cases h2 : j = a
        · subst h2
          rw [Function.update_self, Function.update_of_ne h1]
          exact hb' i hij.symm
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hx i ((mem_insert.mp hi).resolve_left h1) j ((mem_insert.mp hj).resolve_left h2) hij
  obtain ⟨x, hx⟩ := key univ
  exact ⟨x, fun i j => hx i (mem_univ i) j (mem_univ j)⟩

theorem mono_eq_zero (G : Graph n) (x : Coloring n q) :
    mono G x = 0 ↔ ∀ i j, G.Adj i j → x i ≠ x j := by
  unfold mono
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij.ne with hlt | hlt
    · exact h (x := (i,j)) (by simp [edges, hlt, hij])
    · exact fun he => h (x := (j,i)) (by simp [edges, hlt, hij.symm]) he.symm
  · intro h e he
    simp only [edges, mem_filter, mem_univ, true_and] at he
    exact h _ _ he.2

theorem potts_nn (G : Graph n) (h0 : 0 ≤ β) (x : Coloring n q) : 0 ≤ pottsWeight G q β x :=
  pow_nonneg h0 _

theorem mass_pos (G : Graph n) (hq : 0 < q) (h0 : 0 ≤ β) (h : β = 0 → degMax G < q) :
    0 < mass (pottsWeight G q β) := by
  have : ∃ x, 0 < pottsWeight G q β x := by
    rcases h0.eq_or_lt with hb | hb
    · obtain ⟨x, hx⟩ := exists_proper G (h hb.symm)
      exact ⟨x, by rw [pottsWeight, (mono_eq_zero G x).mpr hx]; simp⟩
    · exact ⟨fun _ => ⟨0, hq⟩, pow_pos hb _⟩
  obtain ⟨x, hx⟩ := this
  exact sum_pos' (fun y _ => potts_nn G h0 y) ⟨x, mem_univ x, hx⟩

/-- Uniform one-site marginals, by permuting the palette. -/
theorem marginal (G : Graph n) (i : Fin n) (a : Fin q) :
    ∑ x, (if x i = a then pottsWeight G q β x else 0) = mass (pottsWeight G q β) / q := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.isLt; omega)
  have hsym : ∀ b : Fin q, ∑ x, (if x i = b then pottsWeight G q β x else 0) =
      ∑ x, (if x i = a then pottsWeight G q β x else 0) := by
    intro b
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (Equiv.swap a b)) _ _ fun x => ?_
    have h1 : (Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.swap a b)) x i = a ↔ x i = b := by
      simp only [Equiv.arrowCongr_apply, Function.comp, Equiv.refl_symm, Equiv.refl_apply]
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have h2 : pottsWeight G q β ((Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.swap a b)) x) =
        pottsWeight G q β x := by
      refine pw_congr fun e _ => ?_
      simp only [Equiv.arrowCongr_apply, Function.comp, Equiv.refl_symm, Equiv.refl_apply]
      exact (Equiv.swap a b).injective.eq_iff
    simp only [h1, h2]
  have htot : ∑ b : Fin q, ∑ x, (if x i = b then pottsWeight G q β x else 0) =
      mass (pottsWeight G q β) := by
    rw [sum_comm]
    simp [mass]
  simp only [hsym, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  rw [← htot, mul_div_cancel_left₀ _ hq]

end Forest.Low
