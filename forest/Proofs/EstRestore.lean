import Proofs.EstDelete

/-!
# Est: restoring edge factors on a colorable degree-list graph (proof of Lemma 11.2)

`paper/v4/main.tex`, proof of Lemma `count:failed`: "consider any colorable degree-list graph
`H` on `u` vertices.  Restore its factors one at a time, starting with all edges hard.
Restoring `β_e` at `e = ij` multiplies the partition function by at most `1 + uβ_e`.  Indeed,
erase `i` from each newly admitted assignment.  Its color is remembered at `j` and its weight is
at most `β_e` times the remaining weight.  By (eq:vertex-delete) with `b = 1`, the partition
function off `i` is at most `u` times the previous one."

* `sum_mono_le_pfOn_erase`: assignments monochromatic on `e = ij`, weighed off `i`, inject
  into the assignments of `V - i` (erase `i`; its color is remembered at `j`).
* `pfOn_restore_step`, `pfOn_restore`: `Z_T ≤ ∏_{e ∈ T} (1 + uβ_e) · Z_∅`.
* `pfOn_le_exp`: `Z_H ≤ exp(u · ∑_e β_e) · Z_hard`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable {n : ℕ}

/-- Factors restored on `T`; the other edges are hard. -/
def wSoft (β : Fin n → Fin n → ℚ) (T : EdgeSet n) : Fin n × Fin n → ℕ → ℕ → ℚ :=
  fun e a b => if a = b then (if e ∈ T then β e.1 e.2 else 0) else 1

theorem monoWeight_wSoft {E : EdgeSet n} {V : Finset (Fin n)} {β : Fin n → Fin n → ℚ}
    (hβ : ∀ e ∈ onSet E V, 0 ≤ β e.1 e.2 ∧ β e.1 e.2 ≤ 1) (T : EdgeSet n) :
    MonoWeight E V (wSoft β T) := by
  refine ⟨fun e he a b => ?_, fun e he a b => ?_, fun e _ a b hab => ?_⟩
  · unfold wSoft
    split_ifs
    · exact (hβ e he).1
    · exact le_rfl
    · exact zero_le_one
  · unfold wSoft
    split_ifs
    · exact (hβ e he).2
    · exact zero_le_one
    · exact le_rfl
  · unfold wSoft
    rw [if_neg hab]

/-- Dropping factors in `[0,1]` cannot decrease a product. -/
theorem prod_le_prod_of_subset_le_one {ι : Type*} {A B : Finset ι} (hAB : A ⊆ B) (f : ι → ℚ)
    (h0 : ∀ i ∈ B, 0 ≤ f i) (h1 : ∀ i ∈ B, f i ≤ 1) : ∏ i ∈ B, f i ≤ ∏ i ∈ A, f i := by
  rw [← Finset.prod_sdiff hAB]
  have hA : 0 ≤ ∏ i ∈ A, f i := Finset.prod_nonneg (fun i hi => h0 i (hAB hi))
  have hBA : ∏ i ∈ B \ A, f i ≤ 1 :=
    Finset.prod_le_one (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  calc (∏ i ∈ B \ A, f i) * ∏ i ∈ A, f i ≤ 1 * ∏ i ∈ A, f i :=
        mul_le_mul_of_nonneg_right hBA hA
    _ = ∏ i ∈ A, f i := one_mul _

/-- Erase `i` from the assignments monochromatic on `ij`: its color is remembered at `j`. -/
theorem sum_mono_le_pfOn_erase (Lst : Fin n → Finset ℕ) (E : EdgeSet n)
    (w : Fin n × Fin n → ℕ → ℕ → ℚ) (V : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hw0 : ∀ e ∈ onSet E (V.erase i), ∀ a b, 0 ≤ w e a b) :
    ∑ x ∈ (Fintype.piFinset (fun k => if k ∈ V then Lst k else ({0} : Finset ℕ))).filter
        (fun x => x i = x j),
        ∏ e ∈ onSet E (V.erase i), w e (x e.1) (x e.2)
      ≤ pfOn Lst E w (V.erase i) := by
  set P := (Fintype.piFinset (fun k => if k ∈ V then Lst k else ({0} : Finset ℕ))).filter
    (fun x => x i = x j) with hP
  set g : (Fin n → ℕ) → (Fin n → ℕ) := fun x => Function.update x i 0 with hg
  set f : (Fin n → ℕ) → ℚ := fun x => ∏ e ∈ onSet E (V.erase i), w e (x e.1) (x e.2) with hf
  have hfg : ∀ x, f (g x) = f x := by
    intro x
    refine Finset.prod_congr rfl (fun e he => ?_)
    obtain ⟨-, h1, h2⟩ := (pf_mem_onSet E _ e).mp he
    rw [hg]
    dsimp only
    rw [Function.update_of_ne (Finset.ne_of_mem_erase h1),
      Function.update_of_ne (Finset.ne_of_mem_erase h2)]
  have hinj : Set.InjOn g ↑P := by
    intro x hx x' hx' hxx
    have hxi : x i = x j := (Finset.mem_filter.mp hx).2
    have hxi' : x' i = x' j := (Finset.mem_filter.mp hx').2
    funext k
    by_cases hk : k = i
    · have hj1 := congrFun hxx j
      rw [hg] at hj1
      dsimp only at hj1
      rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne (Ne.symm hij)] at hj1
      rw [hk, hxi, hxi', hj1]
    · have hk1 := congrFun hxx k
      rw [hg] at hk1
      dsimp only at hk1
      rwa [Function.update_of_ne hk, Function.update_of_ne hk] at hk1
  have himg : P.image g ⊆
      Fintype.piFinset (fun k => if k ∈ V.erase i then Lst k else ({0} : Finset ℕ)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxm := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1
    refine Fintype.mem_piFinset.mpr (fun k => ?_)
    by_cases hk : k = i
    · rw [hk, if_neg (Finset.notMem_erase i V), hg]
      dsimp only
      rw [Function.update_self]
      exact Finset.mem_singleton_self 0
    · rw [hg]
      dsimp only
      rw [Function.update_of_ne hk]
      have h := hxm k
      by_cases hkV : k ∈ V
      · rw [if_pos hkV] at h
        rwa [if_pos (Finset.mem_erase.mpr ⟨hk, hkV⟩)]
      · rw [if_neg hkV] at h
        rwa [if_neg (fun h' => hkV (Finset.mem_of_mem_erase h'))]
  have hf0 : ∀ y, 0 ≤ f y := fun y =>
    Finset.prod_nonneg (fun e he => hw0 e he _ _)
  calc ∑ x ∈ P, f x = ∑ x ∈ P, f (g x) := Finset.sum_congr rfl (fun x _ => (hfg x).symm)
    _ = ∑ y ∈ P.image g, f y := (Finset.sum_image (f := f) hinj).symm
    _ ≤ ∑ y ∈ Fintype.piFinset (fun k => if k ∈ V.erase i then Lst k else ({0} : Finset ℕ)),
          f y := Finset.sum_le_sum_of_subset_of_nonneg himg (fun y _ _ => hf0 y)
    _ = pfOn Lst E w (V.erase i) := rfl

/-- The weight of an assignment on `V`. -/
def wtV (E : EdgeSet n) (V : Finset (Fin n)) (w : Fin n × Fin n → ℕ → ℕ → ℚ)
    (x : Fin n → ℕ) : ℚ :=
  ∏ e ∈ onSet E V, w e (x e.1) (x e.2)

theorem pfOn_eq_sum_wtV (Lst : Fin n → Finset ℕ) (E : EdgeSet n) (w : Fin n × Fin n → ℕ → ℕ → ℚ)
    (V : Finset (Fin n)) :
    pfOn Lst E w V
      = ∑ x ∈ Fintype.piFinset (fun k => if k ∈ V then Lst k else ({0} : Finset ℕ)),
          wtV E V w x := rfl

/-- Other edges see the same factor after restoring `e₀`. -/
theorem wSoft_insert_of_ne (β : Fin n → Fin n → ℚ) (T : EdgeSet n) {e e₀ : Fin n × Fin n}
    (he : e ≠ e₀) (a b : ℕ) : wSoft β (insert e₀ T) e a b = wSoft β T e a b := by
  unfold wSoft
  simp only [Finset.mem_insert, he, false_or]

/-- Pointwise: restoring `e₀` adds at most `β_{e₀}` times the weight off `e₀.1`, and only on
assignments monochromatic on `e₀`. -/
theorem wtV_insert_le {E : EdgeSet n} {V : Finset (Fin n)} {β : Fin n → Fin n → ℚ}
    (hβ : ∀ e ∈ onSet E V, 0 ≤ β e.1 e.2 ∧ β e.1 e.2 ≤ 1) {T : EdgeSet n}
    {e₀ : Fin n × Fin n} (he₀ : e₀ ∈ onSet E V) (x : Fin n → ℕ) :
    wtV E V (wSoft β (insert e₀ T)) x
      ≤ wtV E V (wSoft β T) x
        + if x e₀.1 = x e₀.2 then β e₀.1 e₀.2 * wtV E (V.erase e₀.1) (wSoft β T) x else 0 := by
  have hw := monoWeight_wSoft hβ T
  have hβ0 : 0 ≤ β e₀.1 e₀.2 := (hβ e₀ he₀).1
  have hwtT0 : 0 ≤ wtV E V (wSoft β T) x :=
    Finset.prod_nonneg (fun e he => hw.nonneg e he _ _)
  by_cases hm : x e₀.1 = x e₀.2
  · rw [if_pos hm]
    have hsplit : wtV E V (wSoft β (insert e₀ T)) x
        = β e₀.1 e₀.2 * ∏ e ∈ (onSet E V).erase e₀, wSoft β T e (x e.1) (x e.2) := by
      unfold wtV
      rw [← Finset.mul_prod_erase (onSet E V) _ he₀]
      congr 1
      · unfold wSoft
        rw [if_pos hm, if_pos (Finset.mem_insert_self e₀ T)]
      · exact Finset.prod_congr rfl
          (fun e he => wSoft_insert_of_ne β T (Finset.ne_of_mem_erase he) _ _)
    have hsub : onSet E (V.erase e₀.1) ⊆ (onSet E V).erase e₀ := by
      intro e he
      obtain ⟨heE, h1, h2⟩ := (pf_mem_onSet E _ e).mp he
      refine Finset.mem_erase.mpr ⟨?_, (pf_mem_onSet E V e).mpr
        ⟨heE, Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩⟩
      rintro rfl
      exact Finset.notMem_erase e.1 V h1
    have hdrop : ∏ e ∈ (onSet E V).erase e₀, wSoft β T e (x e.1) (x e.2)
        ≤ wtV E (V.erase e₀.1) (wSoft β T) x :=
      prod_le_prod_of_subset_le_one hsub _
        (fun e he => hw.nonneg e (Finset.mem_of_mem_erase he) _ _)
        (fun e he => hw.le_one e (Finset.mem_of_mem_erase he) _ _)
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left hdrop hβ0).trans (le_add_of_nonneg_left hwtT0)
  · rw [if_neg hm, add_zero]
    apply le_of_eq
    unfold wtV
    refine Finset.prod_congr rfl (fun e _ => ?_)
    by_cases he : e = e₀
    · subst he
      unfold wSoft
      rw [if_neg hm, if_neg hm]
    · exact wSoft_insert_of_ne β T he _ _

/-- **Restoring one factor multiplies the partition function by at most `1 + uβ_e`.** -/
theorem pfOn_restore_step {Lst : Fin n → Finset ℕ} {E : EdgeSet n} {V : Finset (Fin n)}
    {β : Fin n → Fin n → ℚ} (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hβ : ∀ e ∈ onSet E V, 0 ≤ β e.1 e.2 ∧ β e.1 e.2 ≤ 1)
    (hcard : ∀ v ∈ V, (nbV E V v).card ≤ (Lst v).card)
    (hcol : ∃ y : Fin n → ℕ, (∀ v ∈ V, y v ∈ Lst v) ∧ ∀ e ∈ onSet E V, y e.1 ≠ y e.2)
    {T : EdgeSet n} {e₀ : Fin n × Fin n} (he₀ : e₀ ∈ onSet E V) :
    pfOn Lst E (wSoft β (insert e₀ T)) V
      ≤ (1 + (V.card : ℚ) * β e₀.1 e₀.2) * pfOn Lst E (wSoft β T) V := by
  obtain ⟨he₀E, hi, -⟩ := (pf_mem_onSet E V e₀).mp he₀
  have hij : e₀.1 ≠ e₀.2 := hloop e₀ he₀E
  have hw := monoWeight_wSoft hβ T
  have hβ0 : 0 ≤ β e₀.1 e₀.2 := (hβ e₀ he₀).1
  have hmono : ∑ x ∈ Fintype.piFinset (fun k => if k ∈ V then Lst k else ({0} : Finset ℕ)),
        (if x e₀.1 = x e₀.2 then β e₀.1 e₀.2 * wtV E (V.erase e₀.1) (wSoft β T) x else 0)
      ≤ β e₀.1 e₀.2 * pfOn Lst E (wSoft β T) (V.erase e₀.1) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hβ0
    exact sum_mono_le_pfOn_erase Lst E (wSoft β T) V hij
      (fun e he a b => (monoWeight_mono hw (Finset.erase_subset _ _)).nonneg e he a b)
  have hdel : pfOn Lst E (wSoft β T) (V.erase e₀.1)
      ≤ (V.card : ℚ) * pfOn Lst E (wSoft β T) V :=
    pfOn_erase_le hloop hw hcard hcol hi
  rw [pfOn_eq_sum_wtV Lst E (wSoft β (insert e₀ T)) V]
  refine (Finset.sum_le_sum (fun x _ => wtV_insert_le hβ he₀ x)).trans ?_
  rw [Finset.sum_add_distrib, ← pfOn_eq_sum_wtV]
  have h2 := hmono.trans (mul_le_mul_of_nonneg_left hdel hβ0)
  have h3 := add_le_add (le_refl (pfOn Lst E (wSoft β T) V)) h2
  refine h3.trans (le_of_eq ?_)
  ring

/-- **Restoring the factors on `T`.** -/
theorem pfOn_restore {Lst : Fin n → Finset ℕ} {E : EdgeSet n} {V : Finset (Fin n)}
    {β : Fin n → Fin n → ℚ} (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hβ : ∀ e ∈ onSet E V, 0 ≤ β e.1 e.2 ∧ β e.1 e.2 ≤ 1)
    (hcard : ∀ v ∈ V, (nbV E V v).card ≤ (Lst v).card)
    (hcol : ∃ y : Fin n → ℕ, (∀ v ∈ V, y v ∈ Lst v) ∧ ∀ e ∈ onSet E V, y e.1 ≠ y e.2)
    (T : EdgeSet n) (hT : T ⊆ onSet E V) :
    pfOn Lst E (wSoft β T) V
      ≤ (∏ e ∈ T, (1 + (V.card : ℚ) * β e.1 e.2)) * pfOn Lst E (wSoft β ∅) V := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert e₀ T he₀T ih =>
    have he₀ : e₀ ∈ onSet E V := hT (Finset.mem_insert_self e₀ T)
    have ih' := ih (fun e he => hT (Finset.mem_insert_of_mem he))
    have hfac : 0 ≤ 1 + (V.card : ℚ) * β e₀.1 e₀.2 := by
      have := (hβ e₀ he₀).1
      positivity
    rw [Finset.prod_insert he₀T, mul_assoc]
    exact (pfOn_restore_step hloop hβ hcard hcol he₀).trans
      (mul_le_mul_of_nonneg_left ih' hfac)

/-- The fully restored weights are the original monochromatic factors. -/
theorem pfOn_wSoft_all (Lst : Fin n → Finset ℕ) (E : EdgeSet n) (V : Finset (Fin n))
    (β : Fin n → Fin n → ℚ) :
    pfOn Lst E (wSoft β (onSet E V)) V
      = pfOn Lst E (fun e a b => if a = b then β e.1 e.2 else 1) V := by
  unfold pfOn
  refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun e he => ?_))
  unfold wSoft
  rw [if_pos he]

/-- `1 + x ≤ eˣ` turned into a product bound. -/
theorem prod_one_add_le_exp {ι : Type*} (T : Finset ι) (a : ι → ℚ) (ha : ∀ i ∈ T, 0 ≤ a i) :
    ((∏ i ∈ T, (1 + a i) : ℚ) : ℝ) ≤ Real.exp (∑ i ∈ T, (a i : ℝ)) := by
  rw [Real.exp_sum]
  push_cast
  refine Finset.prod_le_prod (fun i hi => ?_) (fun i _ => ?_)
  · have := ha i hi
    have : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast this
    linarith
  · have := Real.add_one_le_exp (a i : ℝ)
    linarith

/-- **The colorable bound:** `Z_H ≤ exp(u · S_H) · Z_hard` on a colorable degree-list graph. -/
theorem pfOn_le_exp {Lst : Fin n → Finset ℕ} {E : EdgeSet n} {V : Finset (Fin n)}
    {β : Fin n → Fin n → ℚ} (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hβ : ∀ e ∈ onSet E V, 0 ≤ β e.1 e.2 ∧ β e.1 e.2 ≤ 1)
    (hcard : ∀ v ∈ V, (nbV E V v).card ≤ (Lst v).card)
    (hcol : ∃ y : Fin n → ℕ, (∀ v ∈ V, y v ∈ Lst v) ∧ ∀ e ∈ onSet E V, y e.1 ≠ y e.2) :
    (pfOn Lst E (fun e a b => if a = b then β e.1 e.2 else 1) V : ℝ)
      ≤ Real.exp ((V.card : ℝ) * ∑ e ∈ onSet E V, (β e.1 e.2 : ℝ))
          * (pfOn Lst E (wSoft β ∅) V : ℝ) := by
  have h := pfOn_restore hloop hβ hcard hcol (onSet E V) (Finset.Subset.refl _)
  rw [pfOn_wSoft_all] at h
  have h0 : (0 : ℚ) ≤ pfOn Lst E (wSoft β ∅) V := pfOn_nonneg (monoWeight_wSoft hβ ∅)
  have hprod := prod_one_add_le_exp (onSet E V) (fun e => (V.card : ℚ) * β e.1 e.2)
    (fun e he => mul_nonneg (Nat.cast_nonneg _) (hβ e he).1)
  have hR : (pfOn Lst E (fun e a b => if a = b then β e.1 e.2 else 1) V : ℝ)
      ≤ ((∏ e ∈ onSet E V, (1 + (V.card : ℚ) * β e.1 e.2) : ℚ) : ℝ)
          * (pfOn Lst E (wSoft β ∅) V : ℝ) := by
    exact_mod_cast h
  refine hR.trans (mul_le_mul_of_nonneg_right ?_ (by exact_mod_cast h0))
  refine hprod.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  push_cast
  rfl

end Forest.Est
