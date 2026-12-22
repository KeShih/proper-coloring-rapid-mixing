import Endpoint.DisjointMix
import Endpoint.PairBasis

/-! # Mixed terms for disjoint color pairs

The operator of a pair is local to the positions and values of its colors.
We first establish this at the level of matrix entries, then commute one
operator past the square root of the other.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest Endpoint.Pinning.Cube
open scoped Classical

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V} {σ : V → ℕ}

namespace Separate

variable {a b : ℕ} {x x' y y' : V → ℕ}

def agree (a b : ℕ) (x x' : V → ℕ) : Prop :=
  ∀ i, (x i = a ∨ x i = b ↔ x' i = a ∨ x' i = b) ∧
    ((x i = a ∨ x i = b) → x i = x' i)

theorem tree_eq (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (s : Finset V)
    (h : agree a b x x') : trees G L s x a b = trees G L s x' a b := by
  ext d
  simp only [mem_trees, Active, fun i => (h i).1]

def shift (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (s : Finset V)
    (h : agree a b x x') : Index G L s x a b ≃ Index G L s x' a b :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun d => by simp [tree_eq G L s h])

theorem orient_agree (h : agree a b x x')
    {t : Index G L s x a b → Bool} {u : Index G L s x' a b → Bool}
    (he : ∀ D, t D = u (shift G L s h D)) :
    agree a b (orient t) (orient u) := by
  intro i
  rw [in_pair, in_pair]
  refine ⟨(h i).1, fun hi => ?_⟩
  have hi' := (h i).2 hi
  by_cases hd : ∃ D : Index G L s x a b, i ∈ D.val
  · obtain ⟨D, hi⟩ := hd
    rw [inside t D hi, inside u (shift G L s h D) hi, hi', he]
  · push Not at hd
    rw [outside t hd, outside u (fun D => hd ((shift G L s h).symm D)), hi']

theorem base_agree (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (s : Finset V)
    (h : agree a b x x') : agree a b (base G L s x a b) (base G L s x' a b) := by
  apply orient_agree h
  intro D
  have hr := (h (root D)).2 ((act D).2.2.1 _ (root_mem D)).1
  unfold bits
  rw [root_eq (shift G L s h D) D rfl, hr]

theorem orient_rel (t : Index G L s x a b → Bool) (i : V)
    (hi : ¬ (x i = a ∨ x i = b)) : orient t i = x i :=
  outside t (fun D hD => hi ((act D).2.2.1 i hD).1)

section Transport

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def maskEq (e : D ≃ E) : Walsh.Mask D ≃ Walsh.Mask E :=
  Equiv.subtypeEquiv (e.arrowCongr (Equiv.refl Bool)) (by
    intro T
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, by simp [hi]⟩
    · rintro ⟨j, hj⟩
      exact ⟨e.symm j, hj⟩)

theorem row_eq (e : D ≃ E) (T : Walsh.Mask D) (z : D → Bool) :
    Walsh.row T.val z =
    Walsh.row (maskEq e T).val (e.arrowCongr (Equiv.refl Bool) z) := by
  let u := e.arrowCongr (Equiv.refl Bool)
  change Walsh.row T.val z = Walsh.row (u T.val) (u z)
  unfold Walsh.row
  rw [Fintype.card_congr u]
  congr 1
  exact Fintype.prod_equiv e _ _ fun i => by simp [u]

omit [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq E] in
theorem marked_eq (e : D ≃ E) (n : D ↪ Finset V) (m : E ↪ Finset V)
    (h : ∀ i, m (e i) = n i) (T : Walsh.Mask D) :
    Walsh.marked n T = Walsh.marked m (maskEq e T) := by
  have hv : (maskEq e T).val = (e.arrowCongr (Equiv.refl Bool)) T.val := rfl
  ext d
  simp only [Walsh.marked, hv, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e i, by simp [hi], h i⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e.symm i, hi, by simp [← h]⟩

end Transport

variable {X X' Y Y' : ↥(pinned G L s σ)}

def Valid (L : V → Finset ℕ) (a b : ℕ) :=
  a ≠ b ∧ pick a b = a ∧ a ∈ univ.biUnion L ∧ b ∈ univ.biUnion L

def home (v : Valid L a b) (X : ↥(pinned G L s σ)) : J G L s σ :=
  ⟨(base G L s X.val a b,a,b),
    mem_filter.mpr ⟨mem_product.mpr ⟨legal X.property _, mem_product.mpr v.2.2⟩,
      v.1, v.2.1, canonical (bits G L s X.val a b) v.1⟩⟩

theorem is_home (j : J G L s σ) : Valid L j.val.2.1 j.val.2.2 :=
  ⟨(spec j).2.1, (spec j).2.2.1, mem_product.mp (mem_product.mp (mem_filter.mp j.property).1).2⟩

theorem home_hit (v : Valid L a b) (X : ↥(pinned G L s σ)) :
    ∃ t : I G L s σ (home v X) → Bool, orient t = X.val := recover _ _ _ _ _ _

theorem same_agree (h : same {a,b} X X') : agree a b X.val X'.val := by
  simpa only [agree, same, mem_insert, mem_singleton] using h

theorem point (v : Valid L a b) (r : rel {a,b} X Y)
    (t : I G L s σ (home v X) → Bool) (i : V) (hi : ¬ (X.val i = a ∨ X.val i = b)) :
    orient t i = Y.val i := by
  have hr : X.val i = Y.val i :=
    (r i).resolve_left (fun h => hi (by simpa using h.1))
  have hb : ¬ (base G L s X.val a b i = a ∨ base G L s X.val a b i = b) :=
    fun h => hi ((in_pair (bits G L s X.val a b) i).mp h)
  exact (orient_rel t i hb).trans ((orient_rel (bits G L s X.val a b) i hi).trans hr)

def rebase (v : Valid L a b) (h : same {a,b} X X') :
    I G L s σ (home v X) ≃ I G L s σ (home v X') :=
  shift G L s (base_agree G L s (same_agree h))

theorem lift_test (v : Valid L a b) (h : same {a,b} X X')
    (r : rel {a,b} X Y) (r' : rel {a,b} X' Y') (hy : same {a,b} Y Y')
    (t : I G L s σ (home v X) → Bool) :
    let u := (rebase v h).arrowCongr (Equiv.refl Bool) t
    orient t = Y.val ↔ orient u = Y'.val := by
  intro u
  have ho : agree a b (orient t) (orient u) := by
    apply orient_agree (base_agree G L s (same_agree h))
    intro D
    change t D = ((rebase v h).arrowCongr (Equiv.refl Bool) t) (rebase v h D)
    exact congrArg t ((rebase v h).symm_apply_apply D).symm
  have hb (i) : orient t i = Y.val i ↔ orient u i = Y'.val i := by
    by_cases hi : X.val i = a ∨ X.val i = b
    · have h₁ := (ho i).2 ((in_pair t i).mpr
        ((in_pair (bits G L s X.val a b) i).mpr hi))
      have h₂ := (hy i).2 ((r.mem_iff i).mp (by simpa using hi))
      rw [h₁,h₂]
    · have hi' := mt (same_agree h i).1.mpr hi
      rw [point v r t i hi, point v r' u i hi']
      simp
  simp only [funext_iff, hb]

theorem rows_rebase (v : Valid L a b) (h : same {a,b} X X')
    (r : rel {a,b} X Y) (r' : rel {a,b} X' Y') (hy : same {a,b} Y Y')
    (T : Walsh.Mask (I G L s σ (home v X))) :
    Walsh.rows (B G L s σ) ⟨home v X,T⟩ Y =
      Walsh.rows (B G L s σ) ⟨home v X',maskEq (rebase v h) T⟩ Y' := by
  unfold Walsh.rows Walsh.extend
  rw [sum_filter, sum_filter]
  apply Fintype.sum_equiv ((rebase v h).arrowCongr (Equiv.refl Bool))
  intro t
  have he : (B G L s σ).lift (home v X) t = Y ↔
      (B G L s σ).lift (home v X') ((rebase v h).arrowCongr (Equiv.refl Bool) t) = Y' := by
    rw [← Subtype.val_inj, ← Subtype.val_inj]
    exact lift_test v h r r' hy t
  exact if_congr he (row_eq (rebase v h) T t) rfl

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}

def kernel (w : M → ℝ) (p : Finset ℕ) (X Y : S) : ℝ :=
  ∑ k : M with pair k = p, Walsh.rows W k X * (Walsh.rows W k Y / w k)

theorem kernel_home (w : M → ℝ) (v : Valid L a b) (X Y : S) :
    kernel w {a,b} X Y = ∑ T : Walsh.Mask (I G L s σ (home v X)),
      Walsh.rows W ⟨home v X,T⟩ X * (Walsh.rows W ⟨home v X,T⟩ Y / w ⟨home v X,T⟩) := by
  unfold kernel
  rw [sum_filter, Fintype.sum_sigma]
  erw [sum_eq_single (home v X)]
  · refine sum_congr rfl fun T _ => ?_
    rw [if_pos (show pair (G := G) (L := L) (s := s) (σ := σ) ⟨home v X,T⟩ = {a,b} from rfl)]
  · intro j _ hj
    refine sum_eq_zero fun T _ => ?_
    split_ifs with hp
    · have he : Walsh.rows W ⟨j,T⟩ X = 0 := by
        apply sum_eq_zero
        intro t ht
        obtain ⟨u, hu⟩ := home_hit v X
        have he : orient t = X.val := congrArg Subtype.val (mem_filter.mp ht).2
        exact (hj (same_cube (j := j) (l := home v X) hp (he.trans hu.symm))).elim
      rw [he, zero_mul]
    · rfl
  · exact fun h => (h (mem_univ _)).elim

theorem kernel_support (w : M → ℝ) (p : Finset ℕ) (X Y : S) (hn : ¬ rel p X Y) :
    kernel w p X Y = 0 := by
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨j,T⟩ := k
  rw [← (mem_filter.mp hk).2] at hn
  let r := (W).lift j
  by_cases h : ∃ t, r t = X
  · obtain ⟨t, ht⟩ := h
    subst X
    have he : Walsh.rows W ⟨j,T⟩ Y = 0 := by
      apply sum_eq_zero
      intro u hu
      have hu' : r u = Y := (mem_filter.mp hu).2
      subst Y
      apply (hn _).elim
      intro i
      change ((orient t i ∈ ({j.val.2.1,j.val.2.2} : Finset ℕ) ∧
        orient u i ∈ ({j.val.2.1,j.val.2.2} : Finset ℕ)) ∨ orient t i = orient u i)
      simp only [mem_insert, mem_singleton]
      by_cases h : j.val.1 i = j.val.2.1 ∨ j.val.1 i = j.val.2.2
      · exact Or.inl ⟨(in_pair t i).mpr h, (in_pair u i).mpr h⟩
      · exact Or.inr ((orient_rel t i h).trans (orient_rel u i h).symm)
    rw [he, zero_div, mul_zero]
  · have he : Walsh.rows W ⟨j,T⟩ X = 0 :=
      sum_eq_zero fun t ht => (h ⟨t, (mem_filter.mp ht).2⟩).elim
    rw [he, zero_mul]

def LocalWeight (w : M → ℝ) : Prop :=
  ∀ k l, pair k = pair l → Walsh.trees W k = Walsh.trees W l → w k = w l

private theorem unchanged {D : Type*} {P Q : D → Prop} (h : ∀ x, P x ↔ Q x)
    (i : Subtype P) :
    ((Equiv.subtypeEquiv (p := P) (q := Q) (Equiv.refl _) h) i).val = i.val := rfl

theorem same_marks (v : Valid L a b) (h : same {a,b} X X')
    (T : Walsh.Mask (I G L s σ (home v X))) :
    Walsh.trees W ⟨home v X,T⟩ = Walsh.trees W ⟨home v X',maskEq (rebase v h) T⟩ := by
  let n : I G L s σ (home v X) ↪ Finset V := ⟨Subtype.val, Subtype.val_injective⟩
  let n' : I G L s σ (home v X') ↪ Finset V := ⟨Subtype.val, Subtype.val_injective⟩
  have he (i : I G L s σ (home v X)) : n' (rebase v h i) = n i := by
    unfold n n' rebase shift
    exact unchanged (Q := fun d => d ∈ trees G L s (base G L s X'.val a b) a b)
      (fun d => by rw [show (home v X).val.1 = base G L s X.val a b from rfl]
                   exact Iff.of_eq (congrArg (fun A => d ∈ A)
                     (tree_eq G L s (base_agree G L s (same_agree h))))) i
  exact marked_eq (rebase v h) n n' he T

theorem kernel_stable {w : M → ℝ} (hw : LocalWeight w)
    (p : Finset ℕ) (X Y X' Y' : S)
    (r : rel p X Y) (r' : rel p X' Y') (h : same p X X') (hy : same p Y Y') :
    kernel w p X Y = kernel w p X' Y' := by
  by_cases hmode : ∃ k : M, pair k = p
  · obtain ⟨k,rfl⟩ := hmode
    have v := is_home (G := G) (L := L) (s := s) (σ := σ) k.1
    unfold pair at *
    rw [kernel_home w v, kernel_home w v]
    apply Fintype.sum_equiv (maskEq (rebase v h))
    intro T
    have he := hw ⟨home v X,T⟩ ⟨home v X',maskEq (rebase v h) T⟩ rfl (same_marks v h T)
    exact congrArg₂ HMul.hMul
      (rows_rebase v h (Y := X) (Y' := X') (fun _ => Or.inr rfl) (fun _ => Or.inr rfl) h T)
      (congrArg₂ HDiv.hDiv (rows_rebase v h r r' hy T) he)
  · push Not at hmode
    simp [kernel, hmode]

theorem action_kernel (w : M → ℝ) (f : S → ℝ) (p : Finset ℕ) (X : S) :
    action G L s σ w f p X = ∑ Y, kernel w p X Y * f Y := by
  unfold action slow coeff kernel
  simp only [sum_div, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem commute {w u : M → ℝ} (hw : LocalWeight w) (hu : LocalWeight u)
    {p t : Finset ℕ} (h : Disjoint p t) (f : S → ℝ) :
    action G L s σ w (action G L s σ u f t) p =
      action G L s σ u (action G L s σ w f p) t := by
  have hm := kernel_commute h (kernel_support w p) (kernel_stable hw p)
    (kernel_support u t) (kernel_stable hu t)
  funext X
  simp only [action_kernel, mul_sum, ← mul_assoc]
  rw [sum_comm, sum_comm (f := fun Y Z => kernel u t X Y * kernel w p Y Z * f Z)]
  simp only [← sum_mul, hm]

theorem bilinear (w : M → ℝ) (p : Finset ℕ) (f g : S → ℝ) :
    ∑ X, action G L s σ w f p X * g X =
      ∑ k : M with pair k = p, coeff (Walsh.rows W) f k * coeff (Walsh.rows W) g k / w k := by
  unfold action slow
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [show coeff (Walsh.rows W) g k = ∑ X, Walsh.rows W k X * g X from rfl,
    mul_sum, sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem coeff_action (w : M → ℝ) (p : Finset ℕ) (f : S → ℝ) {k : M} (hk : pair k = p) :
    coeff (Walsh.rows W) (action G L s σ w f p) k = coeff (Walsh.rows W) f k / w k := by
  change ∑ X, Walsh.rows W k X * (∑ j : M with pair j = p, Walsh.rows W j X *
    slow (Walsh.rows W) w f j) = _
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm, sum_eq_single k]
  · rw [← sum_mul, orthogonal rfl, if_pos rfl, one_mul]
    rfl
  · intro l hl hne
    rw [← sum_mul, orthogonal (hk.trans (mem_filter.mp hl).2.symm), if_neg hne.symm, zero_mul]
  · exact fun h => (h (mem_filter.mpr ⟨mem_univ _, hk⟩)).elim

theorem sqrt_pair (w : M → ℝ) (p : Finset ℕ) (f g : S → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∑ X, action G L s σ w f p X * g X =
      ∑ X, action G L s σ (fun k => Real.sqrt (w k)) g p X *
        action G L s σ (fun k => Real.sqrt (w k)) f p X := by
  rw [bilinear, bilinear]
  refine sum_congr rfl fun k hk => ?_
  rw [coeff_action _ _ _ (mem_filter.mp hk).2, ← mul_div_assoc, div_div,
    Real.mul_self_sqrt (hw k), mul_comm]

theorem positive (w : M → ℝ) (p : Finset ℕ) (f : S → ℝ) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ ∑ X, action G L s σ w f p X * f X := by
  rw [bilinear]
  exact sum_nonneg fun k _ => div_nonneg (mul_self_nonneg _) (hw k)

end Separate

open Separate in
/-- Mixed nonnegativity for arbitrary nonnegative masses determined by the
color pair and the marked trees. The minimum of the tree masses qualifies. -/
theorem disjoint_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (a : Walsh.Mode (B G L s σ) → ℝ)
    (f : ↥(pinned G L s σ) → ℝ) {p t : Finset ℕ} (h : Disjoint p t)
    (ha : ∀ k, 0 ≤ a k) (he : ∀ k l, pair k = pair l →
      Walsh.trees (B G L s σ) k = Walsh.trees (B G L s σ) l → a k = a l) :
    0 ≤ ∑ X, action G L s σ a f p X * action G L s σ a f t X := by
  have hs : LocalWeight (fun k => Real.sqrt (a k)) :=
    fun k l h₁ h₂ => congrArg Real.sqrt (he k l h₁ h₂)
  rw [sqrt_pair a p f _ ha, commute hs he h]
  exact positive a t _ ha

/-- Disjoint pairs contribute nonnegative mixed terms at arbitrary
positive site masses on the actual pinned coloring space. -/
theorem disjoint_mass (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (w : V → ℝ) (f : ↥(pinned G L s σ) → ℝ)
    {p t : Finset ℕ} (h : Disjoint p t) (hw : ∀ i, 0 < w i) :
    0 ≤ ∑ X, action G L s σ (mass G L s σ w) f p X *
      action G L s σ (mass G L s σ w) f t X := by
  apply disjoint_nonneg _ _ _ _ _ _ h
  · intro k
    exact le_inf' _ _ fun _ _ => sum_nonneg (fun i _ => (hw i).le)
  · intro k l _ he
    unfold mass
    exact (show ∀ (A D : Finset (Finset V)) (hA : A.Nonempty) (hD : D.Nonempty),
      A = D → A.inf' hA (fun T => ∑ i ∈ T, w i) = D.inf' hD (fun T => ∑ i ∈ T, w i) by
        rintro A D hA hD rfl; rfl) _ _ _ _ he

end

end Endpoint.Palette
