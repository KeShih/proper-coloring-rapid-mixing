import Endpoint.SingleFrame
import Endpoint.SectorSum
import Endpoint.Disjoint

/-! # Descent of the slow current across an isolated site

For a fixed pair, cutting the modes down to those marking a given tree
acts by a single half-difference. Intersecting those projections and
their complements isolates each exact set of marked trees.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest Endpoint.Pinning.Cube
open scoped Classical

namespace Endpoint.Palette

noncomputable section

namespace Isolated

section Projection

variable {K S D : Type*} [Fintype S] [DecidableEq K] [DecidableEq D]

def proj (ψ : K → S → ℝ) (A : Finset K) (f : S → ℝ) (x : S) : ℝ :=
  ∑ k ∈ A, ψ k x * coeff ψ f k

variable {ψ : K → S → ℝ} {P : Finset K}

theorem intersection (ho : ∀ i ∈ P, ∀ j ∈ P,
    ∑ x, ψ i x * ψ j x = if i = j then (1 : ℝ) else 0)
    {A B : Finset K} (ha : A ⊆ P) (hb : B ⊆ P) (f : S → ℝ) :
    proj ψ (A ∩ B) f = proj ψ A (proj ψ B f) := by
  have h (i) (hi : i ∈ A) :
      coeff ψ (proj ψ B f) i = if i ∈ B then coeff ψ f i else 0 := by
    change ∑ x, ψ i x * (∑ j ∈ B, ψ j x * coeff ψ f j) = _
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    calc
      _ = ∑ j ∈ B, if i = j then coeff ψ f j else 0 := by
        refine sum_congr rfl fun j hj => ?_
        rw [← sum_mul, ho i (ha hi) j (hb hj)]
        split <;> simp
      _ = _ := by simp
  funext x
  unfold proj
  rw [show A ∩ B = A.filter (fun k => k ∈ B) by ext; simp, sum_filter]
  refine sum_congr rfl fun k hk => ?_
  erw [h k hk]
  split <;> simp

def Preserves (ψ : K → S → ℝ) (R : S → S → Prop) (A : Finset K) : Prop :=
  ∀ f : S → ℝ, (∀ x y, R x y → f x = f y) →
    ∀ x y, R x y → proj ψ A f x = proj ψ A f y

theorem restrict_marks (ho : ∀ i ∈ P, ∀ j ∈ P,
    ∑ x, ψ i x * ψ j x = if i = j then (1 : ℝ) else 0)
    {R : S → S → Prop} (m : K → Finset D)
    (h : ∀ d, Preserves ψ R (P.filter fun k => d ∈ m k))
    {A : Finset K} (ha : A ⊆ P) (hA : Preserves ψ R A) (d : D) (b : Prop) :
    Preserves ψ R (A.filter fun k => (d ∈ m k ↔ b)) := by
  have ht : Preserves ψ R (A.filter fun k => d ∈ m k) := by
    have he : A.filter (fun k => d ∈ m k) = A ∩ P.filter (fun k => d ∈ m k) := by
      ext k
      simp only [mem_filter, mem_inter]
      exact ⟨fun e => ⟨e.1, ha e.1, e.2⟩, fun e => ⟨e.1, e.2.2⟩⟩
    intro f hf x y hxy
    rw [he, intersection ho ha (filter_subset _ _)]
    exact hA _ (h d _ hf) x y hxy
  by_cases hb : b
  · simpa [hb] using ht
  simp only [hb, iff_false]
  intro f hf x y hxy
  have he (z : S) : proj ψ (A.filter fun k => d ∉ m k) f z =
      proj ψ A f z - proj ψ (A.filter fun k => d ∈ m k) f z := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact sum_filter_add_sum_filter_not _ _ _
  rw [he, he, hA f hf x y hxy, ht f hf x y hxy]

theorem weighted [Fintype D] (ho : ∀ i ∈ P, ∀ j ∈ P,
    ∑ x, ψ i x * ψ j x = if i = j then (1 : ℝ) else 0)
    {R : S → S → Prop} (m : K → Finset D) (hm : ∀ k, (m k).Nonempty)
    (h : ∀ d, Preserves ψ R (P.filter fun k => d ∈ m k))
    (w : Finset D → ℝ) (f : S → ℝ) (hf : ∀ x y, R x y → f x = f y)
    (x y : S) (hr : R x y) :
    ∑ k ∈ P, ψ k x * (coeff ψ f k / w (m k)) =
    ∑ k ∈ P, ψ k y * (coeff ψ f k / w (m k)) := by
  have he (F : Finset D) : Preserves ψ R (P.filter fun k => m k = F) := by
    rcases F.eq_empty_or_nonempty with hF | ⟨d, hd⟩
    · have he : P.filter (fun k => m k = F) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun k hk =>
          (hm k).ne_empty ((mem_filter.mp hk).2.trans hF)
      rw [he]
      intro _ _ _ _ _
      simp [proj]
    let E := fun A : Finset D =>
      P.filter fun k => d ∈ m k ∧ ∀ j ∈ A, (j ∈ m k ↔ j ∈ F)
    have ha (A) : Preserves ψ R (E A) := by
      induction A using Finset.induction_on with
      | empty => simpa [E] using h d
      | @insert a A _ ih =>
        have he : E (insert a A) = (E A).filter fun k => (a ∈ m k ↔ a ∈ F) := by
          ext k
          simp [E, and_left_comm, and_comm]
        rw [he]
        convert restrict_marks ho m h (filter_subset _ _) ih a (a ∈ F) using 1
        ext k
        simp [E]
    have he : E univ = P.filter fun k => m k = F := by
      ext k
      simp only [E, mem_filter, mem_univ, forall_true_left]
      exact ⟨fun h => ⟨h.1, Finset.ext h.2.2⟩, fun h =>
        ⟨h.1, h.2.symm ▸ hd, fun _ => by rw [h.2]⟩⟩
    rw [← he]
    exact ha _
  have aux (z : S) (F : Finset D) :
      ∑ k ∈ P with m k = F, ψ k z * (coeff ψ f k / w (m k)) =
        proj ψ (P.filter fun k => m k = F) f z / w F := by
    rw [proj, sum_div]
    exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2, mul_div_assoc]
  rw [← sum_fiberwise P m (fun k => ψ k x * (coeff ψ f k / w (m k))),
    ← sum_fiberwise P m (fun k => ψ k y * (coeff ψ f k / w (m k)))]
  exact sum_congr rfl fun F _ => by rw [aux, aux, he F f hf x y hr]


end Projection

open Separate

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v : V}

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "P" => {x // x ∈ sector G L s σ T e}

def pairRows (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (p : Finset ℕ) : Finset (Walsh.Mode (B G L s σ)) :=
  univ.filter fun k => pair k = p

variable {a b : ℕ} {d : Finset V}

def one (p : Finset ℕ) (d : Finset V) (f : S → ℝ) :=
  proj (Walsh.rows W) ((pairRows G L s σ p).filter fun k => d ∈ Walsh.trees W k) f

def liftJ (j : J G L s σ) (t : I G L s σ j → Bool) : S := ⟨orient t, legal (spec j).1 t⟩

def nameJ (j : J G L s σ) : I G L s σ j ↪ Finset V := ⟨Subtype.val, Subtype.val_injective⟩

theorem cube_one (ha : Valid L a b) (d : Finset V) (f : S → ℝ) (x : S) :
    one {a,b} d f x =
      ∑ m : Walsh.Mask (I G L s σ (home ha x))
        with d ∈ Walsh.marked (nameJ (home ha x)) m,
        Walsh.extend (liftJ (home ha x)) m x *
        coeff (Walsh.extend (liftJ (home ha x))) f m := by
  unfold one proj pairRows
  rw [sum_filter, sum_filter, Fintype.sum_sigma]
  erw [sum_eq_single (home ha x)]
  · rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [if_pos (show pair (G := G) (L := L) (s := s) (σ := σ) ⟨home ha x,m⟩ = {a,b} from rfl)]
    rfl
  · intro j _ hj
    refine sum_eq_zero fun m _ => ?_
    split_ifs with hp hd
    · have he : Walsh.rows W ⟨j,m⟩ x = 0 := by
        apply sum_eq_zero
        intro t ht
        obtain ⟨u, hu⟩ := home_hit ha x
        have he : orient t = x.val := congrArg Subtype.val (mem_filter.mp ht).2
        exact (hj (same_cube (j := j) (l := home ha x) hp (he.trans hu.symm))).elim
      rw [he, zero_mul]
    · rfl
    · rfl
  · exact fun h => (h (mem_univ _)).elim

theorem absent (ha : Valid L a b) (f : S → ℝ) (x : S)
    (hd : ¬Active G L s x.val a b d) : one {a,b} d f x = 0 := by
  rw [cube_one ha]
  refine sum_eq_zero fun m hm => ?_
  obtain ⟨i, _, rfl⟩ := mem_map.mp (mem_filter.mp hm).2
  have h : i.val ∈ trees G L s (base G L s x.val a b) a b := i.property
  rw [base, stable] at h
  exact (hd (mem_trees.mp h)).elim

theorem present (ha : Valid L a b) (hp : ({a,b} : Finset ℕ) ⊆ T) (f : S → ℝ) (x : S)
    (hd : Active G L s x.val a b d) :
    ∃ y : S, extKey s T y.val = extKey s T x.val ∧
      (∀ i, y.val i = if i ∈ d then Equiv.swap a b (x.val i) else x.val i) ∧
      one {a,b} d f x = (f x - f y) / 2 := by
  let j := home ha x
  have hj : d ∈ trees G L s (base G L s x.val a b) a b := by
    rw [base, stable]
    exact mem_trees.mpr hd
  let i : I G L s σ j := ⟨d, hj⟩
  obtain ⟨t,ht⟩ := home_hit ha x
  let u := toggle t i
  have htx : liftJ j t = x := Subtype.ext ht
  refine ⟨liftJ j u, ?_, ?_, ?_⟩
  · have hk : ({j.val.2.1,j.val.2.2} : Finset ℕ) ⊆ T := hp
    exact (orient_key (j := j) hk u).trans ((orient_key (j := j) hk t).symm.trans
      (congrArg (extKey s T) ht))
  · intro l
    change orient u l = _
    rw [← ht]
    by_cases hl : l ∈ d
    · rw [if_pos hl]
      rcases on_toggle t i hl with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact h₂.trans ((Equiv.swap_apply_left a b).symm.trans
          (congrArg (Equiv.swap a b) h₁.symm))
      · exact h₂.trans ((Equiv.swap_apply_right a b).symm.trans
          (congrArg (Equiv.swap a b) h₁.symm))
    · rw [if_neg hl]
      by_cases hs : l ∈ s
      · by_contra hn
        have h : l ∈ changed s (orient t) (orient u) := mem_filter.mpr ⟨hs, Ne.symm hn⟩
        rw [show changed s (orient t) (orient u) = d from change_toggle ha.1 t i] at h
        exact hl h
      · exact ((mem_filter.mp (liftJ j u).property).2 l hs).trans
          ((mem_filter.mp (liftJ j t).property).2 l hs).symm
  · rw [cube_one ha]
    have hfilter : (univ.filter fun m : Walsh.Mask (I G L s σ j) =>
        d ∈ Walsh.marked (nameJ j) m) =
        univ.filter fun m : Walsh.Mask (I G L s σ j) => m.val i = true := by
      have h : d = nameJ j i := rfl
      ext m
      rw [h]
      simp [Walsh.marked]
    rw [hfilter, Walsh.bit_projection]
    have hinj : Function.Injective (liftJ j) := injective_lift j
    rw [sum_eq_single t]
    · rw [if_pos htx, htx]
      rfl
    · intro z _ hz
      exact if_neg (fun h => hz (hinj (h.trans htx.symm)))
    · simp

def Apart (G : SimpleGraph V) (s : Finset V) (e : V → Option ℕ) (v : V) :=
  ∀ i ∈ s, e i = none → ¬G.Adj v i

def related (s : Finset V) (T : Finset ℕ) (e : V → Option ℕ) (v : V) (x y : S) :=
  extKey s T x.val = e ∧ extKey s T y.val = e ∧ ∀ i, i ≠ v → x.val i = y.val i

theorem free_of_active {x : S} (hx : extKey s T x.val = e)
    (hp : ({a,b} : Finset ℕ) ⊆ T) (hd : Active G L s x.val a b d)
    (i : V) (hi : i ∈ d) : e i = none := by
  have hT : x.val i ∈ T := hp (by simpa using (hd.2.2.1 i hi).1)
  rw [← congrFun hx i]
  simp [extKey, hd.1 hi, hT]

theorem single {x : S} (hx : extKey s T x.val = e)
    (hp : ({a,b} : Finset ℕ) ⊆ T) (ha : Apart G s e v)
    (hd : Active G L s x.val a b d) (hv : v ∈ d) : d = {v} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hv)
  intro i hi
  let D := (↑d : Set V)
  have r : Relation.ReflTransGen (G.induce D).Adj (⟨v,hv⟩ : D) (⟨i,hi⟩ : D) :=
    (SimpleGraph.reachable_iff_reflTransGen ..).mp (hd.2.1.connected.preconnected _ _)
  suffices h : ∀ j : D, Relation.ReflTransGen (G.induce D).Adj (⟨v,hv⟩ : D) j →
      j.val = v from mem_singleton.mpr (h _ r)
  intro j h
  induction h with
  | refl => rfl
  | @tail a b _ hab ih =>
    have h : G.Adj a.val b.val := hab
    rw [ih] at h
    exact (ha b.val (hd.1 b.property) (free_of_active hx hp hd b.val b.property) h).elim

theorem transfer {x y : S} (h : related s T e v x y)
    (hp : ({a,b} : Finset ℕ) ⊆ T) (ha : Apart G s e v)
    (hn : v ∉ d) (hd : Active G L s x.val a b d) : Active G L s y.val a b d := by
  refine ⟨hd.1, hd.2.1, fun i hi => ?_, fun i hi j hij hj => ?_⟩
  · rw [← h.2.2 i (by rintro rfl; contradiction)]
    exact hd.2.2.1 i hi
  · have hjv : j ≠ v := by
      intro he
      subst j
      exact ha i (hd.1 hi) (free_of_active h.1 hp hd i hi) hij.symm
    exact hd.2.2.2 i hi j hij (by rw [h.2.2 _ hjv]; exact hj)

theorem single_zero (hab : Valid L a b) (hp : ({a,b} : Finset ℕ) ⊆ T)
    (f : S → ℝ) (hf : ∀ x y, related s T e v x y → f x = f y)
    (x : S) (hx : extKey s T x.val = e) : one {a,b} {v} f x = 0 := by
  by_cases hd : Active G L s x.val a b {v}
  · obtain ⟨y,hy,hc,he⟩ := present hab hp f x hd
    have hr : related s T e v x y :=
      ⟨hx, hy.trans hx, fun i hi => by simpa [hi] using (hc i).symm⟩
    rw [he, hf x y hr, sub_self, zero_div]
  · exact absent hab f x hd

theorem one_preserves (ha : Apart G s e v) {p : Finset ℕ} (hp : p ⊆ T) (d : Finset V) :
    Preserves (Walsh.rows W) (related s T e v)
      ((pairRows G L s σ p).filter fun k => d ∈ Walsh.trees W k) := by
  by_cases hm : ∃ k : M, pair k = p
  · obtain ⟨k, rfl⟩ := hm
    have hab := is_home (G := G) (L := L) (s := s) (σ := σ) k.1
    intro f hf x y h
    change one (pair k) d f x = one (pair k) d f y
    unfold pair at *
    have h' : related s T e v y x := ⟨h.2.1,h.1,fun i hi => (h.2.2 i hi).symm⟩
    by_cases hs : d = {v}
    · rw [hs, single_zero hab hp f hf x h.1, single_zero hab hp f hf y h.2.1]
    by_cases hx : Active G L s x.val k.1.val.2.1 k.1.val.2.2 d
    · have hn : v ∉ d := fun hv => hs (single h.1 hp ha hx hv)
      have hy := transfer h hp ha hn hx
      obtain ⟨z,hz,ez,ex⟩ := present hab hp f x hx
      obtain ⟨z',hz',ez',ey⟩ := present hab hp f y hy
      have hr : related s T e v z z' := by
        refine ⟨hz.trans h.1,hz'.trans h.2.1, fun i hi => ?_⟩
        rw [ez,ez',h.2.2 i hi]
      rw [ex,ey,hf x y h,hf z z' hr]
    · have hy : ¬Active G L s y.val k.1.val.2.1 k.1.val.2.2 d := by
        intro hy
        exact hx (transfer h' hp ha (fun hv => hs (single h.2.1 hp ha hy hv)) hy)
      rw [absent hab f x hx, absent hab f y hy]
  · push Not at hm
    intro f _ x y _
    simp [proj,pairRows,hm]

theorem pair_constant (ha : Apart G s e v) {p : Finset ℕ} (hp : p ⊆ T)
    (w : V → ℝ) (f : S → ℝ) (hf : ∀ x y, related s T e v x y → f x = f y)
    (x y : S) (hr : related s T e v x y) :
    action G L s σ (mass G L s σ w) f p x = action G L s σ (mass G L s σ w) f p y := by
  let w' := fun A : Finset (Finset V) => if h : A.Nonempty then
    A.inf' h (fun d => ∑ i ∈ d, w i) else 0
  have he (k : M) : w' (Walsh.trees W k) = mass G L s σ w k := by
    simp only [w', dif_pos (Walsh.trees_nonempty W k), mass]
  have ho : ∀ i ∈ pairRows G L s σ p, ∀ j ∈ pairRows G L s σ p,
      ∑ z, Walsh.rows W i z * Walsh.rows W j z = if i = j then (1 : ℝ) else 0 :=
    fun i hi j hj => orthogonal ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have h := weighted ho (Walsh.trees W) (Walsh.trees_nonempty W)
    (one_preserves ha hp) w' f hf x y hr
  simp_rw [he] at h
  exact h

theorem split_total (w : V → ℝ) (d : ↥(modes G L s σ T e) → Finset V)
    (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (f : S → ℝ) (x : P) :
    total (psi G L s σ T e) (slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i)
      (fun z => f z.val)) x =
      ∑ p ∈ T.powersetCard 2, action G L s σ (mass G L s σ w) f p x.val := by
  let u := slow (Walsh.rows W) (mass G L s σ w) f
  have he : slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i)
      (fun z => f z.val) = fun k => u k.val := by
    funext k
    have hm : mass G L s σ w k.val = ∑ i ∈ d k, w i :=
      le_antisymm (inf'_le _ (hd k).1) (le_inf' _ _ (hd k).2)
    exact congrArg₂ (· / ·) (restrict_coeff G L s σ T e f k) hm.symm
  rw [he, restrict_total]
  unfold action
  rw [sum_pairs]

/-- The slow current descends at an isolated vertex, including zero site
mass and ties among the marked components. -/
theorem constant (ha : Apart G s e v) (w : V → ℝ)
    (d : ↥(modes G L s σ T e) → Finset V)
    (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (u : ↥(deleted G L s σ T e v) → ℝ)
    {x y : P} (h : project G L s σ T e v x = project G L s σ T e v y) :
    let g := total (psi G L s σ T e) (slow (psi G L s σ T e)
      (fun k => ∑ i ∈ d k, w i) (u ∘ project G L s σ T e v))
    g x = g y := by
  let f := fun z : S => if hz : z ∈ sector G L s σ T e then
    u (project G L s σ T e v ⟨z,hz⟩) else 0
  have he : u ∘ project G L s σ T e v = fun z => f z.val := by
    funext z
    simp [f,z.property]
  have hf (z z' : S) (h : related s T e v z z') : f z = f z' := by
    simp only [f, dif_pos (mem_sector.mpr h.1), dif_pos (mem_sector.mpr h.2.1)]
    exact congrArg u (project_eq.mpr h.2.2)
  dsimp only
  rw [he, split_total w d hd, split_total w d hd]
  exact sum_congr rfl fun p hp => pair_constant ha (mem_powersetCard.mp hp).1 w f hf
    x.val y.val ⟨mem_sector.mp x.property,mem_sector.mp y.property,project_eq.mp h⟩

end Isolated

end

end Endpoint.Palette
