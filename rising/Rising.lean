/-
A Proof of Jerrum's Conjecture on Graph Colorings
Rapid Mixing with Two Spare Colors and Counting with None

Companion to the new entropy and mixing results. Lean 4.33.1.
This file builds on the coloring, thermal, and Potts libraries.
The exact statements and parameters are in the declarations below.

  Entropy with exchanges           Rising.Soft.entropy_with_exchanges
  Best variance constant           Rising.Sharp.sharp_variance
  Single-site lower bounds         Rising.Sharp.sharp_mixing
  Theorem I, serial chains         Rising.serial_chains
  Cost of a size limit             Rising.Sharp.cost_of_size_limit
  Nearby second spare              Rising.Nearby.mixing
  Unequal temperatures             Rising.Soft.unequal_temperatures
  List proposals                   Rising.Soft.proposal_mixing
  Theorem J, upper and lower       Rising.Low.theoremJ
  Colorwise tensorization          Rising.Parallel.colorwise
  Theorem I, parallel chains       Rising.Parallel.mixing
  WSK on ordinary colorings        Rising.Parallel.wsk_logarithmic
  Matching lower bound             Rising.Matching.lower

The final commands audit the axioms of 35 entry points.
-/

import Optimal.Base
import SpareOne.ConnAvail
import Optimal.Field
import Endpoint.Diagonal
import Optimal.Dom
import Optimal.Projection
import Optimal.StepJensen
import Optimal.Small
import Optimal.Step
import Optimal.Induction
import Optimal.BallDrop
import ColoringFiveQuarters.StarOperators
import Optimal.SqrtDrop
import Optimal.TV
import Optimal.LargeTV
import Endpoint.Leaf
import SpareOne.ConnLeaf
import SpareOne.Kernel
import SpareOne.KernelKempe
import Optimal.Ball
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Potts.WSK.Main
import Thermal.Uniform
import Potts.Counting.Basic

/-! ## Root -/
section
/-! # Paths with one distinguished vertex

We measure path length by testing arbitrary real functions with bounded
increments. Deleted vertices are ignored. The set F stays fixed, so the
result also applies directly to conditional laws. -/

open Finset ColoringFiveQuarters Endpoint.Pinning SpareOne

namespace Rising.Root
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {B F : Finset V} {x y σ : V → C} {i v : V} {K : ℝ}

def Legal (G : SimpleGraph V) (L : V → Finset C) (F : Finset V)
    (σ : V → C) (B : Finset V) (x : V → C) : Prop :=
  (∀ i ∈ B ∪ F, x i ∈ L i) ∧
  (∀ i ∈ B ∪ F, ∀ j ∈ B ∪ F, G.Adj i j → x i ≠ x j) ∧
  ∀ i ∈ F, x i = σ i

def Single (B : Finset V) (x y : V → C) : Prop :=
  (∀ i ∈ B, x i = y i) ∨ ∃ i ∈ B, ∀ j ∈ B, j ≠ i → x j = y j

def Exchange (G : SimpleGraph V) (B : Finset V) (x y : V → C) (v i : V) : Prop :=
  v ∈ B ∧ i ∈ B ∧ G.Adj v i ∧ x v = y i ∧ x i = y v ∧
    ∀ j ∈ B, j ≠ v → j ≠ i → x j = y j

def Loose (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (A : Finset V) (v : V) : Prop :=
  (G.neighborFinset v ∩ A).card + 2 ≤ (L v).card

def Bound (G : SimpleGraph V) (L : V → Finset C) (F : Finset V)
    (σ : V → C) (B : Finset V) (R : V → V → Prop) (f : (V → C) → ℝ)
    (K : ℝ) : Prop :=
  ∀ x y, Legal G L F σ B x → Legal G L F σ B y →
    (Single B x y ∨ ∃ v i, R v i ∧ Exchange G B x y v i) → |f x - f y| ≤ K

omit [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
lemma Legal.drop (hx : Legal G L F σ (insert v B) x) :
    Legal G L F σ B x := by
  have sub : B ∪ F ⊆ insert v B ∪ F := by
    rw [insert_union]
    exact subset_insert _ _
  exact ⟨fun i hi => hx.1 i (sub hi),
    fun i hi j hj => hx.2.1 i (sub hi) j (sub hj), hx.2.2⟩

omit [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
lemma Legal.extend {a : C} (hx : Legal G L F σ B x)
    (hv : v ∉ B ∪ F) (ha : FreeAt G L (B ∪ F) x v a) :
    Legal G L F σ (insert v B) (recolor x v a) := by
  have eq (i : V) (hi : i ∈ B ∪ F) : recolor x v a i = x i := by
    simp [recolor, ne_of_mem_of_not_mem hi hv]
  have self : recolor x v a v = a := by simp [recolor]
  unfold Legal
  rw [insert_union]
  refine ⟨?_, ?_, fun i hi => (eq i (mem_union_right _ hi)).trans (hx.2.2 i hi)⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [self]; exact ha.1
    · rw [eq i hi]; exact hx.1 i hi
  · intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hii <;> rcases mem_insert.mp hj with rfl | hj
    · exact (hij.ne rfl).elim
    · rw [self, eq j hj]; exact (ha.2 j hj hij).symm
    · rw [eq i hii, self]; exact ha.2 i hii hij.symm
    · rw [eq i hii, eq j hj]; exact hx.2.1 i hii j hj hij

omit [DecidableEq C] in
lemma Loose.mono {A D : Finset V} (h : Loose G L A v) (hsub : D ⊆ A) :
    Loose G L D v := by
  exact (Nat.add_le_add_right (card_le_card (inter_subset_inter (Subset.refl _) hsub)) 2).trans h

/-- If two extensions have no common available color, the changed site
takes the unique available color, and its former color can be used at v. -/
lemma obstruction {A : Finset V} (hL : G.degree v + 1 ≤ (L v).card)
    (hi : i ∈ A) (hd : ∀ j ∈ A, j ≠ i → x j = y j)
    (hn : ¬ ∃ a, FreeAt G L A x v a ∧ FreeAt G L A y v a) :
    ¬ Loose G L A v ∧ G.Adj v i ∧
    FreeAt G L A x v (y i) ∧ FreeAt G L A y v (x i) := by
  have lost (a : C) (ha : FreeAt G L A x v a) : G.Adj v i ∧ y i = a := by
    by_contra bad
    apply hn
    refine ⟨a, ha, ha.1, fun j hj adj h => ?_⟩
    by_cases e : j = i
    · subst j
      exact bad ⟨adj, h⟩
    · exact ha.2 j hj adj ((hd j hj e).trans h)
  obtain ⟨a, ha⟩ := exists_freeAt hL A x
  obtain ⟨adj, ya⟩ := lost a ha
  have uniq (c) (hc : FreeAt G L A x v c) : c = a := (lost c hc).2.symm.trans ya
  obtain ⟨hl, inj⟩ := freeAt_unique hL ha uniq
  refine ⟨fun h => ?_, adj, ya.symm ▸ ha, hl i hi adj, fun j hj hjv he => ?_⟩
  · let T := (G.neighborFinset v ∩ A).image x
    have hc : (insert a T).card < (L v).card := by
      have h₁ : T.card ≤ (G.neighborFinset v ∩ A).card := card_image_le
      have h₂ := card_insert_le a T
      unfold Loose at h
      omega
    obtain ⟨c, hc, hne⟩ := exists_mem_notMem_of_card_lt_card hc
    have hf : FreeAt G L A x v c := ⟨hc, fun j hj had e =>
      hne (mem_insert_of_mem (mem_image.mpr
        ⟨j, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr had, hj⟩, e⟩))⟩
    exact hne (mem_insert.mpr (Or.inl (uniq c hf)))
  · by_cases e : j = i
    · subst j
      exact ha.2 i hi adj (he.symm.trans ya)
    · exact e (inj j hj hjv i hi adj ((hd j hj e).trans he))

end Rising.Root
end


/-! ## Lift -/
section
/-! # Lifting a path after deleting a site -/

open Finset ColoringFiveQuarters Endpoint.Pinning SpareOne

namespace Rising.Root
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {B F : Finset V} {x y σ : V → C} {v : V} {K : ℝ}
  {R : V → V → Prop} {f : (V → C) → ℝ}

omit [Fintype V] [DecidableEq C] [DecidableRel G.Adj] in
private lemma same_bound (h : Bound G L F σ (insert v B) R f K)
    (hx : Legal G L F σ (insert v B) x) (hy : Legal G L F σ (insert v B) y)
    (he : ∀ j ∈ B, x j = y j) : |f x - f y| ≤ K := by
  refine h x y hx hy (Or.inl (Or.inr ⟨v, mem_insert_self .., ?_⟩))
  exact fun j hj hne => he j ((mem_insert.mp hj).resolve_left hne)

private lemma bridge (hL : G.degree v + 1 ≤ (L v).card)
    (hv : v ∉ B ∪ F)
    (allow : ¬ Loose G L (B ∪ F) v → ∀ i ∈ B, G.Adj v i → R v i)
    (h : Bound G L F σ (insert v B) R f K)
    (hx : Legal G L F σ B x) (hy : Legal G L F σ B y)
    (hs : Single B x y) :
    ∃ a b, FreeAt G L (B ∪ F) x v a ∧ FreeAt G L (B ∪ F) y v b ∧
      |f (recolor x v a) - f (recolor y v b)| ≤ K := by
  have hn (j : V) (hj : j ∈ B) : j ≠ v := ne_of_mem_of_not_mem (mem_union_left F hj) hv
  by_cases hc : ∃ a, FreeAt G L (B ∪ F) x v a ∧ FreeAt G L (B ∪ F) y v a
  · obtain ⟨a, ha, hb⟩ := hc
    refine ⟨a, a, ha, hb, h _ _ (hx.extend hv ha) (hy.extend hv hb) (Or.inl ?_)⟩
    rcases hs with hs | ⟨i, hi, he⟩
    · left
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [recolor]
      · simp [recolor, hn j hj, hs j hj]
    · right
      refine ⟨i, mem_insert_of_mem hi, ?_⟩
      intro j hj hji
      rcases mem_insert.mp hj with rfl | hj
      · simp [recolor]
      · simp [recolor, hn j hj, he j hj hji]
  have fixed (j) (hj : j ∈ F) : x j = y j := (hx.2.2 j hj).trans (hy.2.2 j hj).symm
  rcases hs with he | ⟨i, hi, he⟩
  · obtain ⟨a, ha⟩ := exists_freeAt hL (B ∪ F) x
    exfalso
    refine hc ⟨a, ha, ha.1, ?_⟩
    intro j hj hji e
    exact ha.2 j hj hji (((mem_union.mp hj).elim (he j) (fixed j)).trans e)
  · have he' (j) (hj : j ∈ B ∪ F) (hne : j ≠ i) : x j = y j :=
      (mem_union.mp hj).elim (fun h => he j h hne) (fixed j)
    obtain ⟨ht, adj, ha, hb⟩ := obstruction hL (mem_union_left F hi) he' hc
    refine ⟨y i, x i, ha, hb, h _ _ (hx.extend hv ha) (hy.extend hv hb)
      (Or.inr ⟨v, i, allow ht i hi adj, mem_insert_self .., mem_insert_of_mem hi, adj,
        by simp [recolor, hn i hi], by simp [recolor, hn i hi], ?_⟩)⟩
    intro j hj hjv hji
    simp [recolor, hjv, he j ((mem_insert.mp hj).resolve_left hjv) hji]

def Singles (G : SimpleGraph V) (L : V → Finset C) (F : Finset V)
    (σ : V → C) (B : Finset V) : Prop :=
  ∀ (K : ℝ), 0 ≤ K → ∀ f : (V → C) → ℝ, Bound G L F σ B (fun _ _ => False) f K →
    ∀ x y, Legal G L F σ B x → Legal G L F σ B y → |f x - f y| ≤ 5 ^ B.card * K

private lemma three {a b c d k m : ℝ} (h₁ : |a-b| ≤ k) (h₂ : |b-c| ≤ m)
    (h₃ : |c-d| ≤ k) : |a-d| ≤ 2*k + m := by
  rw [abs_le] at *
  constructor <;> linarith

/-- A singleton-only path on the residual set lifts with a factor at
most five in the bound on increments. Only the restored site can swap. -/
lemma lift (hL : G.degree v + 1 ≤ (L v).card) (hv : v ∉ B ∪ F)
    (allow : ¬ Loose G L (B ∪ F) v → ∀ i ∈ B, G.Adj v i → R v i)
    (ih : Singles G L F σ B) (hK : 0 ≤ K) (h : Bound G L F σ (insert v B) R f K)
    (hx : Legal G L F σ (insert v B) x) (hy : Legal G L F σ (insert v B) y) :
    |f x - f y| ≤ 5 ^ (insert v B).card * K := by
  choose c hc using exists_freeAt hL (B ∪ F)
  let g := fun z => recolor z v (c z)
  have ext {z} (hz : Legal G L F σ B z) : Legal G L F σ (insert v B) (g z) :=
    hz.extend hv (hc z)
  have eq (z : V → C) (j : V) (hj : j ∈ B) (a : C) : recolor z v a j = z j := by
    simp [recolor, ne_of_mem_of_not_mem (mem_union_left F hj) hv]
  have hh : Bound G L F σ B (fun _ _ => False) (fun z => f (g z)) (3*K) := by
    intro u w hu hw step
    rcases step with step | ⟨_, _, bad, _⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := bridge hL hv allow h hu hw step
      rw [show 3*K = 2*K + K by ring]
      refine three (same_bound h (ext hu) (hu.extend hv ha) ?_) hab
        (same_bound h (hw.extend hv hb) (ext hw) ?_)
      · intro j hj
        exact (eq u j hj _).trans (eq u j hj _).symm
      · intro j hj
        exact (eq w j hj _).trans (eq w j hj _).symm
    · exact bad.elim
  have hm := ih (3*K) (by positivity) _ hh x y hx.drop hy.drop
  have h1 := same_bound h hx (ext hx.drop) (fun j hj => (eq x j hj _).symm)
  have h2 := same_bound h (ext hy.drop) hy (fun j hj => eq y j hj _)
  refine (three h1 hm h2).trans ?_
  rw [card_insert_of_notMem (fun h => hv (mem_union_left F h)), pow_succ]
  have hk : K ≤ (5:ℝ)^B.card * K :=
    le_mul_of_one_le_left hK (one_le_pow₀ (by norm_num))
  linarith only [hk]

end Rising.Root
end


/-! ## Peel -/
section
/-! # Deleting vertices with a second spare -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Rising.Root
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {B F : Finset V} {x y σ : V → C} {v : V} {K : ℝ}
  {R : V → V → Prop} {f : (V → C) → ℝ}

def Peels (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (F B : Finset V) : Prop :=
  ∀ A ⊆ B, A.Nonempty → ∃ i ∈ A, Loose G L (A ∪ F) i

/-- An edge leaving each nontrivial cut of the active graph. -/
def Joined (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ A ⊂ B, A.Nonempty → ∃ i ∈ A, ∃ j ∈ B, j ∉ A ∧ G.Adj i j

lemma delete_loose (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hd : Disjoint B F) (hp : Peels G L F B) : Singles G L F σ B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro K hK f h x y hx hy
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simpa using h x y hx hy (Or.inl (Or.inl (by simp)))
    obtain ⟨v, hv, hl⟩ := hp B Subset.rfl hB
    have sub : B.erase v ⊆ B := erase_subset _ _
    have hvF := disjoint_left.mp hd hv
    have hp' : Peels G L F (B.erase v) :=
      fun A hA => hp A (Subset.trans hA sub)
    have hs := ih _ (erase_ssubset hv) (hd.mono_left sub) hp'
    have hl' : Loose G L (B.erase v ∪ F) v := hl.mono (union_subset_union sub Subset.rfl)
    have hn : v ∉ B.erase v ∪ F := by simp [hvF]
    rw [← insert_erase hv] at h hx hy ⊢
    exact lift (hL v) hn (fun ht => (ht hl').elim) hs hK h hx hy

omit [DecidableEq C] in
lemma loose_of_missing (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    {A : Finset V} {i j : V} (had : G.Adj i j) (hj : j ∉ A) :
    Loose G L A i := by
  have hsub : G.neighborFinset i ∩ A ⊂ G.neighborFinset i := by
    refine ⟨inter_subset_left, fun h => hj ?_⟩
    exact (mem_inter.mp (h ((G.mem_neighborFinset i j).mpr had))).2
  have hcard := card_lt_card hsub
  rw [G.card_neighborFinset_eq_degree] at hcard
  exact Nat.add_le_add_right hcard 1 |>.trans (hL i)

omit [DecidableEq C] in
lemma peels_after_cut (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hd : Disjoint B F) (hj : Joined G B)
    {A : Finset V} (hs : A ⊂ B) (ha : A.Nonempty) :
    ∃ i ∈ A, Loose G L (A ∪ F) i := by
  obtain ⟨i, hi, j, hjB, hjA, hij⟩ := hj A hs ha
  have hjF := disjoint_left.mp hd hjB
  exact ⟨i, hi, loose_of_missing hL hij (by simp [hjA, hjF])⟩

/-- One site with two available colors in the worst case suffices. -/
theorem loose_paths (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hd : Disjoint B F)
    (hj : Joined G B) (hv : v ∈ B) (hl : G.degree v + 2 ≤ (L v).card) :
    Singles G L F σ B := by
  apply delete_loose hL hd
  intro A hA ha
  rcases eq_or_ssubset_of_subset hA with rfl | hs
  · refine ⟨v, hv, ?_⟩
    have hc := card_le_card (show G.neighborFinset v ∩ (A ∪ F) ⊆ G.neighborFinset v
      from inter_subset_left)
    rw [G.card_neighborFinset_eq_degree] at hc
    exact (Nat.add_le_add_right hc 2).trans hl
  · exact peels_after_cut hL hd hj hs ha

/-- The root is arbitrary. No exchange away from it is used. -/
theorem root_paths (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hd : Disjoint B F)
    (hj : Joined G B) (hv : v ∈ B)
    (allow : ∀ i ∈ B, G.Adj v i → R v i)
    (hK : 0 ≤ K) (h : Bound G L F σ B R f K)
    (hx : Legal G L F σ B x) (hy : Legal G L F σ B y) :
    |f x - f y| ≤ 5 ^ B.card * K := by
  have sub : B.erase v ⊆ B := erase_subset _ _
  have hp : Peels G L F (B.erase v) := by
    intro A hA ha
    exact peels_after_cut hL hd hj (Finset.ssubset_of_subset_of_ssubset hA (erase_ssubset hv)) ha
  have hs : Singles G L F σ (B.erase v) := delete_loose hL (hd.mono_left sub) hp
  have hn : v ∉ B.erase v ∪ F := by simp [disjoint_left.mp hd hv]
  rw [← insert_erase hv] at h hx hy ⊢
  exact lift (hL v) hn (fun _ i hi => allow i (sub hi)) hs hK h hx hy

omit [DecidableRel G.Adj] in
lemma joined_univ (hc : G.Connected) : Joined G (univ : Finset V) := by
  intro A hs ha
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, _, hb⟩ := (ssubset_iff_of_subset hs.1).mp hs
  by_contra! h
  apply hb
  have hr := (SimpleGraph.reachable_iff_reflTransGen a b).mp (hc a b)
  clear hb
  induction hr with
  | refl => exact ha
  | @tail u w _ huv ih =>
    by_contra hw
    exact h u (ih (mem_univ _)) w (mem_univ _) hw huv

end Rising.Root
end


/-! ## Components -/
section
/-! # Conditional paths on arbitrary graphs -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Rising.Root
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {B s A : Finset V} {x y σ : V → C} {v : V} {K : ℝ}
  {R : V → V → Prop} {f : (V → C) → ℝ}

def Tight (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (i : V) : Prop :=
  (L i).card = G.degree i + 1

def Move (G : SimpleGraph V) (s : Finset V) (R : V → V → Prop) (x y : V → C) : Prop :=
  (∃ i ∈ s, ∀ j, j ≠ i → x j = y j) ∨
  ∃ i ∈ s, ∃ j ∈ s, R i j ∧ Exchange G univ x y i j

lemma legal_pinned : Legal G L Bᶜ σ B x ↔ x ∈ pinned G L B σ := by
  rw [pinned, mem_filter, mem_Ω_iff]
  simp only [Legal, union_compl, mem_univ, forall_const, mem_compl, IsProper, and_assoc]

lemma subpin (hx : x ∈ pinned G L s σ) (hB : B ⊆ s)
    (hy : y ∈ pinned G L B x) : y ∈ pinned G L s σ := by
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1, fun i hi => ?_⟩
  rw [(mem_filter.mp hy).2 i (fun h => hi (hB h)), (mem_filter.mp hx).2 i hi]

lemma pin_bound (hK : 0 ≤ K) (hx : x ∈ pinned G L s σ) (hB : B ⊆ s)
    (h : ∀ z ∈ pinned G L s σ, ∀ w ∈ pinned G L s σ, Move G s R z w → |f z - f w| ≤ K) :
    Bound G L Bᶜ x B R f K := by
  intro z w hz hw hm
  rw [legal_pinned] at hz hw
  have he (i : V) (hi : i ∉ B) : z i = w i :=
    ((mem_filter.mp hz).2 i hi).trans ((mem_filter.mp hw).2 i hi).symm
  have hstep := h z (subpin hx hB hz) w (subpin hx hB hw)
  rcases hm with (h' | ⟨i, hi, hu⟩) | ⟨i,j,hr,hi,hj,had,he₁,he₂,hu⟩
  · have : z = w := funext fun i => by
      by_cases hi : i ∈ B
      · exact h' i hi
      · exact he i hi
    simpa [this] using hK
  · refine hstep (Or.inl ⟨i, hB hi, fun j hj => ?_⟩)
    by_cases e : j ∈ B
    · exact hu j e hj
    · exact he j e
  · refine hstep (Or.inr ⟨i, hB hi, j, hB hj, hr, mem_univ _, mem_univ _, had, he₁, he₂, ?_⟩)
    intro k _ hki hkj
    by_cases e : k ∈ B
    · exact hu k e hki hkj
    · exact he k e

/-- The list sizes refer to the initial unpinned graph. -/
theorem on_component (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hj : Joined G B) (hn : B.Nonempty)
    (hR : ∀ i ∈ B, ∀ j ∈ B, G.Adj i j → Tight G L i → Tight G L j → R i j)
    (hK : 0 ≤ K) (h : Bound G L Bᶜ σ B R f K)
    (hx : Legal G L Bᶜ σ B x) (hy : Legal G L Bᶜ σ B y) :
    |f x - f y| ≤ 5^B.card * K := by
  have hd : Disjoint B Bᶜ := disjoint_compl_right
  by_cases hs : ∃ i ∈ B, G.degree i + 2 ≤ (L i).card
  · obtain ⟨i, hi, hl⟩ := hs
    refine loose_paths hL hd hj hi hl K hK f ?_ x y hx hy
    intro z w hz hw step
    rcases step with step | ⟨_, _, bad, _⟩
    · exact h z w hz hw (Or.inl step)
    · exact bad.elim
  · push Not at hs
    have ht (i) (hi : i ∈ B) : Tight G L i := by
      unfold Tight
      have := hs i hi
      have := hL i
      omega
    obtain ⟨i, hi⟩ := hn
    exact root_paths hL hd hj hi (fun j hj had => hR i hi j hj had (ht i hi) (ht j hj))
      hK h hx hy

private lemma paste (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ)
    (he : ∀ j ∉ B, x j = y j)
    (cut : ∀ i ∈ A, ∀ j ∈ B, j ∉ A → ¬G.Adj i j) :
    (fun i => if i ∈ A then y i else x i) ∈ pinned G L s σ := by
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  obtain ⟨xl,xp⟩ := (mem_Ω_iff ..).mp hx₁
  obtain ⟨yl,yp⟩ := (mem_Ω_iff ..).mp hy₁
  refine mem_filter.mpr ⟨(mem_Ω_iff ..).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    dsimp only
    split
    · exact yl i
    · exact xl i
  · intro i j hij
    dsimp only
    split <;> split
    · exact yp i j hij
    · rename_i hi hj
      rw [he j (fun hj' => cut i hi j hj' hj hij)]
      exact yp i j hij
    · rename_i hi hj
      rw [he i (fun hi' => cut j hj i hi' hi hij.symm)]
      exact yp i j hij
    · exact xp i j hij
  · intro i hi
    simp [hx₂ i hi, hy₂ i hi]

theorem paths (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hR : ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → Tight G L i → Tight G L j → R i j)
    (hK : 0 ≤ K)
    (h : ∀ z ∈ pinned G L s σ, ∀ w ∈ pinned G L s σ, Move G s R z w → |f z - f w| ≤ K)
    (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ) :
    |f x - f y| ≤ 5^s.card * K := by
  suffices hh : ∀ B ⊆ s, ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ,
      (∀ j ∉ B, x j = y j) → |f x - f y| ≤ 5^B.card * K from
    hh s Subset.rfl x hx y hy fun j hj =>
      ((mem_filter.mp hx).2 j hj).trans ((mem_filter.mp hy).2 j hj).symm
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro hB x hx y hy he
    rcases B.eq_empty_or_nonempty with rfl | hn
    · have e := funext fun j => he j (notMem_empty _)
      simpa [e] using hK
    by_cases hj : Joined G B
    · have hx' : x ∈ pinned G L B x := mem_filter.mpr ⟨(mem_filter.mp hx).1, fun _ _ => rfl⟩
      have hy' : y ∈ pinned G L B x :=
        mem_filter.mpr ⟨(mem_filter.mp hy).1, fun j hj => (he j hj).symm⟩
      exact on_component hL hj hn (fun i hi j hj => hR i (hB hi) j (hB hj)) hK
        (pin_bound hK hx hB h) (legal_pinned.mpr hx') (legal_pinned.mpr hy')
    unfold Joined at hj
    push Not at hj
    obtain ⟨A, hA, ha, cut⟩ := hj
    have hs : B \ A ⊂ B := by
      refine ⟨sdiff_subset, fun bad => ?_⟩
      obtain ⟨i, hi⟩ := ha
      exact (mem_sdiff.mp (bad (hA.1 hi))).2 hi
    let z := fun i => if i ∈ A then y i else x i
    have hz : z ∈ pinned G L s σ := paste hx hy he cut
    have h₁ := ih _ hA (Subset.trans hA.1 hB) x hx z hz
      (fun j hj => by simp [z, hj])
    have h₂ := ih _ hs (Subset.trans hs.1 hB) z hz y hy (by
      intro j hj
      by_cases hj' : j ∈ A
      · simp [z, hj']
      · simp [z, hj', he j (fun hjB => hj (mem_sdiff.mpr ⟨hjB,hj'⟩))])
    have mul {D : Finset V} (hD : D ⊂ B) :
        5 * ((5:ℝ)^D.card * K) ≤ 5^B.card * K := by
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_lt_card hD)) hK
    have ht := abs_sub_le (f x) (f z) (f y)
    linarith only [ht, h₁, h₂, mul hA, mul hs, abs_nonneg (f x - f y)]

end Rising.Root
end


/-! ## Field -/
section
/-! # Pinned colorings as a weighted list instance

We keep the original vertex type. A pinned vertex is isolated with its color
fixed by a singleton list. Its old neighbors lose that color from their lists.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

noncomputable section
open Optimal
namespace Rising.Projection

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q S : ℕ} {L : V → Finset ℕ} {s : Finset V} {σ : V → ℕ}

private def pinGraph (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ s ∧ j ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private instance (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    DecidableRel (pinGraph G s).Adj :=
  inferInstanceAs (DecidableRel fun i j => G.Adj i j ∧ i ∈ s ∧ j ∈ s)

private def pinLists (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (i : V) : Finset ℕ :=
  if i ∈ s then residual G L s σ i else {σ i}

private lemma pinLists_subset (hσ : σ ∈ Ω G L) (s : Finset V) (i : V) :
    pinLists G L s σ i ⊆ L i := by
  intro a ha
  unfold pinLists at ha
  split_ifs at ha
  · exact (mem_sdiff.mp ha).1
  · rw [mem_singleton.mp ha]
    exact ((mem_Ω_iff _ _ _).mp hσ).1 i

private lemma pinGraph_space (hσ : σ ∈ Ω G L) (s : Finset V) :
    Ω (pinGraph G s) (pinLists G L s σ) = pinned G L s σ := by
  ext x
  rw [mem_Ω_iff, pinned, mem_filter, mem_Ω_iff]
  constructor
  · rintro ⟨hlist, hproper⟩
    have hf (i) (hi : i ∉ s) : x i = σ i := by
      simpa [pinLists, hi] using hlist i
    have he (i j) (hij : G.Adj i j) (hi : i ∈ s) (hj : j ∉ s) : x i ≠ x j := by
      have h := hlist i
      rw [pinLists, if_pos hi] at h
      intro heq
      exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨j,
        mem_sdiff.mpr ⟨(G.mem_neighborFinset i j).mpr hij, hj⟩, (hf j hj).symm.trans heq.symm⟩)
    refine ⟨⟨fun i => pinLists_subset hσ s i (hlist i), fun i j hij => ?_⟩, hf⟩
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · exact hproper i j ⟨hij, hi, hj⟩
    · exact he i j hij hi hj
    · exact (he j i hij.symm hj hi).symm
    · rw [hf i hi, hf j hj]
      exact ((mem_Ω_iff _ _ _).mp hσ).2 i j hij
  · rintro ⟨hx, hf⟩
    refine ⟨fun i => ?_, fun i j hij => hx.2 i j hij.1⟩
    unfold pinLists
    split_ifs with hi
    · exact mem_residual (G := G) (L := L) (s := s) (σ := σ)
        (mem_filter.mpr ⟨(mem_Ω_iff _ _ _).mpr hx, hf⟩) i
    · exact mem_singleton.mpr (hf i hi)

private lemma pinGraph_degree (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (i : V) : (pinGraph G s).degree i = if i ∈ s then liveDeg G s i else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hadj (j) : (pinGraph G s).Adj i j ↔ G.Adj i j ∧ i ∈ s ∧ j ∈ s := Iff.rfl
  split_ifs with hi
  · have h : (pinGraph G s).neighborFinset i = s.filter (G.Adj i) := by
      ext j
      simp [hadj, hi, and_comm]
    rw [h, liveDeg]
  · have h : (pinGraph G s).neighborFinset i = ∅ := by
      ext j
      simp [hadj, hi]
    rw [h, card_empty]

private lemma pinLists_card (hL : ∀ i, G.degree i + S ≤ (L i).card)
    (σ : V → ℕ) (i : V) (hi : i ∈ s) :
    (S : ℝ) + liveDeg G s i ≤ (pinLists G L s σ i).card := by
  have hn : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by
    ext j
    simp [and_comm]
  have hc := card_sdiff_add_card_inter (G.neighborFinset i) s
  rw [hn, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have him : ((G.neighborFinset i \ s).image σ).card ≤ (G.neighborFinset i \ s).card :=
    card_image_le
  have hb := le_card_sdiff ((G.neighborFinset i \ s).image σ) (L i)
  have hd := hL i
  rw [pinLists, if_pos hi, Endpoint.Pinning.residual, liveDeg]
  exact_mod_cast (show S + (s.filter (G.Adj i)).card ≤
    ((L i) \ ((G.neighborFinset i \ s).image σ)).card by omega)

private lemma rate_mass_le {d b a r m : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (ha : 0 < a)
    (hr : r ≤ 1 - (d / b) / a) (hm : b * a ≤ m) : r * m ≤ m - d := by
  rw [div_div] at hr
  have hr' : d / (b * a) ≤ 1 - r := by linarith
  have hr0 : 0 ≤ 1 - r := (div_nonneg hd (mul_pos hb ha).le).trans hr'
  have hd' : d ≤ (1 - r) * m :=
    ((div_le_iff₀ (mul_pos hb ha)).mp hr').trans (mul_le_mul_of_nonneg_left hm hr0)
  linarith

/-- Restrict the weighted list estimate to a pinned list coloring space.
Only values of the tilt occurring on the fiber need satisfy the field bounds. -/
theorem tiltSI {α ρ : V → ℝ}
    (hq : ∀ i, L i ⊆ range q) (hs : 0 < S) (hL : ∀ i, G.degree i + S ≤ (L i).card) (hσ : σ ∈ Ω G L)
    (ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1)
    (hr : ∀ i ∈ s, 0 < ρ i ∧
      ρ i ≤ 1 - ((liveDeg G s i : ℝ) / ((S : ℝ) + liveDeg G s i)) / α i) :
    TiltSI (pinned G L s σ) s α ρ := by
  intro w hw u
  let h := fun i a => if i ∈ s then max (α i) (min (w i a) 1) else 1
  let v := fun i a => if i ∈ s then u i a else 0
  let r := fun i => if i ∈ s then ρ i else 1
  have hh (i) (a) : 0 < h i a ∧ h i a ≤ 1 := by
    unfold h
    split_ifs with hi
    · exact ⟨(ha i hi).1.trans_le (le_max_left _ _),
        max_le (ha i hi).2 (min_le_right _ _)⟩
    · exact ⟨one_pos, le_rfl⟩
  have hr' (i : V) : 0 < r i ∧ r i * (∑ a ∈ pinLists G L s σ i, h i a) ≤
      (∑ a ∈ pinLists G L s σ i, h i a) - (pinGraph G s).degree i := by
    rw [pinGraph_degree]
    by_cases hi : i ∈ s
    · rw [if_pos hi, show r i = ρ i by simp [r, hi]]
      refine ⟨(hr i hi).1, rate_mass_le (Nat.cast_nonneg _) (by positivity)
        (ha i hi).1 (hr i hi).2 ?_⟩
      calc
        _ ≤ ((pinLists G L s σ i).card : ℝ) * α i :=
          mul_le_mul_of_nonneg_right (pinLists_card hL σ i hi) (ha i hi).1.le
        _ = ∑ _a ∈ pinLists G L s σ i, α i := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun a _ => by
          unfold h
          rw [if_pos hi]
          exact le_max_left _ _
    · simp [r, hi]
  have hne : (Ω (pinGraph G s) (pinLists G L s σ)).Nonempty :=
    (pinGraph_space hσ s).symm ▸ pinned_nonempty hσ s
  have hsi := Field.listFieldSI (h := h) (u := v) (ρ := r) (fun i => Subset.trans (pinLists_subset hσ s i) (hq i)) hne
    (fun i a _ => hh i a) hr'
  have hg (x : V → ℕ) : (∑ i, v i (x i)) = ∑ i ∈ s, u i (x i) := by
    simp only [v, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hu (x : V → ℕ) : (∑ i, (v i (x i)) ^ 2 / r i) =
      ∑ i ∈ s, (u i (x i)) ^ 2 / ρ i := by
    rw [← sum_subset (subset_univ s) (f := fun i => (v i (x i)) ^ 2 / r i)
      (fun i _ hi => by simp [v, hi])]
    exact sum_congr rfl fun i hi => by simp [v, r, hi]
  have hW (x) (hx : x ∈ pinned G L s σ) : wt univ h x = wt s w x := by
    unfold wt
    rw [← prod_subset (subset_univ s) (f := fun i => h i (x i)) (fun i _ hi => by simp [h, hi])]
    exact prod_congr rfl fun i hi => by
      simp only [h, if_pos hi, min_eq_left (hw i hi x hx).2, max_eq_right (hw i hi x hx).1]
  dsimp only at hsi ⊢
  rw [pinGraph_space hσ s] at hsi
  simp_rw [hg, hu] at hsi
  have hsum (F : (V → ℕ) → ℝ) :
      ∑ x ∈ pinned G L s σ, wt univ h x * F x =
      ∑ x ∈ pinned G L s σ, wt s w x * F x :=
    sum_congr rfl fun x hx => by rw [hW x hx]
  rw [sum_congr rfl hW, hsum, hsum, hsum] at hsi
  exact hsi

end Rising.Projection
end
end


/-! ## DomLarge -/
section
/-! # Single-site resampling under a feasible pinning -/

open Finset ColoringFiveQuarters Endpoint.Pinning

open Optimal
namespace Rising.Projection

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {S : ℕ} {L : V → Finset ℕ} {s : Finset V} {σ : V → ℕ} {i : V}

/-- At any live site the heat bath preserves the uniform pinned measure. -/
lemma mean_resample (hi : i ∈ s) (f : (V → ℕ) → ℝ) :
    finE (pinned G L s σ) (Pv G L i f) =
      finE (pinned G L s σ) f := by
  let X := fun x : V → ℕ => recolor x i 0
  refine Eq.trans ?_ (finE_given _ X f)
  refine finE_congr _ fun x hx => ?_
  have hxΩ := (mem_filter.mp hx).1
  have hxfix := (mem_filter.mp hx).2
  have hX : (pinned G L s σ).filter (fun y => X y = X x) =
      pinned G L {i} x := by
    ext y
    simp only [pinned, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hy, _⟩, he⟩
      refine ⟨hy, fun j hj => ?_⟩
      simpa [X, recolor, hj] using congrFun he j
    · rintro ⟨hy, he⟩
      refine ⟨⟨hy, fun j hj => ?_⟩, ?_⟩
      · exact (he j (by rintro rfl; contradiction)).trans (hxfix j hj)
      · funext j
        by_cases hj : j = i
        · simp [X, recolor, hj]
        · simpa [X, recolor, hj] using he j hj
  rw [given, hX]
  exact Pv_singleton (mem_filter.mpr ⟨hxΩ, fun _ _ => rfl⟩) f

end Rising.Projection


/-! # Avoiding a color under the pinned law -/

open Finset ColoringFiveQuarters Endpoint.Pinning

open Optimal
namespace Rising.Projection

private lemma avoid_one {d : ℝ} (hd : 2 ≤ d) (C : Finset ℕ) (hC : d ≤ C.card) (a : ℕ) :
    1 ≤ Real.exp (2 / d) * (((C.erase a).card : ℝ) / C.card) := by
  have he : C.card ≤ (C.erase a).card + 1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  have he' : (C.card : ℝ) ≤ (C.erase a).card + 1 := by exact_mod_cast he
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : (0 : ℝ) < C.card), one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Nat.cast_nonneg _))
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  have h : 1 ≤ 2 * ((C.erase a).card : ℝ) / d := by
    rw [le_div_iff₀ (by linarith : 0 < d)]
    linarith
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : ℕ} {L : V → Finset ℕ} {s : Finset V} {σ : V → ℕ}

private lemma avoid_step (hs : 2 ≤ S) (hq : ∀ i, G.degree i + S ≤ (L i).card) {i : V} {A : Finset V}
    (hi : i ∉ A) (a : ℕ) (x : V → ℕ) :
    (if ∀ j ∈ A, x j ≠ a then (1 : ℝ) else 0) ≤ Real.exp (2 / (S : ℝ)) *
      Pv G L i (fun y => if ∀ j ∈ insert i A, y j ≠ a then (1 : ℝ) else 0) x := by
  let C := avail G L x i
  have hd : (2 : ℝ) ≤ S := by exact_mod_cast hs
  have hC : (S : ℝ) ≤ C.card := by
    have hb := availCard_ge_sub_degree G L x i
    have := hq i
    exact_mod_cast (show S ≤ availCard G L x i by omega)
  unfold Pv
  split
  next h =>
    refine (avoid_one hd C hC a).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (Real.exp_pos _).le)
    calc
      ((C.erase a).card : ℝ) = ∑ _ ∈ C.erase a, (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ C, if ∀ j ∈ insert i A, recolor x i c j ≠ a then (1 : ℝ) else 0 := by
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset a C) ?_)
        · refine sum_le_sum fun c hc => ?_
          have hg : ∀ j ∈ insert i A, recolor x i c j ≠ a := by
            rw [forall_mem_insert]
            refine ⟨by simpa [recolor] using (mem_erase.mp hc).1, fun j hj => ?_⟩
            have hji : j ≠ i := by rintro rfl; contradiction
            simpa [recolor, hji] using h j hj
          rw [if_pos hg]
        · intro c _ _
          split <;> norm_num
  next =>
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (sum_nonneg fun _ _ => by dsimp only; split <;> norm_num) (Nat.cast_nonneg _))

/-- The probability that all live vertices of A avoid a fixed color is bounded
below by exposing their colors one vertex at a time. -/
lemma avoid_pinned (hs : 2 ≤ S) (hq : ∀ i, G.degree i + S ≤ (L i).card) (hσ : σ ∈ Ω G L)
    (A : Finset V) (hA : A ⊆ s) (a : ℕ) :
    1 ≤ Real.exp (2 * ((A.card : ℝ) / (S : ℝ))) *
      finE (pinned G L s σ) (fun x => if ∀ j ∈ A, x j ≠ a then (1 : ℝ) else 0) := by
  induction A using Finset.induction_on with
  | empty => simp [finE_const _ (pinned_nonempty hσ s)]
  | @insert i A hi ih =>
    obtain ⟨his, hAs⟩ := insert_subset_iff.mp hA
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_div, mul_add,
      ← mul_div_assoc (2 : ℝ) 1, mul_one, Real.exp_add, mul_assoc]
    refine (ih hAs).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← mean_resample his (fun y => if ∀ j ∈ insert i A, y j ≠ a then (1 : ℝ) else 0),
      ← finE_smul]
    exact finE_mono _ (fun x _ => avoid_step hs hq hi a x)

end Rising.Projection


/-! # Conditional density bounds under arbitrary feasible pinnings

We work directly in the pinned space. If a color is available in one state,
it remains available in any other state whose live neighbors avoid it. The
two available list sizes differ by at most the number of live neighbors.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

open Optimal
namespace Rising.Projection

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {S : ℕ} {L : V → Finset ℕ} {s : Finset V} {σ x y : V → ℕ} {i : V}

lemma dom_recolor (hi : i ∈ s) (hx : x ∈ pinned G L s σ)
    {a : ℕ} (ha : a ∈ avail G L x i) :
    recolor x i a ∈ pinned G L s σ := by
  obtain ⟨hxΩ, hxfix⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨recolor_mem_Ω hxΩ ha, fun j hj => ?_⟩
  have hji : j ≠ i := by rintro rfl; contradiction
  simpa [recolor, hji] using hxfix j hj

private lemma dom_transfer (hx : x ∈ pinned G L s σ)
    (hy : y ∈ pinned G L s σ)
    {a : ℕ} (ha : a ∈ avail G L x i)
    (h : ∀ j ∈ s.filter (G.Adj i), y j ≠ a) :
    a ∈ avail G L y i := by
  obtain ⟨hal, hav⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hal, fun j hij => ?_⟩
  by_cases hj : j ∈ s
  · exact h j (mem_filter.mpr ⟨hj, hij⟩)
  · rw [(mem_filter.mp hy).2 j hj, ← (mem_filter.mp hx).2 j hj]
    exact hav j hij

private lemma dom_ratio (hs : 2 ≤ S) (hq : ∀ i, G.degree i + S ≤ (L i).card) (i : V)
    (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ) :
    (availCard G L y i : ℝ) ≤
      (availCard G L x i : ℝ) *
        Real.exp ((liveDeg G s i : ℝ) / (S : ℝ)) := by
  have hsub : avail G L y i ⊆
      avail G L x i ∪ (s.filter (G.Adj i)).image x := by
    intro a ha
    by_cases hm : a ∈ (s.filter (G.Adj i)).image x
    · exact mem_union_right _ hm
    · exact mem_union_left _ (dom_transfer hy hx ha
        (fun j hj hja => hm (mem_image.mpr ⟨j, hj, hja⟩)))
  have hc : availCard G L y i ≤ availCard G L x i +
      liveDeg G s i :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  have hmin : (S : ℝ) ≤ (availCard G L x i : ℝ) := by
    have hl := availCard_ge_sub_degree G L x i
    have := hq i
    exact_mod_cast (show S ≤ availCard G L x i by omega)
  have hq' : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  calc
    _ ≤ (availCard G L x i : ℝ) + liveDeg G s i := by exact_mod_cast hc
    _ = (availCard G L x i : ℝ) + (S : ℝ) *
        ((liveDeg G s i : ℝ) / (S : ℝ)) := by
      rw [mul_div_cancel₀ _ hq'.ne']
    _ ≤ (availCard G L x i : ℝ) + (availCard G L x i : ℝ) *
        ((liveDeg G s i : ℝ) / (S : ℝ)) := by
      gcongr
    _ ≤ _ := by
      simpa [mul_add, add_comm] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp
          ((liveDeg G s i : ℝ) / (S : ℝ)))
          (Nat.cast_nonneg (α := ℝ) (availCard G L x i))

lemma dom_Pv_eq (g : ℕ → ℝ) :
    Pv G L i (fun z => g (z i)) x =
      (∑ a ∈ avail G L x i, g a) / (availCard G L x i : ℝ) := by
  simp [Pv, recolor]

private lemma dom_sum (hs : 2 ≤ S) (hq : ∀ i, G.degree i + S ≤ (L i).card) (hi : i ∈ s)
    (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ)
    {g : ℕ → ℝ} (hg : ∀ z ∈ pinned G L s σ, 0 ≤ g (z i)) :
    (∑ a ∈ avail G L x i, g a *
      (if ∀ j ∈ s.filter (G.Adj i), y j ≠ a then (1 : ℝ) else 0)) ≤
      ((availCard G L x i : ℝ) *
        Real.exp ((liveDeg G s i : ℝ) / (S : ℝ))) *
      Pv G L i (fun z => g (z i)) y := by
  have hgy : ∀ a ∈ avail G L y i, 0 ≤ g a := by
    intro a ha
    simpa [recolor] using hg _ (dom_recolor hi hy ha)
  have hpos : 0 < (availCard G L y i : ℝ) :=
    Nat.cast_pos.mpr (availCard_pos (mem_filter.mp hy).1 i)
  rw [dom_Pv_eq]
  calc
    _ ≤ ∑ a ∈ avail G L y i, g a := by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact dom_transfer hx hy (mem_filter.mp ha).1 (mem_filter.mp ha).2
      · exact fun a ha _ => hgy a ha
    _ = (availCard G L y i : ℝ) *
        ((∑ a ∈ avail G L y i, g a) /
          (availCard G L y i : ℝ)) := (mul_div_cancel₀ _ hpos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (dom_ratio hs hq i hx hy)
      (div_nonneg (sum_nonneg hgy) hpos.le)

private lemma dom_Pv (hs : 2 ≤ S) (hq : ∀ i, G.degree i + S ≤ (L i).card) (hi : i ∈ s)
    (hx : x ∈ pinned G L s σ)
    {g : ℕ → ℝ} (hg : ∀ z ∈ pinned G L s σ, 0 ≤ g (z i))
    (havoid : ∀ a : ℕ, 1 ≤
      Real.exp (2 * ((liveDeg G s i : ℝ) / (S : ℝ))) *
        finE (pinned G L s σ) (fun y =>
          if ∀ j ∈ s.filter (G.Adj i), y j ≠ a then (1 : ℝ) else 0)) :
    Pv G L i (fun z => g (z i)) x ≤
      Real.exp (3 * ((liveDeg G s i : ℝ) / (S : ℝ))) *
        finE (pinned G L s σ) (fun z => g (z i)) := by
  let T := pinned G L s σ
  let A := avail G L x i
  let b : ℝ := availCard G L x i
  let d := (liveDeg G s i : ℝ) / (S : ℝ)
  let I (a : ℕ) (y : V → ℕ) : ℝ := if ∀ j ∈ s.filter (G.Adj i), y j ≠ a then 1 else 0
  have hb : 0 < b := Nat.cast_pos.mpr (availCard_pos (mem_filter.mp hx).1 i)
  rw [dom_Pv_eq, div_le_iff₀ hb]
  calc
    _ ≤ Real.exp (2*d) * ∑ a ∈ A, finE T (fun y => g a * I a y) := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      have hga : 0 ≤ g a := by simpa [recolor] using hg _ (dom_recolor hi hx ha)
      rw [finE_smul, mul_left_comm]
      exact le_mul_of_one_le_right hga (havoid a)
    _ = Real.exp (2*d) * finE T (fun y => ∑ a ∈ A, g a * I a y) := by
      unfold finE
      rw [← sum_div, sum_comm]
    _ ≤ Real.exp (2*d) * finE T (fun y =>
        (b * Real.exp d) * Pv G L i (fun z => g (z i)) y) := by
      exact mul_le_mul_of_nonneg_left
        (finE_mono _ fun y hy => dom_sum hs hq hi hx hy hg) (Real.exp_pos _).le
    _ = Real.exp (3*d) * finE T (fun z => g (z i)) * b := by
      rw [finE_smul, mean_resample hi, show 3*d = 2*d + d by ring, Real.exp_add]
      ring

/-- Relative to its marginal, the conditional distribution at a live vertex
costs a factor exponential in its live degree divided by the palette surplus. -/
theorem dom_large (hs : 2 ≤ S) (hq : ∀ i, G.degree i + S ≤ (L i).card) (hσ : σ ∈ Ω G L) :
    Dom (pinned G L s σ) s (fun i =>
      Real.exp (3 * ((liveDeg G s i : ℝ) / (S : ℝ)))) := by
  intro i hi g hg h hh hconst
  rw [← mean_resample hi (fun x => g (x i) * h x), ← finE_smul]
  refine finE_mono _ fun x hx => ?_
  have hp : Pv G L i (fun y => g (y i) * h y) x =
      Pv G L i (fun y => g (y i)) x * h x := by
    unfold Pv
    rw [div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have he := hconst _ (dom_recolor hi hx ha) x hx
      (fun j hj => by simp [recolor, hj])
    exact congrArg (fun r => g (recolor x i a i) * r) he
  rw [hp]
  exact mul_le_mul_of_nonneg_right
    (dom_Pv hs hq hi hx hg (avoid_pinned hs hq hσ (s.filter (G.Adj i)) (filter_subset _ _))) (hh x hx)

end Rising.Projection
end


/-! ## Repair -/
section
/-! # Inserting an available color with one spare

A feasible color at i may be forced by changing only i and the neighbors
currently using that color. Those neighbors form an independent set. -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising.Projection

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V}
  {σ x y : V → ℕ} {i : V} {a : ℕ}

lemma replace_at_neighbor (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (x : V → ℕ) (a : ℕ) {i j : V} (had : G.Adj i j) :
    ∃ b ∈ L j, b ≠ a ∧ ∀ k, G.Adj j k → k ≠ i → x k ≠ b := by
  let t := (G.neighborFinset j).erase i
  have hji := (G.mem_neighborFinset j i).mpr had.symm
  have ht : t.card < G.degree j := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_lt_card (erase_ssubset hji)
  have hsize : (insert a (t.image x)).card < (L j).card := by
    have h₁ : (t.image x).card ≤ t.card := card_image_le
    have h₂ := card_insert_le a (t.image x)
    have := hL j
    omega
  obtain ⟨b, hb, he⟩ := exists_mem_notMem_of_card_lt_card hsize
  rw [mem_insert, not_or] at he
  exact ⟨b, hb, he.1, fun k hk hki e =>
    he.2 (mem_image.mpr ⟨k, mem_erase.mpr ⟨hki, (G.mem_neighborFinset j k).mpr hk⟩, e⟩)⟩

def blockers (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (a : ℕ) (x : V → ℕ) :=
  (G.neighborFinset i).filter (fun j => x j = a)

lemma repair (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hi : i ∈ s)
    (hy : y ∈ pinned G L s σ) (ha : a ∈ avail G L y i)
    (x : V → ℕ) (hx : x ∈ pinned G L s σ) :
    ∃ z ∈ pinned G L s σ, z i = a ∧ ∀ j, j ≠ i → j ∉ blockers G i a x → z j = x j := by
  let A := blockers G i a x
  have hA (j : V) : j ∈ A ↔ G.Adj i j ∧ x j = a := by simp [A, blockers]
  obtain ⟨al, av⟩ := mem_filter.mp ha
  have sub : A ⊆ s := by
    intro j hj
    obtain ⟨had, hxj⟩ := (hA j).mp hj
    by_contra h
    exact av j had (((mem_filter.mp hy).2 j h).trans
      (((mem_filter.mp hx).2 j h).symm.trans hxj))
  obtain ⟨xl, xp⟩ := (mem_Ω_iff ..).mp (mem_filter.mp hx).1
  choose! b hb hba hbc using fun j (hj : j ∈ A) =>
    replace_at_neighbor hL x a ((hA j).mp hj).1
  let z (j : V) := if j = i then a else if j ∈ A then b j else x j
  have zi : z i = a := by simp [z]
  have za {j} (hj : j ∈ A) : z j = b j := by simp [z, hj, ((hA j).mp hj).1.ne.symm]
  have zc {j} (hji : j ≠ i) (hj : j ∉ A) : z j = x j := by simp [z, hji, hj]
  have zn (j) (hj : G.Adj i j) : z j ≠ a := by
    by_cases h : j ∈ A
    · rw [za h]; exact hba j h
    · rw [zc hj.ne.symm h]
      exact fun e => h ((hA j).mpr ⟨hj,e⟩)
  refine ⟨z, mem_filter.mpr ⟨(mem_Ω_iff ..).mpr ⟨?_, ?_⟩, ?_⟩, zi, fun j => zc⟩
  · intro j
    by_cases h : j = i
    · subst j; rwa [zi]
    by_cases hj : j ∈ A
    · rw [za hj]; exact hb j hj
    · rw [zc h hj]; exact xl _
  · intro j k hjk
    by_cases hj : j = i
    · subst j; rw [zi]; exact (zn k hjk).symm
    by_cases hk : k = i
    · subst k; rw [zi]; exact zn j hjk.symm
    by_cases ha' : j ∈ A
    · have hk' : k ∉ A := fun h => xp j k hjk
        (((hA j).mp ha').2.trans ((hA k).mp h).2.symm)
      rw [za ha', zc hk hk']
      exact (hbc j ha' k hjk hk).symm
    rw [zc hj ha']
    by_cases hk' : k ∈ A
    · rw [za hk']; exact hbc k hk' j hjk.symm hj
    · rw [zc hk hk']; exact xp _ _ hjk
  · intro j hj
    rw [zc (j := j) (fun e => hj (e.symm ▸ hi)) (fun h => hj (sub h))]
    exact (mem_filter.mp hx).2 j hj

theorem repair_count (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hi : i ∈ s)
    (hy : y ∈ pinned G L s σ) (ha : a ∈ avail G L y i) :
    let T := pinned G L s σ
    T.card ≤ (T.filter fun x => x i = a).card * ((L i).card * 2 ^ G.degree i) := by
  intro T
  choose! z hz ha' hc using repair hL hi hy ha
  let f := fun x => (z x, x i, blockers G i a x)
  let U := T.filter fun x => x i = a
  have h : T.card ≤ (U ×ˢ (L i ×ˢ (G.neighborFinset i).powerset)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hz x hx, ha' x hx⟩, mem_product.mpr
        ⟨((mem_Ω_iff ..).mp (mem_filter.mp hx).1).1 i, mem_powerset.mpr (filter_subset _ _)⟩⟩
    · intro x hx w hw e
      simp only [f, Prod.mk.injEq] at e
      funext j
      by_cases hj : j = i
      · subst j; exact e.2.1
      by_cases hb : j ∈ blockers G i a x
      · have hw' : j ∈ blockers G i a w := e.2.2 ▸ hb
        exact (mem_filter.mp hb).2.trans (mem_filter.mp hw').2.symm
      have hb' : j ∉ blockers G i a w := e.2.2 ▸ hb
      exact (hc x hx j hj hb).symm.trans ((congrFun e.1 j).trans (hc w hw j hj hb'))
  simpa only [U, card_product, card_powerset, G.card_neighborFinset_eq_degree] using h

end Rising.Projection
end


/-! ## DomOne -/
section
/-! # Domination with one spare -/
open Finset ColoringFiveQuarters Endpoint.Pinning Optimal

namespace Rising.Projection
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V}
  {σ x : V → ℕ} {i : V}

private lemma exp_two (d : ℕ) : (2 : ℝ)^d ≤ Real.exp d := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) he d

lemma repair_ratio (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hi : i ∈ s)
    (hx : x ∈ pinned G L s σ) {a : ℕ} (ha : a ∈ avail G L x i) :
    let T := pinned G L s σ
    (T.card:ℝ) ≤ ((T.filter fun y => y i = a).card:ℝ) *
      ((availCard G L x i : ℝ) * Real.exp (3 * G.maxDegree)) := by
  intro T
  have ha1 : 1 ≤ (availCard G L x i : ℝ) := by
    exact_mod_cast (show 1 ≤ availCard G L x i from availCard_pos (mem_filter.mp hx).1 i)
  have hd := availCard_ge_sub_degree G L x i
  have hc : ((L i).card:ℝ) ≤ (availCard G L x i:ℝ) + G.degree i := by
    exact_mod_cast (show (L i).card ≤ availCard G L x i + G.degree i by omega)
  have h₁ : ((L i).card:ℝ) ≤ (availCard G L x i:ℝ) * Real.exp (G.degree i) := by
    refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp _) (zero_le_one.trans ha1)))
    nlinarith [show (0:ℝ) ≤ G.degree i by positivity]
  have cnt := repair_count hL hi hx ha
  dsimp only at cnt
  have hcnt : (T.card:ℝ) ≤ ((T.filter fun y => y i = a).card:ℝ) *
      (((L i).card:ℝ) * 2^G.degree i) := by exact_mod_cast cnt
  refine hcnt.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    _ ≤ ((availCard G L x i:ℝ) * Real.exp (G.degree i)) * Real.exp (G.degree i) :=
      mul_le_mul h₁ (exp_two _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      linarith [Nat.cast_le (α := ℝ) |>.mpr (G.degree_le_maxDegree i),
        Nat.cast_nonneg (α := ℝ) G.maxDegree]

lemma point_dom (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hi : i ∈ s)
    (hx : x ∈ pinned G L s σ) {g : ℕ → ℝ} (hg : ∀ y ∈ pinned G L s σ, 0 ≤ g (y i)) :
    Pv G L i (fun z => g (z i)) x ≤ Real.exp (3 * G.maxDegree) *
      finE (pinned G L s σ) (fun z => g (z i)) := by
  let T := pinned G L s σ
  let A := avail G L x i
  let b := (availCard G L x i:ℝ)
  let D := Real.exp (3 * G.maxDegree)
  have hb : 0 < b := Nat.cast_pos.mpr (availCard_pos (mem_filter.mp hx).1 i)
  have hT : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  have hD : 0 < D := Real.exp_pos _
  rw [dom_Pv_eq, finE, ← mul_div_assoc, div_le_div_iff₀ hb hT]
  calc
    _ = ∑ a ∈ A, g a * (T.card:ℝ) := by rw [sum_mul]
    _ ≤ ∑ a ∈ A, (∑ y ∈ T with y i = a, g (y i)) * (b * D) := by
      apply sum_le_sum
      intro a ha
      have hg' : 0 ≤ g a := by simpa [recolor] using hg _ (dom_recolor hi hx ha)
      have eq : (∑ y ∈ T with y i = a, g (y i)) = ((T.filter fun y => y i = a).card:ℝ)*g a := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
      rw [eq, mul_comm _ (g a), mul_assoc]
      exact mul_le_mul_of_nonneg_left (repair_ratio hL hi hx ha) hg'
    _ ≤ (∑ y ∈ T, g (y i)) * (b * D) := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun y hy => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact hg y hy
    _ = _ := by change _ = D * (∑ y ∈ T, g (y i)) * b; ring

theorem dom_one (hL : ∀ i, G.degree i + 1 ≤ (L i).card) :
    Dom (pinned G L s σ) s (fun _ => Real.exp (3 * G.maxDegree)) := by
  intro i hi g hg h hh hconst
  rw [← mean_resample hi (fun x => g (x i) * h x), ← finE_smul]
  refine finE_mono _ fun x hx => ?_
  have hp : Pv G L i (fun y => g (y i) * h y) x =
      Pv G L i (fun y => g (y i)) x * h x := by
    unfold Pv
    rw [div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have he := hconst _ (dom_recolor hi hx ha) x hx
      (fun j hj => by simp [recolor, hj])
    exact congrArg (fun r => g (recolor x i a i) * r) he
  rw [hp]
  exact mul_le_mul_of_nonneg_right (point_dom hL hi hx hg) (hh x hx)

end Rising.Projection
end


/-! ## Projection -/
section
/-! # Projection estimates under all pinnings of list colorings -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising.Projection
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V} {q S : ℕ}
  {σ : V → ℕ} {κ : ℝ}

omit [DecidableEq V] in
lemma live_le (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (i : V) :
    liveDeg G s i ≤ G.maxDegree := by
  refine le_trans ?_ (G.degree_le_maxDegree i)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2

theorem rates (hq : ∀ i, L i ⊆ range q) (hs : 0 < S)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) (hσ : σ ∈ Ω G L)
    (hk : 0 < κ) (hk1 : κ < 1) {x z : V → ℝ}
    (hdom : Dom (pinned G L s σ) s (fun i => Real.exp (3*x i)))
    (hlo : ∀ i ∈ s, (liveDeg G s i : ℝ) / S ≤ x i)
    (hhi : ∀ i ∈ s, x i ≤ 1/κ-1)
    (hz : ∀ i ∈ s, 0 < z i) (hxz : ∀ i ∈ s, x i ≤ z i) :
    ∃ r : V → ℝ, EI (pinned G L s σ) s r ∧ (∀ i ∈ s, κ^2/32 ≤ r i) ∧
      ∀ i ∈ s, 1 - r i ≤ 8 * Real.sqrt (z i) := by
  have hx (i) (hi : i ∈ s) : 0 ≤ x i :=
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hlo i hi)
  choose! α ρ m M t hclip hρ hmin hmax using fun i (hi : i ∈ s) =>
    exists_params hk hk1 (hx i hi) (hhi i hi) (hz i hi) (hxz i hi)
  have ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1 := fun i hi =>
    ⟨(hclip i hi).ha, (hclip i hi).ha1⟩
  have hr : ∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1 := fun i hi =>
    ⟨(hclip i hi).hp, (hclip i hi).hp1⟩
  have hsi := tiltSI hq hs hL hσ ha (ρ := ρ) (fun i hi => by
    refine ⟨(hr i hi).1, (hρ i hi).trans (sub_le_sub_left
      (div_le_div_of_nonneg_right ?_ (ha i hi).1.le) _)⟩
    have hp := hx i hi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(div_le_iff₀ (by positivity : 0 < (S:ℝ))).mp (hlo i hi)])
  have hn := pinned_nonempty hσ s
  have hP := product_of_clip (m := m) (M := M) (t := t)
    hn hdom (restricted_of_si hn ha hr hsi) hclip
  exact ⟨_, ei_of_product hn (fun i hi => mul_pos (hr i hi).1 (hclip i hi).ht) hP, hmin, hmax⟩

/-- The rate does not depend on the number of sites or on the list sizes. -/
theorem uniform (hq : ∀ i, L i ⊆ range q) (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hσ : σ ∈ Ω G L) (hk : 0 < κ) (hk1 : κ < 1)
    (hD : (G.maxDegree:ℝ) ≤ 1 / κ - 1) (s : Finset V) :
    EI (pinned G L s σ) s (fun _ => κ^2/32) := by
  obtain ⟨r,hr,hmin,_⟩ := rates hq (by decide : 0 < 1) hL hσ hk hk1
    (x := fun _ => (G.maxDegree:ℝ)) (z := fun _ => (G.maxDegree:ℝ)+1) (dom_one hL)
    (fun i hi => by simpa using (Nat.cast_le (α := ℝ)).mpr (live_le G s i))
    (fun _ _ => hD) (fun _ _ => by positivity) (fun _ _ => by simp)
  intro f hf
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmin i hi) ?_) (hr f hf)
  apply ent_nonneg
  intro x hx
  exact finE_nonneg _ fun y hy => hf y (mem_filter.mp hy).1

/-- With at least two spare colors, the cost of pinning vanishes
with the live degree divided by the surplus. -/
theorem scaled (hq : ∀ i, L i ⊆ range q) (hs : 2 ≤ S)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) (hσ : σ ∈ Ω G L)
    (hk : 0 < κ) (hk1 : κ < 1) (hD : (G.maxDegree:ℝ) / S ≤ 1 / κ - 1)
    (hpos : ∀ i ∈ s, 0 < liveDeg G s i) :
    ∃ r : V → ℝ, EI (pinned G L s σ) s r ∧ (∀ i ∈ s, κ^2/32 ≤ r i) ∧
      ∀ i ∈ s, 1 - r i ≤ 8 * Real.sqrt ((liveDeg G s i:ℝ) / S) := by
  have hs' : 0 < S := by omega
  exact rates hq hs' hL hσ hk hk1
    (x := fun i => (liveDeg G s i:ℝ) / S) (z := fun i => (liveDeg G s i:ℝ) / S)
    (dom_large hs hL hσ) (fun _ _ => le_rfl)
    (fun i _ => (div_le_div_of_nonneg_right (Nat.cast_le.mpr (live_le G s i))
      (Nat.cast_nonneg _)).trans hD)
    (fun i hi => div_pos (Nat.cast_pos.mpr (hpos i hi)) (by positivity)) (fun _ _ => le_rfl)

end Rising.Projection
end


/-! ## Loss -/
section
/-! # Entropy loss as a sum of nonnegative local costs -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising

variable {X Y : Type*} [DecidableEq Y] {T : Finset X} {f : X → ℝ} {x y : X}

def loss (T : Finset X) (A : X → Y) (f : X → ℝ) (x : X) : ℝ :=
  smallDiff (f x) (given T A f x)

lemma same_given (T : Finset X) (A : X → Y) (f : X → ℝ) (h : A x = A y) :
    given T A f x = given T A f y := by simp only [given,h]

lemma loss_sqrt (A : X → Y) (hf : ∀ x ∈ T, 0 ≤ f x) (hx : x ∈ T) :
    (Real.sqrt (f x) - Real.sqrt (given T A f x))^2 ≤ loss T A f x := by
  let U := T.filter fun y => A y = A x
  have hx' : x ∈ U := mem_filter.mpr ⟨hx,rfl⟩
  have hu (y) (hy : y ∈ U) : 0 ≤ f y := hf y (mem_filter.mp hy).1
  have hn : 0 ≤ given T A f x := finE_nonneg U hu
  rcases hn.eq_or_lt with h | h
  · have he := Small.value_le hu hx'
    change f x ≤ (U.card : ℝ) * given T A f x at he
    rw [← h, mul_zero] at he
    have hz := le_antisymm he (hf _ hx)
    simp [loss, ← h, hz, smallDiff]
  · exact smallDiff_sqrt (hf _ hx) h

lemma loss_nn (A : X → Y) (hf : ∀ x ∈ T, 0 ≤ f x) (hx : x ∈ T) :
    0 ≤ loss T A f x := (sq_nonneg _).trans (loss_sqrt A hf hx)

lemma loss_diff (A : X → Y) (hf : ∀ x ∈ T, 0 ≤ f x) (hx : x ∈ T) (hy : y ∈ T)
    (he : A x = A y) :
    (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤ 2 * (loss T A f x + loss T A f y) := by
  have h₁ := loss_sqrt A hf hx
  have h₂ := loss_sqrt A hf hy
  rw [← same_given T A f he] at h₂
  linarith only [h₁, h₂, sq_nonneg (Real.sqrt (f x) + Real.sqrt (f y) -
      2 * Real.sqrt (given T A f x))]

lemma loss_mean (T : Finset X) (A : X → Y) (f : X → ℝ) :
    finE T (loss T A f) = ent T f - ent T (given T A f) := by
  let g := given T A f
  let h := fun x => (Real.log (g x) + 1) * (f x - g x)
  have hz : finE T h = 0 := by
    rw [← finE_given T A h]
    have hzero : ∀ x ∈ T, given T A h x = 0 := by
      intro x hx
      let U := T.filter fun y => A y = A x
      have hu : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      calc
        _ = finE U (fun y => (Real.log (g x) + 1) * (f y - g x)) := by
          refine finE_congr U ?_
          intro y hy
          have e : g y = g x := same_given T A f (mem_filter.mp hy).2
          simp only [h,e]
        _ = 0 := by
          rw [finE_smul, finE_sub, finE_const _ hu]
          change _ * (g x - g x) = 0
          ring
    rw [finE_congr T hzero]
    simp [finE]
  change finE T (fun x => phi (f x) - phi (g x) - h x) = _
  rw [finE_sub, finE_sub, hz, sub_zero, ent, ent, finE_given]
  unfold g
  ring

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The exterior together with the two colors in sorted order. -/
def pairView (i j : V) (x : V → ℕ) :=
  (recolor (recolor x i 0) j 0, min (x i) (x j), max (x i) (x j))

def siteView (i : V) (x : V → ℕ) := recolor x i 0

omit [Fintype V] in
lemma single_view {i : V} {x y : V → ℕ} (he : ∀ j, j ≠ i → x j = y j) :
    siteView i x = siteView i y := by
  funext j
  by_cases e : j = i
  · simp [e,siteView,recolor]
  · simp [siteView,recolor,e,he j e]

lemma swap_view {i j : V} {G : SimpleGraph V} {x y : V → ℕ}
    (he : Root.Exchange G univ x y i j) : pairView i j x = pairView i j y := by
  unfold pairView
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext k
    by_cases h : k = j
    · simp [h,recolor]
    by_cases h' : k = i
    · simp [recolor, h', he.2.2.1.ne]
    simp [recolor,h,h',he.2.2.2.2.2 k (mem_univ _) h' h]
  · simp [he.2.2.2.1,he.2.2.2.2.1,min_comm]
  · simp [he.2.2.2.1,he.2.2.2.2.1,max_comm]

end Rising
end
end


/-! ## Delete -/
section
/-! # Entropy induction for a fixed collection of nonnegative costs

The costs may include exchanges. Only their values on the original fiber
are used. After pinning, an exchange touching a pin can simply be dropped. -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s a b : Finset V}
  {σ : V → ℕ} {f : (V → ℕ) → ℝ} {J : V → (V → ℕ) → ℝ}
  {D r : V → ℝ} {C : Finset V → V → ℝ}

def Pays (T : Finset (V → ℕ)) (s : Finset V) (f : (V → ℕ) → ℝ)
    (J : V → (V → ℕ) → ℝ) (D : V → ℝ) : Prop :=
  ent T f ≤ ∑ i ∈ s, D i * finE T (J i)

omit [DecidableEq V] [Fintype V] in
lemma pays_mono {T : Finset (V → ℕ)} {D' : V → ℝ}
    (h : Pays T s f J D) (hj : ∀ i ∈ s, ∀ x ∈ T, 0 ≤ J i x)
    (hm : ∀ i ∈ s, D i ≤ D' i) : Pays T s f J D' :=
  le_trans h (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hm i hi) (finE_nonneg T (hj i hi)))

omit [Fintype V] [DecidableEq V] in
lemma pays_average {T : Finset (V → ℕ)} {Y : Type} [DecidableEq Y] (X : (V → ℕ) → Y)
    (h : ∀ x ∈ T, Pays (T.filter fun y => X y = X x) a f J D) :
    ent T f - ent T (given T X f) ≤ ∑ j ∈ a, D j * finE T (J j) := by
  rw [total_entropy]
  calc
    _ ≤ finE T (fun x => ∑ j ∈ a, D j * given T X (J j) x) :=
      finE_mono T (fun x hx => h x hx)
    _ = ∑ j ∈ a, D j * finE T (given T X (J j)) :=
      (Dual.weighted_mean T a D (fun j => given T X (J j))).symm
    _ = _ := by simp only [finE_given]

lemma pays_split (hs : s = a ∪ b) (hd : Disjoint a b)
    (hn : ∀ i ∈ a, ∀ j ∈ b, ¬ G.Adj i j)
    (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x)
    (ha : ∀ x ∈ pinned G L s σ, Pays (pinned G L a x) a f J D)
    (hb : ∀ x ∈ pinned G L s σ, Pays (pinned G L b x) b f J D) :
    Pays (pinned G L s σ) s f J D := by
  subst s
  unfold Pays
  rw [sum_union hd]
  have part (t : Finset V) (ht : t ⊆ a ∪ b)
      (h : ∀ x ∈ pinned G L (a ∪ b) σ, Pays (pinned G L t x) t f J D) :=
    pays_average (T := pinned G L (a ∪ b) σ) (a := t) (f := f) (J := J) (D := D)
      (Split.outside t) (fun x hx => by rw [Split.fiber ht hx]; exact h x hx)
  have h₃ := Split.ent_pair hf (Split.mean_pair (L := L) (σ := σ) hn f)
  refine le_trans ?_ (add_le_add (part _ subset_union_left ha) (part _ subset_union_right hb))
  linarith only [h₃]

lemma pays_step (hEI : EI (pinned G L s σ) s r)
    (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x)
    (hj : ∀ i ∈ s, ∀ x ∈ pinned G L s σ, 0 ≤ J i x)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hR : 1 < ∑ i ∈ s, r i)
    (hdrop : ∀ j ∈ s, ∑ i ∈ s.erase j, r i * C (s.erase i) j ≤
      ((∑ i ∈ s, r i) - 1) * C s j)
    (ih : ∀ i ∈ s, ∀ τ ∈ pinned G L s σ,
      Pays (pinned G L (s.erase i) τ) (s.erase i) f J (C (s.erase i))) :
    Pays (pinned G L s σ) s f J (C s) := by
  let T := pinned G L s σ
  let e := fun j => finE T (J j)
  let p := fun i : V => ent T (given T (fun x => x i) f)
  unfold Pays
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hR)
  calc
    _ ≤ ∑ i ∈ s, r i * (ent T f - p i) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
      exact sub_le_sub_left (hEI f hf) _
    _ ≤ ∑ i ∈ s, r i * ∑ j ∈ s.erase i, C (s.erase i) j * e j := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hr i hi)
      exact pays_average (fun τ => τ i) fun x hx => by
        rw [← pinned_erase hx i]
        exact ih i hi x hx
    _ = ∑ j ∈ s, (∑ i ∈ s.erase j, r i * C (s.erase i) j) * e j := by
      simp_rw [mul_sum, ← mul_assoc, sum_mul]
      refine sum_comm' fun i j => ?_
      simp only [mem_erase]
      tauto
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj' => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdrop j hj') (finE_nonneg T (hj j hj'))

theorem delete {m : ℕ}
    (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x)
    (hj : ∀ i ∈ s, ∀ x ∈ pinned G L s σ, 0 ≤ J i x)
    (hmono : ∀ {u t : Finset V}, u ⊆ t → ∀ j, C u j ≤ C t j)
    (hbase : ∀ a ⊆ s, ∀ τ ∈ pinned G L s σ, a.card ≤ m →
      Pays (pinned G L a τ) a f J (C a))
    (hstep : ∀ a ⊆ s, ∀ τ ∈ pinned G L s σ, NoCut G a → m < a.card →
      ∃ r : V → ℝ, EI (pinned G L a τ) a r ∧ (∀ i ∈ a, 0 ≤ r i) ∧
        1 < ∑ i ∈ a, r i ∧ ∀ j ∈ a, ∑ i ∈ a.erase j, r i * C (a.erase i) j ≤
          ((∑ i ∈ a, r i) - 1) * C a j)
    (hσ : σ ∈ Ω G L) : Pays (pinned G L s σ) s f J (C s) := by
  suffices H : ∀ t ⊆ s, ∀ τ ∈ pinned G L s σ, Pays (pinned G L t τ) t f J (C t) from
    H s Subset.rfl σ (mem_filter.mpr ⟨hσ,fun _ _ => rfl⟩)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht τ hτ
    have sub := fun {x} (hx : x ∈ pinned G L t τ) => Root.subpin hτ ht hx
    have hf' := fun x hx => hf x (sub hx)
    have hj' := fun i hi x hx => hj i (ht hi) x (sub hx)
    rcases le_or_gt t.card m with hs | hs
    · exact hbase _ ht _ hτ hs
    by_cases hn : NoCut G t
    · obtain ⟨r, ei, hr, hR, hd⟩ := hstep _ ht _ hτ hn hs
      exact pays_step (C := C) ei hf' hj' hr hR hd fun i hi x hx =>
        ih _ (erase_ssubset hi) (Subset.trans (erase_subset _ _) ht) _ (sub hx)
    · unfold NoCut at hn
      push Not at hn
      obtain ⟨a, ha, ⟨i, hi⟩, ⟨j, h'⟩, hsep⟩ := hn
      have hleft : a ⊂ t := ⟨ha, fun h => (mem_sdiff.mp h').2 (h (mem_sdiff.mp h').1)⟩
      have hright : t \ a ⊂ t := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (ha hi))).2 hi⟩
      have part (b) (hb : b ⊂ t) (x) (hx : x ∈ pinned G L t τ) :
          Pays (pinned G L b x) b f J (C t) :=
        pays_mono (ih b hb (Subset.trans hb.1 ht) x (sub hx))
          (fun i hi y hy => hj' i (hb.1 hi) y (Root.subpin hx hb.1 hy)) (fun i _ => hmono hb.1 i)
      exact pays_split (union_sdiff_of_subset ha).symm disjoint_sdiff hsep hf'
        (part _ hleft) (part _ hright)

end Rising
end


/-! ## Small -/
section
/-! # Entropy on short pinned sets from a bound on single moves -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s a : Finset V}
  {σ τ : V → ℕ} {f : (V → ℕ) → ℝ} {J : V → (V → ℕ) → ℝ}
  {R : V → V → Prop} {q m : ℕ}

lemma pin_size (hq : ∀ i ∈ s, (L i).card ≤ q) (hq' : 0 < q) (hs : s.card ≤ m) :
    ((pinned G L s σ).card : ℝ) ≤ (q : ℝ)^m := by
  have hc : (pinned G L s σ).card ≤
      (Fintype.piFinset (fun i : ↥s => L i.val)).card := by
    refine card_le_card_of_injOn (fun x i => x i.val) ?_ ?_
    · intro x hx
      exact Fintype.mem_piFinset.mpr fun i => ((mem_Ω_iff ..).mp (mem_filter.mp hx).1).1 _
    · intro x hx y hy he
      funext i
      by_cases hi : i ∈ s
      · exact congrFun he ⟨i, hi⟩
      · exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm
  have hcs : (pinned G L s σ).card ≤ q^s.card := by
    rw [Fintype.card_piFinset] at hc
    have hh : (∏ i : ↥s, (L i.val).card) ≤ ∏ _ : ↥s, q :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hq _ i.property)
    exact hc.trans (by simpa using hh)
  exact_mod_cast hcs.trans (Nat.pow_le_pow_right hq' hs)

lemma sqrt_delta {u v M N : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : 0 ≤ M)
    (huM : u ≤ M) (hvM : v ≤ M)
    (hd : (Real.sqrt u - Real.sqrt v)^2 ≤ N) :
    (u - v)^2 ≤ 4 * M * N := by
  have he : u - v = (Real.sqrt u + Real.sqrt v) * (Real.sqrt u - Real.sqrt v) := by
    rw [← sq_sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have h : (Real.sqrt u + Real.sqrt v)^2 ≤ 4 * M := by
    nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv, huM, hvM,
      sq_nonneg (Real.sqrt u - Real.sqrt v)]
  rw [he, mul_pow]
  exact mul_le_mul h hd (sq_nonneg _) (by positivity)

noncomputable def baseCost (q m : ℕ) : ℝ := (5^m : ℝ)^2 * 16 * ((q : ℝ)^m)^2

lemma baseCost_nn (q m : ℕ) : 0 ≤ baseCost q m := by unfold baseCost; positivity

theorem small_by_paths (hq : ∀ i ∈ s, (L i).card ≤ q) (hq' : 0 < q)
    (hs : s.card ≤ m)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x)
    (hj : ∀ i ∈ s, ∀ x ∈ pinned G L s σ, 0 ≤ J i x)
    (hpath : ∀ K : ℝ, 0 ≤ K →
      (∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ, Root.Move G s R x y → |f x - f y| ≤ K) →
      ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ, |f x - f y| ≤ 5^s.card * K)
    (hstep : ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ, Root.Move G s R x y →
      (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤ 2 * ((∑ i ∈ s, J i x) + ∑ i ∈ s, J i y)) :
    Pays (pinned G L s σ) s f J (fun _ => baseCost q m) := by
  let T := pinned G L s σ
  let E := fun x => ∑ i ∈ s, J i x
  let M := finE T f
  let D := finE T E
  have he : ∀ x ∈ T, 0 ≤ E x := fun x hx => sum_nonneg fun i hi => hj i hi x hx
  have hd : 0 ≤ D := finE_nonneg T he
  unfold Pays
  rw [← mul_sum, ← finE_sum]
  change ent T f ≤ baseCost q m * D
  rcases (finE_nonneg T hf).eq_or_lt with hz | hp
  · rw [Small.ent_zero hf hz.symm]
    exact mul_nonneg (baseCost_nn q m) hd
  have hm : 0 < M := hp
  let N := (T.card:ℝ)
  let W := 16 * N^2 * M * D
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hw : 0 ≤ W := by unfold W; positivity
  have step (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hxy : Root.Move G s R x y) :
      |f x - f y| ≤ Real.sqrt W := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have ex : E x ≤ N * D := Small.value_le he hx
    have ey : E y ≤ N * D := Small.value_le he hy
    have hdiff : (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤ 4 * N * D := by
      have h : (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤ 2 * (E x + E y) := hstep x hx y hy hxy
      linarith only [ex,ey,h]
    refine (sqrt_delta (M := N*M) (hf x hx) (hf y hy) (by positivity)
      (Small.value_le hf hx) (Small.value_le hf hy) hdiff).trans_eq ?_
    unfold W
    ring
  have hn : N ≤ (q:ℝ)^m := pin_size hq hq' hs
  apply le_of_mul_le_mul_left _ hm
  calc
    _ ≤ (5^s.card * Real.sqrt W)^2 := by
      apply Small.ent_bound (pinned_nonempty hσ s) hf hp
      intro x hx y hy
      have H := hpath _ (Real.sqrt_nonneg W) step x hx y hy
      exact sq_le_sq.mpr (H.trans (le_abs_self _))
    _ = (5^s.card : ℝ)^2 * (16 * N^2 * M * D) := by rw [mul_pow,Real.sq_sqrt hw]
    _ ≤ (5^m : ℝ)^2 * (16 * ((q:ℝ)^m)^2 * M * D) := by gcongr; norm_num
    _ = _ := by unfold baseCost; ring

/-- It is enough to charge a squared difference of square roots to the
two endpoints of each update. The charge may include moves outside s. -/
theorem small_pays (hq : ∀ i ∈ s, (L i).card ≤ q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hs : s.card ≤ m)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x)
    (hj : ∀ i ∈ s, ∀ x ∈ pinned G L s σ, 0 ≤ J i x)
    (hr : ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → Root.Tight G L i → Root.Tight G L j → R i j)
    (hstep : ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ, Root.Move G s R x y →
      (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤ 2 * ((∑ i ∈ s, J i x) + ∑ i ∈ s, J i y)) :
    Pays (pinned G L s σ) s f J (fun _ => baseCost q m) :=
  small_by_paths hq hq' hs hσ hf hj
    (fun _ hK h _ hx _ hy => Root.paths hL hr hK h hx hy) hstep

end Rising
end


/-! ## Budget -/
section
/-! # A uniform entropy bound for a fixed palette -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s a : Finset V}
  {σ : V → ℕ} {f : (V → ℕ) → ℝ} {J : V → (V → ℕ) → ℝ}
  {R : V → V → Prop} {q m : ℕ}

def radius (q : ℕ) := 64*(q+1)^2 + 1

noncomputable def budget (q : ℕ) : ℝ :=
  baseCost q (radius q) * 2 ^ ((q+1)^radius q)

lemma budget_nn (q : ℕ) : 0 ≤ budget q :=
  mul_nonneg (baseCost_nn _ _) (by positivity)

omit [DecidableEq V] in
lemma degree_palette (hq : ∀ i, L i ⊆ range q) (hL : ∀ i, G.degree i + 1 ≤ (L i).card) :
    G.maxDegree ≤ q := by
  apply G.maxDegree_le_of_forall_degree_le
  intro i
  have := card_le_card (hq i)
  rw [card_range] at this
  exact Nat.le_trans (Nat.le_add_right _ _) ((hL i).trans this)

theorem projection_all (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hσ : σ ∈ Ω G L) (s : Finset V) :
    EI (pinned G L s σ) s (fun _ => (1/((q:ℝ)+1))^2/32) := by
  have hpos : (0:ℝ) < q := Nat.cast_pos.mpr hq'
  apply Projection.uniform hq hL hσ (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  rw [one_div, one_div, inv_inv, add_sub_cancel_right]
  exact Nat.cast_le.mpr (degree_palette hq hL)

theorem bounded_pays (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x)
    (hj : ∀ i ∈ s, ∀ x ∈ pinned G L s σ, 0 ≤ J i x)
    (hr : ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → Root.Tight G L i → Root.Tight G L j → R i j)
    (hstep : ∀ a ⊆ s, ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ, Root.Move G a R x y →
      (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤ 2 * ((∑ i ∈ a, J i x) + ∑ i ∈ a, J i y)) :
    ent (pinned G L s σ) f ≤ budget q * ∑ i ∈ s, finE (pinned G L s σ) (J i) := by
  let m := radius q
  let A := baseCost q m
  let c := (1 / ((q:ℝ)+1))^2/32
  have hc : 0 < c := by unfold c; positivity
  have hm : 2 ≤ c * ((m:ℝ)-1) := by
    unfold c m radius
    push_cast
    field_simp
    linarith
  have hA : 0 ≤ A := baseCost_nn _ _
  have hC : ∀ i ∈ s, ballCost G m A s i ≤ budget q := by
    intro i hi
    refine (ballCost_le G m hA s i).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (degree_palette hq hL) 1) _)) hA
  rw [mul_sum]
  refine pays_mono (D := ballCost G m A s) ?_ hj hC
  refine delete (C := ballCost G m A) (m := m) hf hj (fun h => ballCost_mono G m hA h) ?_ ?_ hσ
  · intro a ha τ hτ hn
    have sub := fun {x} (hx : x ∈ pinned G L a τ) => Root.subpin hτ ha hx
    have hj' := fun i hi x hx => hj i (ha hi) x (sub hx)
    refine pays_mono ?_ hj' (fun i _ => le_ballCost G m hA a i)
    exact small_pays (fun i _ => (card_le_card (hq i)).trans_eq (card_range q)) hq' hL hn (mem_filter.mp hτ).1 (fun x hx => hf x (sub hx)) hj'
      (fun i hi j h => hr i (ha hi) j (ha h))
      (fun x hx y hy => hstep a ha x (sub hx) y (sub hy))
  · intro a ha τ hτ hn hs
    have ei := projection_all hq hq' hL (mem_filter.mp hτ).1 a
    exact ⟨fun _ => c, ei, fun _ _ => hc.le,
      ballCost_drop G hc hm hA hn hs (r := fun _ => c) (fun _ _ => le_rfl)⟩

end Rising
end


/-! ## Exchange -/
section
/-! # Entropy tensorization using only tight edges

An ordered pair is used for each orientation of a tight edge. Thus an
undirected edge is counted twice. No degree bound occurs in the sum. -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s a : Finset V}
  {σ : V → ℕ} {f : (V → ℕ) → ℝ} {T : Finset (V → ℕ)} {q : ℕ}

def tightEdges (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (i : V) : Finset V :=
  s.filter fun j => G.Adj i j ∧ (L i).card = G.degree i + 1 ∧ (L j).card = G.degree j + 1

def bill (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) (E : V → Finset V) (i : V) (x : V → ℕ) :=
  loss T (siteView i) f x + ∑ j ∈ E i, loss T (pairView i j) f x

def lossAt {Y : Type} [DecidableEq Y] (T : Finset (V → ℕ))
    (A : (V → ℕ) → Y) (f : (V → ℕ) → ℝ) :=
  ent T f - ent T (given T A f)

lemma bill_site (hf : ∀ x ∈ T, 0 ≤ f x) (E : V → Finset V) (i : V) (x) (hx : x ∈ T) :
    loss T (siteView i) f x ≤ bill T f E i x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => loss_nn _ hf hx)

lemma bill_nn (hf : ∀ x ∈ T, 0 ≤ f x) (E : V → Finset V) (i : V) (x) (hx : x ∈ T) :
    0 ≤ bill T f E i x := (loss_nn _ hf hx).trans (bill_site hf E i x hx)

lemma bill_pair (hf : ∀ x ∈ T, 0 ≤ f x) (E : V → Finset V) (i j : V) (h : j ∈ E i)
    (x) (hx : x ∈ T) : loss T (pairView i j) f x ≤ bill T f E i x :=
  (single_le_sum (f := fun j => loss T (pairView i j) f x)
    (fun _ _ => loss_nn _ hf hx) h).trans (le_add_of_nonneg_left (loss_nn _ hf hx))

lemma bill_mean (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) (E : V → Finset V) (i : V) :
    finE T (bill T f E i) = lossAt T (siteView i) f + ∑ j ∈ E i, lossAt T (pairView i j) f := by
  unfold bill lossAt
  rw [finE_add, finE_sum T (E i) (fun j => loss T (pairView i j) f)]
  simp_rw [loss_mean]

omit [DecidableRel G.Adj] in
lemma bill_step (hf : ∀ x ∈ T, 0 ≤ f x) (E : V → Finset V)
    {x y : V → ℕ} (hx : x ∈ T) (hy : y ∈ T)
    (hm : Root.Move G a (fun i j => j ∈ E i) x y) :
    (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤
      2 * ((∑ i ∈ a, bill T f E i x) + ∑ i ∈ a, bill T f E i y) := by
  have hsum (z) (hz : z ∈ T) (i) (hi : i ∈ a) :
      bill T f E i z ≤ ∑ i ∈ a, bill T f E i z :=
    single_le_sum (fun i _ => bill_nn hf E i z hz) hi
  rcases hm with ⟨i, hi, h⟩ | ⟨i, hi, j, _, hij, he⟩
  · refine (loss_diff (siteView i) hf hx hy (single_view h)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((bill_site hf E i x hx).trans (hsum x hx i hi))
      ((bill_site hf E i y hy).trans (hsum y hy i hi))) (by norm_num)
  · refine (loss_diff (pairView i j) hf hx hy (swap_view he)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((bill_pair hf E i j hij x hx).trans (hsum x hx i hi))
      ((bill_pair hf E i j hij y hy).trans (hsum y hy i hi))) (by norm_num)

/-- A fixed palette. Exchanges can be restricted to any specified set
of edges containing those between vertices with precisely one spare. -/
theorem exchange_of_cover (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x)
    (E : V → Finset V) (hE : ∀ i ∈ s, tightEdges G L s i ⊆ E i) :
    let T := pinned G L s σ
    ent T f ≤ budget q * ((∑ i ∈ s, lossAt T (siteView i) f) +
      ∑ i ∈ s, ∑ j ∈ E i, lossAt T (pairView i j) f) := by
  intro T
  have h := bounded_pays hq hq' hL hσ hf (J := bill T f E)
    (fun i _ => bill_nn hf E i) (R := fun i j => j ∈ E i)
    (fun i hi j hj had h₁ h₂ => hE i hi (mem_filter.mpr ⟨hj,had,h₁,h₂⟩))
    (fun _ _ _ hx _ hy => bill_step hf E hx hy)
  change ent T f ≤ budget q * ∑ i ∈ s, finE T (bill T f E i) at h
  simp_rw [bill_mean, sum_add_distrib] at h
  exact h

/-- The exchange entropy inequality for all feasible pinnings of
arbitrary finite list colorings with a common finite palette. -/
theorem exchange_entropy (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x) :
    let T := pinned G L s σ
    ent T f ≤ budget q * ((∑ i ∈ s, lossAt T (siteView i) f) +
      ∑ i ∈ s, ∑ j ∈ tightEdges G L s i, lossAt T (pairView i j) f) :=
  exchange_of_cover hq hq' hL hσ hf _ (fun _ _ => Subset.rfl)

theorem two_spares_entropy (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 2 ≤ (L i).card)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x) :
    let T := pinned G L s σ
    ent T f ≤ budget q * ∑ i ∈ s, lossAt T (siteView i) f := by
  have h₁ (i) : G.degree i + 1 ≤ (L i).card := (Nat.le_succ _).trans (hL i)
  have h₂ (i) (_ : i ∈ s) : tightEdges G L s i ⊆ ∅ := by
    intro j hj
    have := (mem_filter.mp hj).2.2.1
    have := hL i
    omega
  simpa only [sum_empty, sum_const_zero, add_zero] using
    exchange_of_cover hq hq' h₁ hσ hf (fun _ => ∅) h₂

end Rising
end
end


/-! ## Fibers -/
section
/-! # Deleting states and refining observations -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising
variable {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
  {T U : Finset X} {f : X → ℝ} {A : X → Y}

lemma conditional_le (hf : ∀ x ∈ T, 0 ≤ f x) (hu : U ⊆ T)
    (ha : ∀ x ∈ U, ∀ y ∈ U, A x = A y) :
    ent U f ≤ finE U (loss T A f) := by
  rcases U.eq_empty_or_nonempty with rfl | hn
  · simp [ent,finE,phi]
  obtain ⟨x,hx⟩ := hn
  have hn : U.Nonempty := ⟨x,hx⟩
  let b := given T A f x
  have he : finE U (loss T A f) = ent U f + smallDiff (finE U f) b := by
    calc
      _ = finE U (fun y => smallDiff (f y) b) :=
        finE_congr U fun y hy => congrArg (smallDiff (f y)) (same_given T A f (ha y hy x hx))
      _ = _ := by
        simp only [ent, smallDiff, finE_sub, finE_smul, finE_const U hn]
        ring
  have hf' : ∀ y ∈ U, 0 ≤ f y := fun y hy => hf y (hu hy)
  have hb : 0 ≤ b := finE_nonneg _ fun y hy => hf y (mem_filter.mp hy).1
  rcases hb.eq_or_lt with hb | hb
  · have hz (y) (hy : y ∈ U) : f y = 0 := by
      have hv := Small.value_le (T := T.filter fun z => A z = A x)
        (g := f) (fun z hz => hf z (mem_filter.mp hz).1)
        (show y ∈ T.filter fun z => A z = A x from mem_filter.mpr ⟨hu hy,ha y hy x hx⟩)
      change f y ≤ _ * b at hv
      rw [← hb,mul_zero] at hv
      exact le_antisymm hv (hf' y hy)
    have hz' : finE U f = 0 := by rw [finE_congr U hz]; simp [finE]
    simp [he,← hb,hz',smallDiff]
  · rw [he]
    exact le_add_of_nonneg_right ((sq_nonneg _).trans (smallDiff_sqrt (finE_nonneg _ hf') hb))

lemma refine_loss (hf : ∀ x ∈ T, 0 ≤ f x) (hu : U ⊆ T) (B : X → Z)
    (ha : ∀ x ∈ U, ∀ y ∈ U, B x = B y → A x = A y) :
    ent U f - ent U (given U B f) ≤ finE U (loss T A f) := by
  rw [total_entropy, ← finE_given U B (loss T A f)]
  refine finE_mono U fun x hx => conditional_le hf
    (Subset.trans (filter_subset _ _) hu) ?_
  intro y hy z hz
  exact ha y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
    ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)

lemma given_ent_le (hf : ∀ x ∈ T, 0 ≤ f x) (A : X → Y) :
    ent T (given T A f) ≤ ent T f := by
  rw [← sub_nonneg, ← loss_mean]
  exact finE_nonneg _ (fun _ hx => loss_nn _ hf hx)

lemma given_mul (T : Finset X) (A : X → Y) (u v : X → ℝ)
    (hv : ∀ x ∈ T, ∀ y ∈ T, A x = A y → v x = v y) :
    finE T (fun x => u x * v x) = finE T (fun x => given T A u x * v x) := by
  rw [← finE_given T A (fun x => u x * v x)]
  apply finE_congr
  intro x hx
  let U := T.filter fun y => A y = A x
  calc
    _ = finE U (fun y => v x * u y) := by
      refine finE_congr U fun y hy => ?_
      rw [hv y (mem_filter.mp hy).1 x hx (mem_filter.mp hy).2, mul_comm]
    _ = _ := by rw [finE_smul, mul_comm]; rfl

end Rising
end


/-! ## High -/
section
/-! # Large surplus, independently of the palette size -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s a : Finset V} {q S : ℕ}
  {σ : V → ℕ} {f : (V → ℕ) → ℝ} {κ : ℝ}

omit [Fintype V] in
private lemma live_pos {s : Finset V} (hn : NoCut G s) (hs : 1 < s.card)
    {i : V} (hi : i ∈ s) : 0 < liveDeg G s i := by
  have hsub : ({i} : Finset V) ⊆ s := singleton_subset_iff.mpr hi
  have hne : (s \ {i}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub, card_singleton]
    omega
  obtain ⟨a, ha, j, hj, hadj⟩ := hn _ hsub (singleton_nonempty i) hne
  obtain rfl := mem_singleton.mp ha
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨(mem_sdiff.mp hj).1, hadj⟩⟩


lemma on_one (_hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x)
    (ha : a ⊆ s) {τ : V → ℕ} (hτ : τ ∈ pinned G L s σ) (hn : a.card ≤ 1) :
    Pays (pinned G L a τ) a f (fun i => loss (pinned G L s σ) (siteView i) f)
      (fun _ => 1) := by
  unfold Pays
  rcases a.eq_empty_or_nonempty with rfl | h
  · have hp : pinned G L ∅ τ = {τ} := by
      ext x
      simp only [pinned,mem_filter,mem_singleton]
      constructor
      · exact fun he => funext fun i => he.2 i (notMem_empty i)
      · rintro rfl
        exact ⟨(mem_filter.mp hτ).1,fun _ _ => rfl⟩
    simp [hp,ent,finE]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hn (card_pos.mpr h))
  rw [sum_singleton,one_mul]
  refine conditional_le hf (fun _ hx => Root.subpin hτ ha hx) ?_
  intro x hx y hy
  exact single_view fun j hj =>
    ((mem_filter.mp hx).2 j (by simpa using hj)).trans
      ((mem_filter.mp hy).2 j (by simpa using hj)).symm

noncomputable def bigCost (κ : ℝ) := Real.exp (32 / (κ^2/32) * Real.sqrt (1/κ))

theorem large_surplus (hq : ∀ i, L i ⊆ range q) (hs : 2 ≤ S)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) (hσ : σ ∈ Ω G L)
    (hk : 0 < κ) (hk1 : κ < 1) (hD : (G.maxDegree:ℝ) / S ≤ 1 / κ - 1)
    (hlarge : (32 / (κ^2/32))^2 ≤ (S:ℝ)) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x) :
    let T := pinned G L s σ
    ent T f ≤ bigCost κ * ∑ i ∈ s, lossAt T (siteView i) f := by
  intro T
  let c := κ^2/32
  let C := sqrtCost G c (S:ℝ)
  let J := fun i => loss T (siteView i) f
  have hj (i) (_ : i ∈ s) (x) (hx : x ∈ T) : 0 ≤ J i x := loss_nn _ hf hx
  have hc : 0 < c := by unfold c; positivity
  have hS : 0 < (S:ℝ) := Nat.cast_pos.mpr (by omega)
  have hC (i) (_ : i ∈ s) : C s i ≤ bigCost κ := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Projection.live_le G s i))
      hS.le).trans (hD.trans (sub_le_self _ zero_le_one))
  simp_rw [lossAt, ← loss_mean, mul_sum]
  refine pays_mono (D := C s) (J := J) ?_ hj hC
  refine delete (C := C) (m := 1) hf hj (fun h => sqrtCost_mono G hc hS h) ?_ ?_ hσ
  · intro a ha τ hτ hn
    exact pays_mono (on_one hσ hf ha hτ hn)
      (fun i hi x hx => hj i (ha hi) x (Root.subpin hτ ha hx))
      (fun i _ => one_le_sqrtCost G hc a i)
  · intro a ha τ hτ hn hcard
    obtain ⟨r,ei,hr,hl⟩ := Projection.scaled hq hs hL (mem_filter.mp hτ).1 hk hk1 hD
      (fun _ hi => live_pos hn hcard hi)
    exact ⟨r,ei,fun i hi => hc.le.trans (hr i hi),
      sqrtCost_step hc hS hlarge hcard hr hl⟩

end Rising
end


/-! ## Pair -/
section
/-! # Entropy splitting under a small change of density -/
open Finset ColoringFiveQuarters Endpoint.Pinning Optimal.Dual

open Optimal
namespace Rising.Block

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {T : Finset α} {X : α → β} {Y : α → γ} {f : α → ℝ}

private lemma given_pos (X : α → β) (hf : ∀ x ∈ T, 0 ≤ f x)
    {x : α} (hx : x ∈ T) (hfx : 0 < f x) : 0 < given T X f x := by
  have hx' : x ∈ T.filter (fun y => X y = X x) := mem_filter.mpr ⟨hx, rfl⟩
  exact mean_pos ⟨x, hx'⟩ (fun y hy => hf y (mem_filter.mp hy).1) ⟨x, hx', hfx⟩

private lemma pair_bound {a b g h : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hpos : 0 < b → 0 < g ∧ 0 < h) :
    (Real.log g - Real.log a) * b + (Real.log h - Real.log a) * b ≤
      (Real.log b - Real.log a) * b + (a⁻¹ * (g * h) - b) := by
  rcases hb.eq_or_lt with rfl | hb
  · simp only [mul_zero, add_zero, zero_add, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ha.le) (mul_nonneg hg hh)
  obtain ⟨hg', hh'⟩ := hpos hb
  have hn : a * (g / a * (h / a)) = a⁻¹ * (g * h) := by
    field_simp
  have hl := log_bound ha hb (mul_pos (div_pos hg' ha) (div_pos hh' ha))
  rw [Real.log_mul (div_pos hg' ha).ne' (div_pos hh' ha).ne',
    Real.log_div hg'.ne' ha.ne', Real.log_div hh'.ne' ha.ne', add_mul, hn] at hl
  exact hl


/-- A slack version of the product comparison in Optimal.Split. -/
lemma marginal_sum (hf : ∀ x ∈ T, 0 ≤ f x) (ha : 0 < finE T f) :
    ent T (given T X f) + ent T (given T Y f) ≤
      ent T f + ((finE T f)⁻¹ * finE T (fun x => given T X f x * given T Y f x) - finE T f) := by
  rw [ent_given, ent_given, ent_log, ← finE_add, ← finE_smul, ← finE_sub, ← finE_add]
  refine finE_mono T fun x hx => pair_bound ha (hf x hx) ?_ ?_ ?_
  · exact finE_nonneg _ fun y hy => hf y (mem_filter.mp hy).1
  · exact finE_nonneg _ fun y hy => hf y (mem_filter.mp hy).1
  · exact fun hfx => ⟨given_pos X hf hx hfx, given_pos Y hf hx hfx⟩

lemma abs_mean (T : Finset α) (h : α → ℝ) :
    |finE T h| ≤ finE T (fun x => |h x|) := by
  rw [finE,abs_div,abs_of_nonneg (Nat.cast_nonneg T.card : (0:ℝ) ≤ T.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma l1 (hn : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) :
    (finE T (fun x => |f x - finE T f|))^2 ≤ 4 * finE T f * ent T f := by
  let m := finE T f
  have hm : 0 ≤ m := finE_nonneg T hf
  let u := fun x => |Real.sqrt (f x) - Real.sqrt m|
  let v := fun x => Real.sqrt (f x) + Real.sqrt m
  have huv : finE T (fun x => |f x - m|) = finInner T u v := by
    refine finE_congr T fun x hx => ?_
    dsimp only [u,v]
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (f x) + Real.sqrt m by positivity),
      ← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt (hf x hx), Real.sq_sqrt hm]
  let X := fun _ : α => ()
  have hg : given T X f = fun _ => m := by funext x; simp [given,X,m]
  have hu : finNormSq T u ≤ ent T f := by
    calc
      _ ≤ finE T (loss T X f) := by
        refine finE_mono T fun x hx => ?_
        dsimp only [u]
        rw [← sq, sq_abs]
        have h := loss_sqrt X hf hx
        rw [hg] at h
        exact h
      _ = ent T f := by
        simp only [loss_mean,hg,ent,finE_const T hn]
        ring
  have hv : finNormSq T v ≤ 4*m := by
    calc
      _ ≤ finE T (fun x => 2 * f x + 2*m) := by
        refine finE_mono T fun x hx => ?_
        dsimp only [v]
        linarith only [sq_nonneg (Real.sqrt (f x) - Real.sqrt m),
          Real.sq_sqrt (hf x hx),Real.sq_sqrt hm]
      _ = 4*m := by rw [finE_add, finE_smul, finE_const T hn]; unfold m; ring
  rw [huv]
  exact (finInner_sq_le T u v).trans
    ((mul_le_mul hu hv (finNormSq_nonneg T v) (ent_nonneg hf)).trans_eq (mul_comm _ _))

/-- The distribution of X is nearly constant upon revealing Y. -/
def Stable (T : Finset α) (X : α → β) (Y : α → γ) : Prop :=
  ∀ h : α → ℝ, (∀ x ∈ T, 0 ≤ h x) →
    (∀ x ∈ T, ∀ y ∈ T, X x = X y → h x = h y) →
    ∀ x ∈ T, (7/8) * finE T h ≤ given T Y h x ∧ given T Y h x ≤ (9/8) * finE T h

omit [DecidableEq β] in
lemma mean_center (hst : Stable T X Y) (hn : T.Nonempty) {u : α → ℝ}
    (hu : ∀ x ∈ T, ∀ y ∈ T, X x = X y → u x = u y) (x) (hx : x ∈ T) :
    |given T Y u x - finE T u| ≤ (1/8) * finE T (fun y => |u y - finE T u|) := by
  let g := fun y => u y - finE T u
  let w := fun y => |g y|
  have h₁ := hst (fun y => w y + g y) (fun y _ => by
    unfold w; linarith only [neg_le_abs (g y)])
    (fun y hy z hz e => by simp only [w,g,hu y hy z hz e]) x hx
  have h₂ := hst (fun y => w y - g y) (fun y _ => sub_nonneg.mpr (le_abs_self _))
    (fun y hy z hz e => by simp only [w,g,hu y hy z hz e]) x hx
  let U := T.filter fun y => Y y = Y x
  have hn' : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  simp only [given,finE_add,finE_sub] at h₁ h₂
  have h₃ : finE T g = 0 := by unfold g; rw [finE_sub,finE_const _ hn,sub_self]
  have h₄ : finE U g = given T Y u x - finE T u := by
    unfold g; rw [finE_sub,finE_const _ hn']; rfl
  change |given T Y u x - finE T u| ≤ 1/8 * finE T w
  rw [← h₄, abs_le]
  unfold U
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃]

end Rising.Block
end


/-! ## Stable -/
section
/-! # Tensorization for two observations close to independence -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising.Block
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {T : Finset α} {X : α → β} {Y : α → γ} {f : α → ℝ}

lemma l1_given (hn : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) (X : α → β) :
    (finE T (fun x => |given T X f x - finE T f|))^2 ≤ 4 * finE T f * ent T f := by
  have h := l1 hn (f := given T X f) (fun _ _ =>
    finE_nonneg _ fun y hy => hf y (mem_filter.mp hy).1)
  rw [finE_given] at h
  exact h.trans (mul_le_mul_of_nonneg_left (given_ent_le hf X)
    (mul_nonneg (by norm_num) (finE_nonneg T hf)))

lemma product_bound (hst : Stable T X Y) (hn : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) :
    finE T (fun x => given T X f x * given T Y f x) ≤
      finE T f * finE T f + (1/2) * finE T f * ent T f := by
  let u := given T X f
  let v := given T Y f
  let m := finE T f
  let a := finE T (fun x => |u x - m|)
  let b := finE T (fun x => |v x - m|)
  let g := given T Y u
  have h1 : a^2 ≤ 4 * m * ent T f := l1_given hn hf X
  have h2 : b^2 ≤ 4 * m * ent T f := l1_given hn hf Y
  have hc (x) (hx : x ∈ T) : |g x - m| ≤ 1/8 * a := by
    have h := mean_center hst hn (u := u) (fun _ _ _ _ e => same_given T X f e) x hx
    unfold u at h
    rw [finE_given] at h
    exact h
  have eu : finE T g = m := (finE_given T Y u).trans (finE_given T X f)
  have ev : finE T v = m := finE_given T Y f
  have hcov : finE T (fun x => g x * v x - m * v x - m * g x + m*m) ≤
      finE T (fun x => (1/8*a)*|v x - m|) := by
    apply finE_mono
    intro x hx
    rw [show g x*v x - m*v x - m*g x + m*m = (g x-m)*(v x-m) by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc x hx) (abs_nonneg _)
  rw [finE_add, finE_sub, finE_sub, finE_smul, finE_smul, finE_smul,
    finE_const T hn, eu, ev] at hcov
  rw [finE_smul T (1/8*a)] at hcov
  change finE T (fun x => g x*v x) - m*m - m*m + m*m ≤ 1/8*a*b at hcov
  rw [given_mul T Y u v (fun _ _ _ _ e => same_given T Y f e)]
  change finE T (fun x => g x * v x) ≤ m*m + 1/2*m*ent T f
  linarith only [hcov,h1,h2,sq_nonneg (a-b)]

theorem stable_split (hst : Stable T X Y) (hn : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) :
    ent T f ≤ 2 * ((ent T f - ent T (given T X f)) + (ent T f - ent T (given T Y f))) := by
  rcases (finE_nonneg T hf).eq_or_lt with he|hp
  · have h := Small.ent_zero hf he.symm
    linarith only [h,given_ent_le hf X,given_ent_le hf Y]
  have h := marginal_sum (X := X) (Y := Y) hf hp
  have hp' := mul_le_mul_of_nonneg_left (product_bound hst hn hf) (inv_nonneg.mpr hp.le)
  rw [mul_add,inv_mul_cancel_left₀ hp.ne',
    show (1/2:ℝ) * finE T f * ent T f = finE T f * (1/2 * ent T f) by ring,
    inv_mul_cancel_left₀ hp.ne'] at hp'
  linarith only [h,hp']

end Rising.Block
end


/-! ## Groups -/
section
/-! # Partitioning a long list into groups of comparable size -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising.Block

def Groups (A : Finset ℕ) (k : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ x ∈ A, p x ∈ A) ∧
  ∀ a ∈ A, (A.filter fun x => p x = p a).card ∈ Icc k (2*k)

theorem form_groups {A : Finset ℕ} {k : ℕ} (hk : 0 < k) (ha : k ≤ A.card) :
    ∃ p, Groups A k p := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.card ≤ 2*k
    · obtain ⟨a,hm⟩ := card_pos.mp (hk.trans_le ha)
      exact ⟨fun _ => a,fun _ _ => hm,fun x _ => by simpa using And.intro ha h⟩
    obtain ⟨U, hu, hu'⟩ := exists_subset_card_eq ha
    obtain ⟨a, hm⟩ := card_pos.mp (show 0 < U.card by omega)
    have sub : A \ U ⊂ A :=
      ⟨sdiff_subset, fun bad => (mem_sdiff.mp (bad (hu hm))).2 hm⟩
    have hs : k ≤ (A \ U).card := by rw [card_sdiff_of_subset hu]; omega
    obtain ⟨p,hp,hg⟩ := ih _ sub hs
    let g (x : ℕ) := if x ∈ U then a else p x
    have hd (x) (hx : x ∈ A \ U) : p x ≠ a :=
      ne_of_mem_of_not_mem (hp x hx) (fun ha => (mem_sdiff.mp ha).2 hm)
    refine ⟨g,?_,?_⟩
    · intro x hx
      unfold g
      split
      · exact hu hm
      · rename_i h'
        exact sub.1 (hp x (mem_sdiff.mpr ⟨hx,h'⟩))
    intro x hx
    by_cases hx' : x ∈ U
    · have he : A.filter (fun y => g y = g x) = U := by
        ext y
        rw [mem_filter]
        by_cases hy : y ∈ U
        · simp [g,hy,hx',hu hy]
        · refine ⟨fun hh => ?_,fun h => (hy h).elim⟩
          exact (hd y (mem_sdiff.mpr ⟨hh.1,hy⟩) (by simpa [g,hy,hx'] using hh.2)).elim
      rw [he,hu',mem_Icc]
      omega
    · have hxm := mem_sdiff.mpr ⟨hx,hx'⟩
      have he : A.filter (fun y => g y = g x) = (A \ U).filter (fun y => p y = p x) := by
        ext y
        by_cases hy : y ∈ U
        · simp [g,hy,hx',(hd x hxm).symm]
        · simp [g,hy,hx']
      rw [he]
      exact hg x hxm

def groupSize (d : ℕ) := 64*(d+1)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V} {d : ℕ}
  {σ x y : V → ℕ} {i : V} {p : ℕ → ℕ}

omit [DecidableEq V] in
lemma count_group (x : V → ℕ) (A : Finset ℕ) (hA : A ⊆ L i) :
    A.card ≤ (A ∩ avail G L x i).card + G.degree i := by
  have sub : A ⊆ (A ∩ avail G L x i) ∪ (G.neighborFinset i).image x := by
    intro c hc
    by_cases h : c ∈ (G.neighborFinset i).image x
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_inter.mpr ⟨hc,mem_filter.mpr ⟨hA hc,fun j hj e =>
        h (mem_image.mpr ⟨j,(G.mem_neighborFinset i j).mpr hj,e⟩)⟩⟩)
  rw [← G.card_neighborFinset_eq_degree]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

omit [DecidableEq V] in
lemma group_ratio (hD : G.degree i ≤ d) (x y : V → ℕ)
    {A : Finset ℕ} (hA : A ⊆ L i) (hk : groupSize d ≤ A.card) :
    ((A ∩ avail G L x i).card:ℝ) ≤ (33/32) * ((A ∩ avail G L y i).card:ℝ) := by
  have h₁ : (A ∩ avail G L x i).card ≤ A.card := card_le_card inter_subset_left
  have h₂ := count_group (G := G) y A hA
  unfold groupSize at hk
  have h : 32*(A ∩ avail G L x i).card ≤ 33*(A ∩ avail G L y i).card := by omega
  have h' : (32:ℝ)*(A ∩ avail G L x i).card ≤ 33*(A ∩ avail G L y i).card := by
    exact_mod_cast h
  linarith only [h']

omit [DecidableEq V] in
lemma avail_ratio (hD : G.degree i ≤ d) (hk : groupSize d ≤ (L i).card)
    (x y : V → ℕ) : (availCard G L x i : ℝ) ≤ (33/32) * (availCard G L y i : ℝ) := by
  have h := group_ratio hD x y (A := L i) Subset.rfl hk
  have eq (z) : L i ∩ avail G L z i = avail G L z i :=
    inter_eq_right.mpr (filter_subset _ _)
  rw [eq,eq] at h
  exact h

omit [DecidableEq V] in
lemma fiber_ratio (hD : G.degree i ≤ d) (hp : Groups (L i) (groupSize d) p)
    (x y : V → ℕ) (a : ℕ) :
    let U := fun z => (avail G L z i).filter fun c => p c = a
    ((U x).card:ℝ) ≤ (33/32) * ((U y).card:ℝ) := by
  intro U
  by_cases h : (U x).Nonempty
  · obtain ⟨c,hc⟩ := h
    obtain ⟨hc,e⟩ := mem_filter.mp hc
    have hc' := (mem_filter.mp hc).1
    let A := (L i).filter fun b => p b = a
    have he (z : V → ℕ) : U z = A ∩ avail G L z i := by
      ext b
      simp only [U,A,avail,mem_filter,mem_inter]
      tauto
    rw [he,he]
    apply group_ratio hD x y (filter_subset _ _)
    rw [← e]
    exact (mem_Icc.mp (hp.2 _ hc')).1
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

end Rising.Block
end


/-! ## GroupLaw -/
section
/-! # Group labels given the exterior -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V} {d : ℕ}
  {σ x y : V → ℕ} {i : V} {p : ℕ → ℕ}

omit [Fintype V] in
lemma view_eq {x y : V → ℕ} {i : V} (h : siteView i x = siteView i y) (j : V) (hj : j ≠ i) :
    x j = y j := by simpa [siteView,recolor,hj] using congrFun h j

lemma site_given (hi : i ∈ s) (hx : x ∈ pinned G L s σ) (f : (V → ℕ) → ℝ) :
    given (pinned G L s σ) (siteView i) f x = Pv G L i f x := by
  have hx' : x ∈ pinned G L {i} x := mem_filter.mpr ⟨(mem_filter.mp hx).1,fun _ _ => rfl⟩
  rw [Pv_singleton hx' f,given]
  congr 1
  ext y
  rw [mem_filter]
  constructor
  · exact fun h => mem_filter.mpr ⟨(mem_filter.mp h.1).1,fun j hj =>
      view_eq h.2 j (by simpa using hj)⟩
  · intro hy
    exact ⟨Root.subpin hx (singleton_subset_iff.mpr hi) hy,
      single_view fun j hj => (mem_filter.mp hy).2 j (by simpa using hj)⟩

namespace Block

lemma group_sum (hD : G.degree i ≤ d) (hp : Groups (L i) (groupSize d) p)
    (hi : i ∈ s) (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ)
    {h : (V → ℕ) → ℝ} (hh : ∀ x ∈ pinned G L s σ, 0 ≤ h x)
    (hc : ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ, p (x i) = p (y i) → h x = h y) :
    (∑ a ∈ avail G L x i, h (recolor x i a)) ≤
      (33/32) * ∑ a ∈ avail G L y i, h (recolor y i a) := by
  have map (z) (c) (h : c ∈ avail G L z i) := hp.1 c (mem_filter.mp h).1
  rw [← sum_fiberwise_of_maps_to (map x), ← sum_fiberwise_of_maps_to (map y), mul_sum]
  refine sum_le_sum fun a ha => ?_
  let U := fun z => (avail G L z i).filter fun b => p b = a
  change (∑ b ∈ U x, h (recolor x i b)) ≤ 33/32 * ∑ b ∈ U y, h (recolor y i b)
  by_cases hU : (U x).Nonempty
  · obtain ⟨b,hb⟩ := hU
    have hbx := Projection.dom_recolor hi hx (mem_filter.mp hb).1
    have hn := hh _ hbx
    have eq (z) (hz : z ∈ pinned G L s σ) :
        (∑ c ∈ U z, h (recolor z i c)) = ((U z).card:ℝ)*h (recolor x i b) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun c he =>
        hc _ (Projection.dom_recolor hi hz (mem_filter.mp he).1) _ hbx ?_
      simp [recolor,(mem_filter.mp he).2,(mem_filter.mp hb).2]
    rw [eq x hx, eq y hy, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (fiber_ratio hD hp x y a) hn
  · rw [not_nonempty_iff_eq_empty.mp hU,sum_empty]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ h =>
      hh _ (Projection.dom_recolor hi hy (mem_filter.mp h).1))

lemma ratio (hD : G.degree i ≤ d) (hk : groupSize d ≤ (L i).card)
    (hp : Groups (L i) (groupSize d) p)
    (hi : i ∈ s) (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ)
    {h : (V → ℕ) → ℝ} (hh : ∀ x ∈ pinned G L s σ, 0 ≤ h x)
    (hc : ∀ x ∈ pinned G L s σ, ∀ y ∈ pinned G L s σ, p (x i) = p (y i) → h x = h y) :
    given (pinned G L s σ) (siteView i) h x ≤
      9/8 * given (pinned G L s σ) (siteView i) h y := by
  have hx' : 0 < (availCard G L x i:ℝ) := Nat.cast_pos.mpr (availCard_pos (mem_filter.mp hx).1 i)
  have hy' : 0 < (availCard G L y i:ℝ) := Nat.cast_pos.mpr (availCard_pos (mem_filter.mp hy).1 i)
  have hn : 0 ≤ ∑ a ∈ avail G L y i, h (recolor y i a) :=
    sum_nonneg fun a ha => hh _ (Projection.dom_recolor hi hy ha)
  rw [site_given hi hx, site_given hi hy, Pv, Pv, ← mul_div_assoc, div_le_div_iff₀ hx' hy']
  have ha := avail_ratio hD hk y x
  have hb := group_sum hD hp hi hx hy hh hc
  exact (mul_le_mul hb ha hy'.le (by positivity)).trans (by
    linarith only [mul_nonneg hn hx'.le])

theorem stable (hσ : σ ∈ Ω G L) (hi : i ∈ s)
    (hD : G.degree i ≤ d) (hk : groupSize d ≤ (L i).card)
    (hp : Groups (L i) (groupSize d) p) :
    Stable (pinned G L s σ) (fun x => p (x i)) (siteView i) := by
  intro h hh hc x hx
  let T := pinned G L s σ
  let u := given T (siteView i) h
  have ht := pinned_nonempty hσ s
  have hu : finE T u = finE T h := finE_given _ _ _
  have h₁ := finE_mono T (f := u) (g := fun _ => 9/8*u x)
    (fun y hy => ratio hD hk hp hi hy hx hh hc)
  have h₂ := finE_mono T (f := fun _ => u x) (g := fun y => 9/8*u y)
    (fun y hy => ratio hD hk hp hi hx hy hh hc)
  rw [finE_const T ht,hu] at h₁
  rw [finE_const T ht,finE_smul,hu] at h₂
  exact ⟨by change 7/8*finE T h ≤ u x; linarith only [h₁,finE_nonneg T hh],h₂⟩

end Block
end Rising
end


/-! ## Narrow -/
section
/-! # Conditioning on the group of one color -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising.Block

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V} {d : ℕ}
  {σ τ : V → ℕ} {i : V} {p : ℕ → ℕ}

def wide (s : Finset V) (L : V → Finset ℕ) (d : ℕ) :=
  s.filter fun i => 2 * groupSize d < (L i).card

def narrow (L : V → Finset ℕ) (p : ℕ → ℕ) (i : V) (x : V → ℕ) (j : V) : Finset ℕ :=
  if j = i then (L i).filter (fun a => p a = p (x i)) else L j

lemma narrow_mem (hτ : τ ∈ pinned G L s σ) (p : ℕ → ℕ) (i : V) :
    τ ∈ Ω G (narrow L p i τ) := by
  obtain ⟨hl,hg⟩ := (mem_Ω_iff ..).mp (mem_filter.mp hτ).1
  refine (mem_Ω_iff ..).mpr ⟨fun j => ?_,hg⟩
  by_cases h : j = i
  · subst j; simpa [narrow] using hl i
  · simpa [narrow,h] using hl j

lemma narrow_pin (hτ : τ ∈ pinned G L s σ) (p : ℕ → ℕ) (i : V) :
    (pinned G L s σ).filter (fun y => p (y i) = p (τ i)) =
      pinned G (narrow L p i τ) s τ := by
  ext y
  simp only [pinned,mem_filter,mem_Ω_iff, IsProper]
  constructor
  · rintro ⟨⟨⟨hl,hg⟩,he⟩,hp⟩
    refine ⟨⟨fun j => ?_,hg⟩,fun j hj => (he j hj).trans ((mem_filter.mp hτ).2 j hj).symm⟩
    by_cases h : j = i
    · subst j; simpa [narrow,hp] using hl i
    · simpa [narrow,h] using hl j
  · rintro ⟨⟨hl,hg⟩,he⟩
    have h : y i ∈ (L i).filter (fun a => p a = p (τ i)) := by simpa [narrow] using hl i
    refine ⟨⟨⟨fun j => ?_,hg⟩,fun j hj => (he j hj).trans ((mem_filter.mp hτ).2 j hj)⟩,
      (mem_filter.mp h).2⟩
    by_cases e : j = i
    · subst j; exact (mem_filter.mp h).1
    · simpa [narrow,e] using hl j

lemma narrow_size (hτ : τ ∈ pinned G L s σ) (hp : Groups (L i) (groupSize d) p) :
    groupSize d ≤ (narrow L p i τ i).card ∧ (narrow L p i τ i).card ≤ 2 * groupSize d := by
  have h := hp.2 _ (((mem_Ω_iff ..).mp (mem_filter.mp hτ).1).1 i)
  simpa [narrow,mem_Icc] using h

lemma narrow_decrease (hτ : τ ∈ pinned G L s σ) (hp : Groups (L i) (groupSize d) p)
    (hi : i ∈ wide s L d) :
    (wide s (narrow L p i τ) d).card < (wide s L d).card := by
  have hn : i ∉ wide s (narrow L p i τ) d := fun h =>
    (not_lt_of_ge (narrow_size hτ hp).2) (mem_filter.mp h).2
  apply card_lt_card
  refine ⟨?_,fun h => hn (h hi)⟩
  intro j hj
  have hji : j ≠ i := ne_of_mem_of_not_mem hj hn
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1, by simpa [narrow,hji] using (mem_filter.mp hj).2⟩

lemma narrow_spare (hτ : τ ∈ pinned G L s σ) (hp : Groups (L i) (groupSize d) p)
    (hD : G.degree i ≤ d) (hL : ∀ j, G.degree j + 1 ≤ (L j).card) :
    (∀ j, G.degree j + 1 ≤ (narrow L p i τ j).card) ∧
    (∀ j, Root.Tight G (narrow L p i τ) j → Root.Tight G L j) := by
  have hc := (narrow_size hτ hp).1
  unfold groupSize at hc
  constructor
  · intro j
    by_cases hj : j = i
    · subst j; omega
    · simpa [narrow,hj] using hL j
  · intro j
    by_cases hj : j = i
    · subst j; unfold Root.Tight; omega
    · simp [Root.Tight,narrow,hj]

end Rising.Block
end


/-! ## Short -/
section
/-! # Small sets without a palette size bound -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising.Block
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V}
  {d m n : ℕ} {σ : V → ℕ} {T : Finset (V → ℕ)} {f : (V → ℕ) → ℝ}
  {J : V → (V → ℕ) → ℝ} {R : V → V → Prop}

noncomputable def shortCost (d m n : ℕ) : ℝ :=
  4^n * (1 + baseCost (2 * groupSize d) m)

lemma short_one (d m n : ℕ) : 1 ≤ shortCost d m n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (le_add_of_nonneg_right (baseCost_nn _ _))

theorem short (hD : G.maxDegree ≤ d) (hs : s.card ≤ m)
    (hf : ∀ x ∈ T, 0 ≤ f x)
    (hsite : ∀ i ∈ s, ∀ x ∈ T, loss T (siteView i) f x ≤ J i x)
    (hstep : ∀ x ∈ T, ∀ y ∈ T, Root.Move G s R x y →
      (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤ 2 * ((∑ i ∈ s, J i x) + ∑ i ∈ s, J i y))
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hr : ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → Root.Tight G L i → Root.Tight G L j → R i j)
    (hσ : σ ∈ Ω G L) (hu : pinned G L s σ ⊆ T)
    (hw : (wide s L d).card ≤ n) :
    Pays (pinned G L s σ) s f J (fun _ => shortCost d m n) := by
  have hj (i) (hi : i ∈ s) (x) (hx : x ∈ T) : 0 ≤ J i x :=
    (loss_nn _ hf hx).trans (hsite i hi x hx)
  induction n using Nat.strong_induction_on generalizing L σ with
  | h n ih =>
    let U := pinned G L s σ
    have hj' (i) (hi : i ∈ s) (x) (hx : x ∈ U) := hj i hi x (hu hx)
    have hf' (x) (hx : x ∈ U) := hf x (hu hx)
    rcases (wide s L d).eq_empty_or_nonempty with he|⟨i,hi⟩
    · have hq (i) (hi : i ∈ s) : (L i).card ≤ 2 * groupSize d := by
        apply le_of_not_gt
        intro h
        have h' : i ∈ wide s L d := mem_filter.mpr ⟨hi,h⟩
        simp [he] at h'
      have hp : 0 < 2 * groupSize d := by unfold groupSize; positivity
      refine pays_mono (small_pays hq hp hL hs hσ hf' hj' hr
        (fun _ hx _ hy => hstep _ (hu hx) _ (hu hy))) hj' ?_
      intro j _
      unfold shortCost
      refine (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans ?_
      exact le_mul_of_one_le_left (add_nonneg zero_le_one (baseCost_nn _ _))
        (one_le_pow₀ (by norm_num))
    obtain ⟨his,hsize⟩ := mem_filter.mp hi
    have hdi := (G.degree_le_maxDegree i).trans hD
    have hk : groupSize d ≤ (L i).card := by omega
    obtain ⟨p,hp⟩ := form_groups (show 0 < groupSize d by unfold groupSize; positivity) hk
    let X := fun x : V → ℕ => p (x i)
    let Y := siteView i
    have hn : 0 < n := (card_pos.mpr ⟨i,hi⟩).trans_le hw
    have split := stable_split (stable hσ his hdi hk hp) (pinned_nonempty hσ s) hf'
    have hpart : ent U f - ent U (given U X f) ≤
        ∑ j ∈ s, shortCost d m (n-1) * finE U (J j) := by
      apply pays_average
      intro τ hτ
      have he : (U.filter fun y => X y = X τ) = pinned G (narrow L p i τ) s τ :=
        narrow_pin hτ p i
      rw [he]
      obtain ⟨hL',ht⟩ := narrow_spare hτ hp hdi hL
      refine ih (n-1) (by omega) hL'
        (fun j hj k hk had h₁ h₂ => hr _ hj _ hk had (ht j h₁) (ht k h₂))
        (narrow_mem hτ p i) ?_ ?_
      · rw [← he]
        exact Subset.trans (filter_subset _ _) hu
      · have := narrow_decrease hτ hp hi
        omega
    have hsingle : ent U f - ent U (given U Y f) ≤ ∑ j ∈ s, finE U (J j) := by
      have hl := refine_loss (A := Y) hf hu Y (fun _ _ _ _ h => h)
      refine (hl.trans (finE_mono U (fun x hx => hsite i his x (hu hx)))).trans ?_
      exact single_le_sum (fun j hj => finE_nonneg _ (hj' j hj)) his
    let D := ∑ j ∈ s, finE U (J j)
    have hd : 0 ≤ D := sum_nonneg fun j hj => finE_nonneg _ (hj' j hj)
    have hmul : D ≤ shortCost d m (n-1) * D := le_mul_of_one_le_left hd (short_one ..)
    have hrec : shortCost d m n = 4 * shortCost d m (n-1) := by
      cases n with
      | zero => omega
      | succ n => simp [shortCost,pow_succ',mul_assoc]
    rw [← mul_sum] at hpart
    unfold Pays
    rw [← mul_sum,hrec]
    change ent U f ≤ 4 * shortCost d m (n-1) * D
    change ent U f ≤ 2 * ((ent U f - ent U (given U X f)) + (ent U f - ent U (given U Y f))) at split
    change ent U f - ent U (given U X f) ≤ shortCost d m (n-1) * D at hpart
    change ent U f - ent U (given U Y f) ≤ D at hsingle
    linarith only [split,hpart,hsingle,hmul]

end Rising.Block
end


/-! ## Width -/
section
/-! # Bounded degree with lists in an arbitrary finite palette -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V}
  {d q : ℕ} {σ : V → ℕ} {f : (V → ℕ) → ℝ}

def widthCost (d : ℕ) : ℝ :=
  let m := radius (d+1)
  Block.shortCost d m m * 2 ^ ((d+1)^m)

lemma width_one (d : ℕ) : 1 ≤ widthCost d :=
  one_le_mul_of_one_le_of_one_le (Block.short_one ..) (one_le_pow₀ (by norm_num))

theorem bounded_degree_entropy (hq : ∀ i, L i ⊆ range q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hD : G.maxDegree ≤ d)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x) :
    let T := pinned G L s σ
    ent T f ≤ widthCost d * ((∑ i ∈ s, lossAt T (siteView i) f) +
      ∑ i ∈ s, ∑ j ∈ tightEdges G L s i, lossAt T (pairView i j) f) := by
  intro T
  let E := tightEdges G L s
  let J := bill T f E
  let m := radius (d+1)
  let A := Block.shortCost d m m
  let k := (1 / (((d+1:ℕ):ℝ)+1))
  let c := k^2/32
  have hk : 0 < k := by unfold k; positivity
  have hk' : k < 1 := by
    unfold k
    rw [div_lt_one (by positivity)]
    have : 0 < (((d+1:ℕ):ℝ)) := by positivity
    linarith
  have hkD : (G.maxDegree:ℝ) ≤ 1 / k - 1 := by
    unfold k
    rw [one_div,one_div,inv_inv,add_sub_cancel_right]
    exact Nat.cast_le.mpr (hD.trans (Nat.le_succ _))
  have hc : 0 < c := by unfold c; positivity
  have hm : 2 ≤ c * ((m:ℝ)-1) := by
    unfold c k m radius
    push_cast
    field_simp
    linarith
  have hA : 0 ≤ A := zero_le_one.trans (Block.short_one ..)
  have hj (i) (_ : i ∈ s) (x) (hx : x ∈ T) : 0 ≤ J i x := bill_nn hf E i x hx
  have hC (i) (_ : i ∈ s) : ballCost G m A s i ≤ widthCost d := by
    refine (ballCost_le G m hA s i).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_left (Nat.add_le_add_right hD 1) _)) hA
  suffices pays : Pays T s f J (fun _ => widthCost d) by
    unfold Pays J at pays
    simp_rw [bill_mean, ← mul_sum, sum_add_distrib] at pays
    exact pays
  refine pays_mono (D := ballCost G m A s) ?_ hj hC
  refine delete (C := ballCost G m A) (m := m) hf hj (fun h => ballCost_mono G m hA h) ?_ ?_ hσ
  · intro a ha τ hτ hn
    have hj' := fun i hi x hx => hj i (ha hi) x (Root.subpin hτ ha hx)
    refine pays_mono ?_ hj' (fun i _ => le_ballCost G m hA a i)
    exact Block.short (R := fun i j => j ∈ E i) hD hn hf (fun i _ => bill_site hf E i)
      (fun _ hx _ hy => bill_step hf E hx hy) hL
      (fun i _ j hj had ht ht' => mem_filter.mpr ⟨ha hj,had,ht,ht'⟩)
      (mem_filter.mp hτ).1 (fun _ hx => Root.subpin hτ ha hx)
      ((card_le_card (filter_subset _ _)).trans hn)
  · intro a _ τ hτ hn hs
    have ei := Projection.uniform hq hL (mem_filter.mp hτ).1 hk hk' hkD a
    exact ⟨fun _ => c, ei, fun _ _ => hc.le,
      ballCost_drop G hc hm hA hn hs (r := fun _ => c) (fun _ _ => le_rfl)⟩

end Rising
end
end


/-! ## Relative -/
section
/-! # The relative-slack theorem for proper list colorings -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V}
  {σ : V → ℕ} {f : (V → ℕ) → ℝ} {κ : ℝ} {q S : ℕ}

def threshold (κ : ℝ) := max 2 ((32 / (κ^2/32))^2)
def cutoff (κ : ℝ) : ℕ := ⌈threshold κ * (1/κ)⌉₊
def relativeCost (κ : ℝ) := max (widthCost (cutoff κ)) (bigCost κ)

lemma relative_one (κ : ℝ) : 1 ≤ relativeCost κ :=
  (width_one _).trans (le_max_left _ _)

omit [Fintype V] [DecidableEq V] in
lemma lossAt_nn {Y : Type} [DecidableEq Y] {T : Finset (V → ℕ)}
    (hf : ∀ x ∈ T, 0 ≤ f x) (A : (V → ℕ) → Y) : 0 ≤ lossAt T A f :=
  sub_nonneg.mpr (given_ent_le hf A)

/-- A constant chosen before the graph, lists, palette, and pinning. The
cost of exchanges vanishes when no adjacent pair is simultaneously tight. -/
theorem relative_entropy (hk : 0 < κ) (hk1 : κ < 1)
    (hS : 0 < S) (hD : (G.maxDegree:ℝ) / S ≤ 1 / κ - 1)
    (hq : ∀ i, L i ⊆ range q) (hL : ∀ i, G.degree i + S ≤ (L i).card)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x) :
    let T := pinned G L s σ
    ent T f ≤ relativeCost κ * ((∑ i ∈ s, lossAt T (siteView i) f) +
      ∑ i ∈ s, ∑ j ∈ tightEdges G L s i, lossAt T (pairView i j) f) := by
  intro T
  have hs : 0 < (S:ℝ) := Nat.cast_pos.mpr hS
  have hn : 0 ≤ ∑ i ∈ s, lossAt T (siteView i) f := sum_nonneg fun _ _ => lossAt_nn hf _
  have he : 0 ≤ ∑ i ∈ s, ∑ j ∈ tightEdges G L s i, lossAt T (pairView i j) f :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => lossAt_nn hf _
  rcases le_or_gt (threshold κ) (S:ℝ) with h|h
  · have h2 : 2 ≤ S := by exact_mod_cast (le_max_left _ _).trans h
    refine (large_surplus hq h2 hL hσ hk hk1 hD ((le_max_right _ _).trans h) hf).trans ?_
    exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right he) hn
      (zero_le_one.trans (relative_one κ))
  · have hcut : (G.maxDegree:ℝ) ≤ cutoff κ := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [mul_comm]
      exact ((div_le_iff₀ hs).mp (hD.trans (sub_le_self _ zero_le_one))).trans
        (mul_le_mul_of_nonneg_left h.le (by positivity))
    have h₁ (i) : G.degree i + 1 ≤ (L i).card :=
      (Nat.add_le_add_left hS _).trans (hL i)
    exact (bounded_degree_entropy hq h₁ (Nat.cast_le.mp hcut) hσ hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hn he))

/-- Two spare colors at every vertex. The bound is uniform in the
degree, the number of vertices, and the size of the palette. -/
theorem relative_single (hk : 0 < κ) (hk1 : κ < 1)
    (hS : 2 ≤ S) (hD : (G.maxDegree:ℝ) / S ≤ 1 / κ - 1)
    (hq : ∀ i, L i ⊆ range q) (hL : ∀ i, G.degree i + S ≤ (L i).card)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ pinned G L s σ, 0 ≤ f x) :
    let T := pinned G L s σ
    ent T f ≤ relativeCost κ * ∑ i ∈ s, lossAt T (siteView i) f := by
  have h₁ (i : V) : tightEdges G L s i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have := (mem_filter.mp hj).2.2.1
    have := hL i
    omega
  simpa only [h₁,sum_empty,sum_const_zero,add_zero] using
    relative_entropy hk hk1 (by omega : 0 < S) hD hq hL hσ hf

end Rising
end
end


/-! ## Transition -/
section
/-! # Symmetric stochastic matrices, with no spectral sign restriction -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising

structure Rev {X : Type*} (T : Finset X) (P : X → X → ℝ) : Prop where
  nonneg : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ P x y
  row : ∀ x ∈ T, ∑ y ∈ T, P x y = 1
  symm : ∀ x ∈ T, ∀ y ∈ T, P x y = P y x

namespace Rev
variable {X : Type*} {T : Finset X} {P : X → X → ℝ} {x : X}

lemma ofPSD (h : IsRevPSDChain T P) : Rev T P := ⟨h.nonneg, h.row_sum, h.symm⟩

lemma stationary (h : Rev T P) (f : X → ℝ) :
    finE T (markovApply T P f) = finE T f := finE_markovApply h.row h.symm _

lemma range (h : Rev T P) {f : X → ℝ} (hf : ∀ y ∈ T, |f y| ≤ 1) (hx : x ∈ T) :
    |markovApply T P f x| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.row x hx).le)
  refine sum_le_sum fun y hy => ?_
  rw [abs_mul,abs_of_nonneg (h.nonneg x hx y hy)]
  exact mul_le_of_le_one_right (h.nonneg x hx y hy) (hf y hy)

lemma step_nn (h : Rev T P) {f : X → ℝ} (hf : ∀ y ∈ T, 0 ≤ f y) (hx : x ∈ T) :
    0 ≤ markovApply T P f x := sum_nonneg fun y hy => mul_nonneg (h.nonneg x hx y hy) (hf _ hy)

lemma edge_zero (h : Rev T P) {f : X → ℝ} (hf : ∀ y ∈ T, 0 ≤ f y) (hx : x ∈ T)
    (he : markovApply T P f x = 0) {y : X} (hy : y ∈ T) (hp : 0 < P x y) : f y = 0 := by
  have h' : P x y * f y ≤ markovApply T P f x :=
    single_le_sum (f := fun z => P x z * f z) (fun z hz =>
      mul_nonneg (h.nonneg x hx z hz) (hf _ hz)) hy
  by_contra hn
  exact (mul_pos hp ((hf y hy).lt_of_ne (Ne.symm hn))).not_ge (h'.trans_eq he)

lemma jensen_row (h : Rev T P) (f : X → ℝ) (hx : x ∈ T) :
    (∑ y ∈ T, P x y * smallDiff (f y) (markovApply T P f x)) =
      markovApply T P (fun y => phi (f y)) x - phi (markovApply T P f x) := by
  let b := markovApply T P f x
  let D := Real.log b + 1
  have h₁ : (∑ y ∈ T, P x y * (D * (f y - b))) = 0 := by
    simp_rw [mul_left_comm (P x _) D, ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, h.row x hx]
    change D * (b - 1*b) = 0
    ring
  change (∑ y ∈ T, P x y * (phi (f y) - phi b - D * (f y - b))) = _
  simp_rw [mul_sub (P x _) (_ - _) (D * _),sum_sub_distrib,h₁,sub_zero,mul_sub,
    sum_sub_distrib,← sum_mul,h.row x hx,one_mul]
  rfl

lemma jensen (h : Rev T P) (f : X → ℝ) :
    finE T (fun x => ∑ y ∈ T, P x y * smallDiff (f y) (markovApply T P f x)) =
      ent T f - ent T (markovApply T P f) := by
  rw [finE_congr T (fun x hx => h.jensen_row f hx),finE_sub,h.stationary,
    ent,ent,h.stationary]
  ring

end Rev
end Rising
end


/-! ## Serial -/
section
/-! # Serial Kempe proposals on lists

Each trial chooses a vertex and a palette color. An allowed component T is
flipped with probability w(T)/|T|. The weight can suppress cycles or large
components. The reverse proposal is rooted at the same vertex. -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {w : Finset V → ℝ}
  {q : ℕ} {x y : V → ℕ} {i : V} {c : ℕ} {a p : ℝ}

structure Rule (G : SimpleGraph V) (w : Finset V → ℝ) (a p : ℝ) : Prop where
  pos : 0 < a
  first : a ≤ p
  one : p ≤ 1
  bounds : ∀ t, 0 ≤ w t ∧ w t ≤ 1
  singleton : ∀ i, w {i} = p
  pair : ∀ i j, G.Adj i j → a ≤ w {i,j}

def accept (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (w : Finset V → ℝ) (x : V → ℕ) (i : V) (c : ℕ) : ℝ :=
  if c ≠ x i ∧ kempeFlip G x i c ∈ Ω G L
  then w (kempeCluster G x i c) / (kempeCluster G x i c).card else 0

def trial (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (w : Finset V → ℝ) (x : V → ℕ) (i : V) (c : ℕ) (y : V → ℕ) :=
  (if x = y then 1 - accept G L w x i c else 0) +
    (if kempeFlip G x i c = y then accept G L w x i c else 0)

def kernel (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (q : ℕ) (w : Finset V → ℝ) (x y : V → ℕ) :=
  (∑ i, ∑ c ∈ range q, trial G L w x i c y) / ((Fintype.card V:ℝ) * q)

lemma accept_bounds (hw : Rule G w a p) (L : V → Finset ℕ) (x : V → ℕ) (i : V) (c : ℕ) :
    0 ≤ accept G L w x i c ∧ accept G L w x i c ≤ 1 := by
  have hc : (1:ℝ) ≤ (kempeCluster G x i c).card := by
    exact_mod_cast (show 1 ≤ (kempeCluster G x i c).card from kempeCluster_card_pos ..)
  unfold accept
  split
  · exact ⟨div_nonneg (hw.bounds _).1 (by positivity),
      (div_le_one (by positivity)).mpr ((hw.bounds _).2.trans hc)⟩
  · norm_num

lemma trial_nn (hw : Rule G w a p) (L : V → Finset ℕ) (x y : V → ℕ) (i : V) (c : ℕ) :
    0 ≤ trial G L w x i c y := by
  obtain ⟨h₀,h₁⟩ := accept_bounds hw L x i c
  unfold trial
  split_ifs <;> linarith

lemma trial_row (hx : x ∈ Ω G L) (w : Finset V → ℝ) (i : V) (c : ℕ) :
    ∑ y ∈ Ω G L, trial G L w x i c y = 1 := by
  unfold trial
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,if_pos hx]
  by_cases h : kempeFlip G x i c ∈ Ω G L
  · rw [if_pos h]; ring
  · simp [h,accept]

lemma picked (hq : ∀ i, L i ⊆ range q) (hy : y ∈ Ω G L) (hne : x ≠ y)
    (w : Finset V → ℝ) (i : V) :
    (∑ c ∈ range q, trial G L w x i c y) =
      if kempeFlip G x i (y i) = y then w (kempeCluster G x i (y i)) /
        (kempeCluster G x i (y i)).card else 0 := by
  have hiy := hq i (((mem_Ω_iff ..).mp hy).1 i)
  rw [sum_eq_single_of_mem _ hiy]
  · have h₀ (he : kempeFlip G x i (y i) = y) : y i ≠ x i := by
      intro e
      rw [e,kempeFlip_eq_self_of_eq] at he
      exact hne he
    by_cases he : kempeFlip G x i (y i) = y
    · simp [trial,hne,he,accept,h₀ he,hy]
    · simp [trial,hne,he]
  intro c hc hci
  have h : kempeFlip G x i c ≠ y := fun h => hci ((kempeFlip_self ..).symm.trans (congrFun h i))
  simp [trial,hne,h]

lemma symmetric (hq : ∀ i, L i ⊆ range q) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (w : Finset V → ℝ) : kernel G L q w x y = kernel G L q w y x := by
  by_cases h : x = y
  · rw [h]
  unfold kernel
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [picked hq hy h,picked hq hx (Ne.symm h)]
  have eq (u v : V → ℕ) (he : kempeFlip G u i (v i) = v) :
      kempeFlip G v i (u i) = u ∧ kempeCluster G v i (u i) = kempeCluster G u i (v i) := by
    exact ⟨(congrArg (fun z => kempeFlip G z i (u i)) he.symm).trans (kempeFlip_invol ..),
      (congrArg (fun z => kempeCluster G z i (u i)) he.symm).trans (kempeCluster_kempeFlip ..)⟩
  by_cases he : kempeFlip G x i (y i) = y
  · obtain ⟨hr,hc⟩ := eq _ _ he
    rw [if_pos he,if_pos hr,hc]
  · rw [if_neg he,if_neg (fun hr => he (eq _ _ hr).1)]

variable [Nonempty V]

theorem reversible (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q) (hw : Rule G w a p) :
    Rev (Ω G L) (kernel G L q w) := by
  refine ⟨fun x _ y _ => div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => trial_nn hw _ _ _ _ _) (by positivity), ?_,
    fun _ hx _ hy => symmetric hq hx hy w⟩
  intro x hx
  unfold kernel
  rw [← sum_div,sum_comm]
  simp_rw [sum_comm (s := Ω G L) (t := range q),trial_row hx]
  simp [Fintype.card_pos.ne',hq'.ne']

lemma hold (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hw : Rule G w a p) (hx : x ∈ Ω G L) : 1/(q:ℝ) ≤ kernel G L q w x x := by
  have h₁ (i : V) : (1:ℝ) ≤ ∑ c ∈ range q, trial G L w x i c x := by
    have hi := hq i (((mem_Ω_iff ..).mp hx).1 i)
    refine le_trans ?_ (single_le_sum (f := fun c => trial G L w x i c x)
      (fun c _ => trial_nn hw L x x i c) hi)
    simp [trial,accept]
  have hN : 0 < (Fintype.card V:ℝ) := by positivity
  have hQ : 0 < (q:ℝ) := by positivity
  unfold kernel
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (sum_le_sum fun i _ => h₁ i)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact le_of_eq (by field_simp)

end Rising.Serial
end
end


/-! ## ShortFlips -/
section
/-! # The one-site and two-site entries of serial kernels -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {w : Finset V → ℝ}
  {q : ℕ} {x y : V → ℕ} {i j : V} {c : ℕ} {a p : ℝ}

omit [DecidableRel G.Adj] in
lemma pair_exchange (had : G.Adj i j) (he : pairView i j x = pairView i j y) (hne : x ≠ y) :
    Root.Exchange G univ x y i j := by
  simp only [pairView,Prod.mk.injEq] at he
  have h (k : V) (ki : k ≠ i) (kj : k ≠ j) : x k = y k := by
    simpa [recolor,ki,kj] using congrFun he.1 k
  have h' : x i ≠ y i ∨ x j ≠ y j := by
    by_contra! bad
    apply hne
    funext k
    by_cases ki : k = i
    · subst k; exact bad.1
    by_cases kj : k = j
    · subst k; exact bad.2
    exact h k ki kj
  obtain ⟨hmin,hmax⟩ := he.2
  exact ⟨mem_univ _,mem_univ _,had,by omega,by omega,fun k _ => h k⟩

lemma exchange_changes (hx : x ∈ Ω G L) (he : Root.Exchange G univ x y i j) :
    changed univ x y = {i,j} := by
  obtain ⟨_,_,had,h₁,h₂,hs⟩ := he
  have h := ((mem_Ω_iff ..).mp hx).2 i j had
  ext k
  simp only [changed,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  by_cases ki : k = i
  · subst k; simp [← h₂,h]
  by_cases kj : k = j
  · subst k; simp [← h₁,h.symm]
  simp [ki,kj,hs k (mem_univ _) ki kj]

lemma exchange_cluster (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (he : Root.Exchange G univ x y i j) :
    kempeCluster G x i (y i) = {i,j} := by
  have hset := exchange_changes hx he
  obtain ⟨_,_,had,h₁,h₂,hs⟩ := he
  have px := ((mem_Ω_iff ..).mp hx).2
  have py := ((mem_Ω_iff ..).mp hy).2
  ext k
  rw [mem_kempeCluster_iff]
  constructor
  · intro h
    have h' := (SimpleGraph.reachable_iff_reflTransGen ..).mp h
    clear h
    induction h' with
    | refl => exact mem_insert_self ..
    | @tail b c _ hbc ih =>
      rw [← hset]
      refine mem_filter.mpr ⟨mem_univ _,fun hc => ?_⟩
      have p₁ := px b c hbc.1
      have p₂ := py b c hbc.1
      have hcol := hbc.2.2
      rcases mem_insert.mp ih with hbi|hbj
      · subst b
        exact hcol.elim (fun e => p₁ e.symm) (fun e => p₂ (e.symm.trans hc))
      · obtain rfl := mem_singleton.mp hbj
        exact hcol.elim (fun e => p₂ (h₁.symm.trans (e.symm.trans hc)))
          (fun e => p₁ (h₂.trans e.symm))
  · intro h
    rcases mem_insert.mp h with hki|hkj
    · subst k; exact SimpleGraph.Reachable.refl _
    · obtain rfl := mem_singleton.mp hkj
      exact SimpleGraph.Adj.reachable (show (kempeGraph G x (x i) (y i)).Adj i k from
        ⟨had,Or.inl rfl,Or.inr h₂⟩)

lemma exchange_flip (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (he : Root.Exchange G univ x y i j) : kempeFlip G x i (y i) = y := by
  have hc := exchange_cluster hx hy he
  obtain ⟨_,_,had,h₁,h₂,hs⟩ := he
  have h := ((mem_Ω_iff ..).mp hx).2 i j had
  funext k
  by_cases ki : k = i
  · subst k; exact kempeFlip_self ..
  by_cases kj : k = j
  · subst k; simp [kempeFlip,hc,h.symm,← h₁]
  simp [kempeFlip,hc,ki,kj,hs k (mem_univ _) ki kj]

lemma single_cluster (hx : x ∈ Ω G L) (hc : c ∈ avail G L x i) :
    kempeCluster G x i c = {i} := by
  rw [avail,mem_filter] at hc
  rw [mem_Ω_iff] at hx
  ext u
  rw [mem_kempeCluster_iff,mem_singleton]
  constructor
  · intro ⟨path⟩
    cases path with
    | nil => rfl
    | @cons _ v _ huv _ =>
      rcases huv.2.2 with h|h
      · exact ((hx.2 i v huv.1) h.symm).elim
      · exact (hc.2 v huv.1 h).elim
  · rintro rfl
    exact SimpleGraph.Reachable.refl _

lemma single_flip (hx : x ∈ Ω G L) (hc : c ∈ avail G L x i) :
    kempeFlip G x i c = recolor x i c := by
  funext j
  unfold kempeFlip
  rw [single_cluster hx hc]
  by_cases e : j = i
  · subst j; simp [recolor]
  · simp [recolor,e]

lemma single_avail (hy : y ∈ Ω G L) (he : siteView i x = siteView i y) :
    y i ∈ avail G L x i := by
  obtain ⟨hl,hp⟩ := (mem_Ω_iff ..).mp hy
  refine mem_filter.mpr ⟨hl i,fun j had => ?_⟩
  rw [view_eq he j had.ne.symm]
  exact (hp _ _ had).symm

lemma offdiag (hq : ∀ i, L i ⊆ range q) (hw : Rule G w a p)
    (hy : y ∈ Ω G L) (hne : x ≠ y) (h : kempeFlip G x i (y i) = y) :
    (w (kempeCluster G x i (y i)) / (kempeCluster G x i (y i)).card) /
      ((Fintype.card V:ℝ)*q) ≤ kernel G L q w x y := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ c ∈ range q, trial G L w x j c y)
    (fun j _ => sum_nonneg fun _ _ => trial_nn hw _ _ _ _ _) (mem_univ i))
  rw [picked hq hy hne,if_pos h]

lemma single_entry (hq : ∀ i, L i ⊆ range q) (hw : Rule G w a p)
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (hne : x ≠ y) (he : siteView i x = siteView i y) :
    a / ((Fintype.card V:ℝ)*q) ≤ kernel G L q w x y := by
  have hc := single_avail hy he
  have eq : recolor x i (y i) = y := by
    funext j
    by_cases h : j = i
    · simp [recolor,h]
    · simpa [recolor,h] using view_eq he j h
  have hh := offdiag hq hw hy hne ((single_flip hx hc).trans eq)
  rw [single_cluster hx hc,hw.singleton,card_singleton,Nat.cast_one,div_one] at hh
  exact (div_le_div_of_nonneg_right hw.first (by positivity)).trans hh

lemma pair_entry (hq : ∀ i, L i ⊆ range q) (hw : Rule G w a p)
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (hne : x ≠ y)
    (had : G.Adj i j) (he : pairView i j x = pairView i j y) :
    (a/2) / ((Fintype.card V:ℝ)*q) ≤ kernel G L q w x y := by
  have hm := pair_exchange had he hne
  have hh := offdiag hq hw hy hne (exchange_flip hx hy hm)
  rw [exchange_cluster hx hy hm,card_pair had.ne,Nat.cast_ofNat] at hh
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hw.pair _ _ had)
    (by norm_num)) (by positivity)).trans hh

end Rising.Serial
end
end


/-! ## Overlap -/
section
/-! # Comparing a symmetric transition to conditional expectations

The same transition can occur in several fibers. The bound counts the
number of such fibers, including on the diagonal. -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising.Rev
variable {X Y I : Type*} [DecidableEq Y] {T : Finset X} {P : X → X → ℝ}
    {f : X → ℝ} {x : X} {r b : ℝ} {k : ℕ}

def overlaps (s : Finset I) (A : I → X → Y) (x y : X) :=
  s.filter fun i => A i y = A i x

lemma overlap_sum (T : Finset X) (s : Finset I) (A : I → X → Y) (x : X) (u : X → ℝ) :
    (∑ i ∈ s, ∑ y ∈ T with A i y = A i x, u y) =
      ∑ y ∈ T, ((overlaps s A x y).card:ℝ) * u y := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  unfold overlaps
  rw [← nsmul_eq_mul, ← sum_const,sum_filter]

private lemma entropy_center (hn : T.Nonempty) (hf : ∀ y ∈ T, 0 ≤ f y)
    (hb : 0 < b) : ent T f ≤ finE T (fun y => smallDiff (f y) b) := by
  have h := (sq_nonneg _).trans (smallDiff_sqrt (finE_nonneg _ hf) hb)
  unfold smallDiff at *
  rw [finE_sub,finE_sub,finE_smul,finE_sub,finE_const _ hn,finE_const _ hn]
  unfold ent
  linarith only [h]

lemma dominate_row (hP : Rev T P) (hf : ∀ y ∈ T, 0 ≤ f y) (hx : x ∈ T)
    (s : Finset I) (A : I → X → Y) (hr : 0 < r)
    (hk : ∀ i ∈ s, k ≤ (T.filter fun y => A i y = A i x).card)
    (hm : ∀ y ∈ T, r * (overlaps s A x y).card ≤ P x y) :
    r * k * (∑ i ∈ s, ent (T.filter fun y => A i y = A i x) f) ≤
      ∑ y ∈ T, P x y * smallDiff (f y) (markovApply T P f x) := by
  let b := markovApply T P f x
  let U (i) := T.filter fun y => A i y = A i x
  rcases (hP.step_nn hf hx).eq_or_lt with hb|hb
  · have hzero (y) (hy : y ∈ T) (hpos : 0 < P x y) := hP.edge_zero hf hx hb.symm hy hpos
    have h₁ : (∑ i ∈ s, ent (U i) f) = 0 := by
      refine sum_eq_zero fun i hi => Small.ent_zero (fun y hy => hf y (mem_filter.mp hy).1) ?_
      have hz (y) (hy : y ∈ U i) : f y = 0 := by
        have hne : (overlaps s A x y).Nonempty :=
          ⟨i, mem_filter.mpr ⟨hi,(mem_filter.mp hy).2⟩⟩
        have hy' := (mem_filter.mp hy).1
        exact hzero y hy' ((mul_pos hr (Nat.cast_pos.mpr hne.card_pos)).trans_le (hm y hy'))
      rw [finE_congr _ hz]
      simp [finE]
    have h₂ : (∑ y ∈ T, P x y * smallDiff (f y) (markovApply T P f x)) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      rcases (hP.nonneg _ hx _ hy).eq_or_lt with hp|hp
      · rw [← hp,zero_mul]
      · simp [hzero y hy hp,← hb,smallDiff]
    rw [h₂]
    change r * k * (∑ i ∈ s, ent (U i) f) ≤ 0
    rw [h₁,mul_zero]
  · let u (y) := smallDiff (f y) b
    have hn (y) (hy : y ∈ T) : 0 ≤ u y :=
      (sq_nonneg _).trans (smallDiff_sqrt (hf y hy) hb)
    calc
      _ ≤ r * (∑ i ∈ s, ∑ y ∈ U i, u y) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hr.le
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hu : (U i).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
        have hf' : ∀ y ∈ U i, 0 ≤ f y := fun y hy => hf y (mem_filter.mp hy).1
        have hc : 0 < ((U i).card:ℝ) := Nat.cast_pos.mpr hu.card_pos
        refine (mul_le_mul (Nat.cast_le.mpr (hk i hi)) (entropy_center hu hf' hb)
          (ent_nonneg hf') hc.le).trans_eq ?_
        exact mul_div_cancel₀ _ hc.ne'
      _ = r * (∑ y ∈ T, ((overlaps s A x y).card:ℝ) * u y) :=
        congrArg (r * ·) (overlap_sum T s A x u)
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun y hy => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hm y hy) (hn y hy)

theorem dominate (hP : Rev T P) (hf : ∀ y ∈ T, 0 ≤ f y)
    (s : Finset I) (A : I → X → Y) (hr : 0 < r)
    (hk : ∀ x ∈ T, ∀ i ∈ s, k ≤ (T.filter fun y => A i y = A i x).card)
    (hm : ∀ x ∈ T, ∀ y ∈ T, r * (overlaps s A x y).card ≤ P x y) :
    r * k * (∑ i ∈ s, (ent T f - ent T (given T (A i) f))) ≤
      ent T f - ent T (markovApply T P f) := by
  have h := finE_mono T fun x hx => hP.dominate_row hf hx s A hr (hk x hx) (hm x hx)
  rw [finE_smul,finE_sum T s (fun i x => ent (T.filter fun y => A i y = A i x) f),
    hP.jensen f] at h
  simp_rw [total_entropy T (A _) f]
  exact h

end Rising.Rev
end


/-! ## Incidence -/
section
/-! # Counting the observations that can make one transition -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Rising.Rev
noncomputable section
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ} {i : V} {S : ℕ}

lemma site_count (hL : ∀ i, G.degree i + S ≤ (L i).card)
    (hx : x ∈ Ω G L) (i : V) : S ≤ ((Ω G L).filter fun y => siteView i y = siteView i x).card := by
  have h := availCard_ge_sub_degree G L x i
  have := hL i
  have ha : S ≤ (avail G L x i).card :=
    show S ≤ availCard G L x i by omega
  refine ha.trans (card_le_card_of_injOn (recolor x i) ?_ ?_)
  · intro c hc
    exact mem_filter.mpr ⟨recolor_mem_Ω hx hc,single_view fun j hj => by simp [recolor,hj]⟩
  · intro b _ c _ e
    simpa [recolor] using congrFun e i

lemma single_overlap (hne : x ≠ y) :
    (overlaps univ siteView x y).card ≤ 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have sub : overlaps univ siteView x y ⊆ {i} := by
    intro j hj
    have e := (mem_filter.mp hj).2
    exact mem_singleton.mpr (by
      by_contra h
      exact hi ((view_eq e i (Ne.symm h)).symm))
  exact (card_le_card sub).trans_eq (card_singleton _)

def edges (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) :=
  (univ : Finset V).sigma (fun i => tightEdges G L univ i)

def pairObs (e : Σ _ : V, V) := pairView e.1 e.2

omit [DecidableEq V] in
lemma edge_card (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) :
    (edges G L).card ≤ Fintype.card V * G.maxDegree := by
  rw [edges,card_sigma]
  calc
    _ ≤ ∑ _ : V, G.maxDegree := by
      refine sum_le_sum fun i _ => le_trans ?_ (G.degree_le_maxDegree i)
      rw [← G.card_neighborFinset_eq_degree]
      exact card_le_card fun j hj => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hj).2.1
    _ = _ := by simp

omit [DecidableEq V] in
lemma edge_one (hL : ∀ i, G.degree i + S ≤ (L i).card) (hS : 0 < S)
    {e} (he : e ∈ edges G L) : S = 1 := by
  have h := (mem_filter.mp (mem_sigma.mp he).2).2.2.1
  have := hL e.fst
  omega

lemma pair_overlap (hx : x ∈ Ω G L) (hne : x ≠ y) :
    (overlaps (edges G L) pairObs x y).card ≤ 2 := by
  let A := overlaps (edges G L) pairObs x y
  have shape (e) (he : e ∈ A) : G.Adj e.fst e.snd ∧ changed univ x y = {e.fst,e.snd} := by
    obtain ⟨he,hv⟩ := mem_filter.mp he
    have had := (mem_filter.mp (mem_sigma.mp he).2).2.1
    exact ⟨had,exchange_changes hx (pair_exchange had hv.symm hne)⟩
  rcases A.eq_empty_or_nonempty with h|⟨e,he⟩
  · change A.card ≤ 2
    simp [h]
  obtain ⟨had,hc⟩ := shape e he
  rw [← card_pair had.ne]
  apply card_le_card_of_injOn (fun z : Σ _ : V, V => z.fst)
  · intro z hz
    rw [← hc,(shape z hz).2]
    exact mem_insert_self ..
  · rintro ⟨i,j⟩ h₁ ⟨k,l⟩ h₂ eq
    change i = k at eq
    subst k
    obtain ⟨hij,he₁⟩ := shape _ h₁
    obtain ⟨hil,he₂⟩ := shape _ h₂
    have e : ({i,j} : Finset V) = {i,l} := he₁.symm.trans he₂
    have h : j ∈ ({i,l} : Finset V) := e ▸ (show j ∈ ({i,j} : Finset V) by simp)
    have hji : j ≠ i := hij.ne.symm
    have hjl := mem_singleton.mp ((mem_insert.mp h).resolve_left hji)
    subst l
    rfl

end Rising.Serial
end
end


/-! ## Minorize -/
section
/-! # Uniform domination by the actual flip trials -/
open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Rising.Rev
namespace Rising.Serial

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {w : Finset V → ℝ}
  {q S : ℕ} {x y : V → ℕ} {a p κ : ℝ}

lemma site_minorize (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hw : Rule G w a p) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) :
    a / ((Fintype.card V:ℝ)*q) * (overlaps univ siteView x y).card ≤ kernel G L q w x y := by
  have ha := hw.pos
  by_cases h : x = y
  · subst y
    refine le_trans ?_ (hold hq hq' hw hx)
    have hcard : (overlaps univ siteView x x).card = Fintype.card V := by simp [overlaps]
    rw [hcard,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have ha1 := hw.first.trans hw.one
    nlinarith only [mul_le_mul_of_nonneg_right ha1
      (show (0:ℝ) ≤ Fintype.card V * (q:ℝ) by positivity)]
  rcases (overlaps univ siteView x y).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,card_empty,Nat.cast_zero,mul_zero]
    exact (reversible hq hq' hw).nonneg _ hx _ hy
  · exact (mul_le_of_le_one_right (by positivity)
      (by exact_mod_cast single_overlap h)).trans
        (single_entry hq hw hx hy h (mem_filter.mp hi).2.symm)

lemma pair_minorize (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) (hS : 0 < S)
    (hk : 0 < κ) (hk1 : κ < 1) (hD : (G.maxDegree:ℝ)/S ≤ 1/κ-1)
    (hw : Rule G w a p) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) :
    (κ/4 * (a/((Fintype.card V:ℝ)*q)) * S) * (overlaps (edges G L) pairObs x y).card ≤
      kernel G L q w x y := by
  have ha := hw.pos
  rcases (overlaps (edges G L) pairObs x y).eq_empty_or_nonempty with he|⟨e,he⟩
  · rw [he,card_empty,Nat.cast_zero,mul_zero]
    exact (reversible hq hq' hw).nonneg _ hx _ hy
  obtain ⟨he,heq⟩ := mem_filter.mp he
  have hs := edge_one hL hS he
  subst S
  rw [Nat.cast_one,mul_one]
  by_cases h : x = y
  · subst y
    have hcard : ((overlaps (edges G L) pairObs x x).card:ℝ) ≤
        (Fintype.card V:ℝ)*G.maxDegree := by
      exact_mod_cast (card_filter_le _ _).trans (edge_card G L)
    rw [Nat.cast_one,div_one] at hD
    have hkd : κ * (G.maxDegree:ℝ) ≤ 1 := by
      rw [mul_comm,← le_div_iff₀ hk]
      exact hD.trans (sub_le_self _ zero_le_one)
    refine (mul_le_mul_of_nonneg_left hcard (by positivity)).trans
      (le_trans ?_ (hold hq hq' hw hx))
    have h₁ : a * (κ * (G.maxDegree:ℝ)) ≤ 1 :=
      (mul_le_of_le_one_right ha.le hkd).trans (hw.first.trans hw.one)
    calc
      _ = (a * (κ * (G.maxDegree:ℝ)) / 4) / q := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h₁]) (by positivity)
  · have hc : ((overlaps (edges G L) pairObs x y).card:ℝ) ≤ 2 := by
      exact_mod_cast pair_overlap hx h
    have had := (mem_filter.mp (mem_sigma.mp he).2).2.1
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans
      (le_trans ?_ (pair_entry hq hw hx hy h had heq.symm))
    calc
      _ = κ * ((a/2) / ((Fintype.card V:ℝ)*q)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hk1.le

end Rising.Serial
end


/-! ## SerialDrop -/
section
/-! # One-step contraction on proper list colorings -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Rising.Rev
noncomputable section
namespace Rising.Serial

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {w : Finset V → ℝ}
  {q S : ℕ} {a p κ : ℝ}

def speed (κ a : ℝ) := κ*a / (8 * relativeCost κ)

lemma speed_pos (hk : 0 < κ) (ha : 0 < a) : 0 < speed κ a :=
  div_pos (mul_pos hk ha) (mul_pos (by norm_num) (zero_lt_one.trans_le (relative_one κ)))

omit [Fintype V] [Nonempty V] [DecidableRel G.Adj] in
lemma speed_small (hk : 0 < κ) (hk1 : κ < 1) (hw : Rule G w a p) :
    speed κ a ≤ 1 := by
  have h := relative_one κ
  rw [speed,div_le_one (by linarith)]
  have h' := mul_le_of_le_one_right hk.le (hw.first.trans hw.one)
  linarith only [h,h',hk1]

omit [DecidableEq V] in
lemma surplus_le (hq : ∀ i, L i ⊆ range q)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) : S ≤ q := by
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  exact (Nat.le_add_left S _).trans ((hL i).trans ((card_le_card (hq i)).trans_eq (card_range q)))

set_option maxHeartbeats 800000 in
theorem entropy_drop (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) (hS : 0 < S)
    (hk : 0 < κ) (hk1 : κ < 1) (hD : (G.maxDegree:ℝ)/S ≤ 1/κ-1)
    (hw : Rule G w a p) (hT : (Ω G L).Nonempty)
    (f : (V → ℕ) → ℝ) (hf : ∀ x ∈ Ω G L, 0 ≤ f x) :
    let T := Ω G L
    let K := kernel G L q w
    ent T (markovApply T K f) ≤
      (1 - speed κ a * S / ((Fintype.card V:ℝ)*q)) * ent T f := by
  intro T K
  obtain ⟨σ,hσ⟩ := hT
  have hpin : pinned G L univ σ = Ω G L := by simp [pinned]
  have h := relative_entropy (s := univ) hk hk1 hS hD hq hL hσ (f := f) (by rwa [hpin])
  rw [hpin] at h
  let D := ent T f - ent T (markovApply T K f)
  let I := ∑ i, lossAt T (siteView i) f
  let J := ∑ i, ∑ j ∈ tightEdges G L univ i, lossAt T (pairView i j) f
  let b := a/((Fintype.card V:ℝ)*q)
  have ha := hw.pos
  have hb : 0 < b := by unfold b; positivity
  have rev := reversible hq hq' hw
  have hI : b * S * I ≤ D := rev.dominate hf univ siteView hb
    (fun _ hx i _ => site_count hL hx i) (fun _ hx _ hy => site_minorize hq hq' hw hx hy)
  have hJ : κ/4 * b * S * J ≤ D := by
    have hc := rev.dominate hf (edges G L) pairObs (r := κ/4*b*S) (k := 1)
      (by positivity) (fun x hx _ _ => card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
      (fun _ hx _ hy => pair_minorize hq hq' hL hS hk hk1 hD hw hx hy)
    rw [Nat.cast_one,mul_one,edges,sum_sigma] at hc
    exact hc
  have hI₀ : 0 ≤ I := sum_nonneg fun _ _ => lossAt_nn hf _
  have hI' : κ/4 * b * S * I ≤ D := by
    have hn := mul_nonneg (mul_nonneg hb.le (Nat.cast_nonneg S)) hI₀
    calc
      _ = κ/4 * (b * S * I) := by ring
      _ ≤ D := (mul_le_of_le_one_left hn (show κ/4 ≤ 1 by linarith only [hk1])).trans hI
  have hboth : κ/4 * b * S * (I+J) ≤ 2*D := by
    rw [mul_add]
    linarith only [hI',hJ]
  have hC : 0 < relativeCost κ := zero_lt_one.trans_le (relative_one κ)
  change ent T f ≤ relativeCost κ * (I+J) at h
  have hf' : speed κ a * S / ((Fintype.card V:ℝ)*q) * ent T f ≤ D := by
    have hpos := speed_pos hk ha
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    calc
      _ = (κ/4 * b * S * (I+J)) / 2 := by unfold speed b; field_simp; ring
      _ ≤ D := by linarith only [hboth]
  unfold D at hf'
  linarith only [hf']

end Rising.Serial
end
end


/-! ## Trials -/
section
/-! # Coupling outside neighbor-color proposals -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Endpoint
noncomputable section
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {w : Finset V → ℝ}
  {q : ℕ} {x y : V → ℕ} {i : V} {c : ℕ} {a p : ℝ}

def evaluate (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (w : Finset V → ℝ)
    (f : (V → ℕ) → ℝ) (x : V → ℕ) (i : V) (c : ℕ) :=
  ∑ y ∈ Ω G L, trial G L w x i c y * f y

lemma trial_apply (f : (V → ℕ) → ℝ) (hx : x ∈ Ω G L) (w : Finset V → ℝ) (i : V) (c : ℕ) :
    evaluate G L w f x i c = (1-accept G L w x i c)*f x +
      accept G L w x i c * f (kempeFlip G x i c) := by
  simp only [evaluate,trial,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,if_pos hx]
  by_cases h : kempeFlip G x i c ∈ Ω G L
  · rw [if_pos h]
  · simp [accept,h]

lemma kernel_apply (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (q : ℕ) (w : Finset V → ℝ) (f : (V → ℕ) → ℝ) (x) :
    markovApply (Ω G L) (kernel G L q w) f x =
      (∑ i, ∑ c ∈ range q, evaluate G L w f x i c) / ((Fintype.card V:ℝ)*q) := by
  simp only [markovApply,kernel,evaluate,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_comm

lemma evaluate_bounded (hw : Rule G w a p) (hx : x ∈ Ω G L)
    {f : (V → ℕ) → ℝ} (hf : ∀ x ∈ Ω G L, |f x| ≤ 1) (i : V) (c : ℕ) :
    |evaluate G L w f x i c| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (trial_row hx w i c).le)
  refine sum_le_sum fun y hy => ?_
  rw [abs_mul,abs_of_nonneg (trial_nn hw L x y i c)]
  exact mul_le_of_le_one_right (trial_nn hw _ _ _ _ _) (hf y hy)

lemma no_trial (hx : x ∈ Ω G L) (hc : c ∉ L i) (w : Finset V → ℝ) (f : (V → ℕ) → ℝ) :
    evaluate G L w f x i c = f x := by
  have he : kempeFlip G x i c ∉ Ω G L := by
    intro h
    have h' := ((mem_Ω_iff ..).mp h).1 i
    rw [kempeFlip_self] at h'
    exact hc h'
  rw [trial_apply f hx]
  simp [accept,he]

lemma allowed_trial (hw : Rule G w a p) (hx : x ∈ Ω G L) (hc : c ∈ avail G L x i)
    (f : (V → ℕ) → ℝ) :
    evaluate G L w f x i c = (1-p) * f x + p * f (recolor x i c) := by
  rw [trial_apply f hx,single_flip hx hc]
  by_cases he : c = x i
  · subst c; rw [recolor_self]; ring
  · have hf : kempeFlip G x i c ∈ Ω G L := by rw [single_flip hx hc]; exact recolor_mem_Ω hx hc
    simp [accept,he,hf,single_cluster hx hc,hw.singleton]

def bad (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℕ) (i : V) :=
  ((G.neighborFinset i).image x) ∪ ((G.neighborFinset i).image y)

omit [DecidableEq V] in
lemma bad_count (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℕ) (i : V) :
    (bad G x y i).card ≤ 2 * G.maxDegree := by
  have hm : (G.neighborFinset i).card ≤ G.maxDegree := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree i
  rw [two_mul]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hm) (card_image_le.trans hm))

def Close (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (f : (V → ℕ) → ℝ) (u v : ℝ) : Prop :=
  ∀ x ∈ Ω G L, ∀ y ∈ Ω G L, (∀ j ∉ s, x j = y j) → f x - f y ≤ u * ham x y + v

omit [DecidableEq V] in
lemma dis_le (x y : V → ℕ) (i : V) : dis x y i ≤ ham x y :=
  single_le_sum (fun i _ => dis_nonneg x y i) (mem_univ i)

lemma trial_bound {s : Finset V} {u v : ℝ} {f : (V → ℕ) → ℝ}
    (hw : Rule G w a p) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : ∀ x ∈ Ω G L, |f x| ≤ 1) (h : Close G L s f u v)
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (he : ∀ j ∉ s, x j = y j) (i : V) (c : ℕ) :
    evaluate G L w f x i c - evaluate G L w f y i c ≤
      u * ham x y + v - (if c ∈ L i then p*u*dis x y i else 0) +
        if c ∈ bad G x y i then 2 else 0 := by
  have hxy := h _ hx _ hy he
  by_cases hc : c ∈ L i
  · rw [if_pos hc]
    by_cases hb : c ∈ bad G x y i
    · rw [if_pos hb]
      have h₁ := (abs_le.mp (evaluate_bounded hw hx hf i c)).2
      have h₂ := (abs_le.mp (evaluate_bounded hw hy hf i c)).1
      have h₃ : p * (u * dis x y i) ≤ u * dis x y i :=
        mul_le_of_le_one_left (mul_nonneg hu (dis_nonneg ..)) hw.one
      linarith only [h₁,h₂,h₃,hv,mul_le_mul_of_nonneg_left (dis_le x y i) hu]
    rw [if_neg hb,add_zero]
    have h₁ : c ∈ avail G L x i := mem_filter.mpr ⟨hc,fun j hj e =>
      hb (mem_union_left _ (mem_image.mpr ⟨j,(G.mem_neighborFinset i j).mpr hj,e⟩))⟩
    have h₂ : c ∈ avail G L y i := mem_filter.mpr ⟨hc,fun j hj e =>
      hb (mem_union_right _ (mem_image.mpr ⟨j,(G.mem_neighborFinset i j).mpr hj,e⟩))⟩
    rw [allowed_trial hw hx h₁,allowed_trial hw hy h₂]
    have h' := h _ (recolor_mem_Ω hx h₁) _ (recolor_mem_Ω hy h₂) (by
      intro j hj
      by_cases e : j = i
      · simp [recolor,e]
      · simp [recolor,e,he j hj])
    rw [ham_change,if_pos rfl,add_zero] at h'
    linarith only [mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hw.one),
      mul_le_mul_of_nonneg_left h' (hw.pos.le.trans hw.first)]
  · rw [if_neg hc,sub_zero,no_trial hx hc,no_trial hy hc]
    exact hxy.trans (le_add_of_nonneg_right (by split <;> norm_num))

end Rising.Serial
end
end


/-! ## Coupling -/
section
/-! # A coupling bound on the long lists -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Endpoint
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {w : Finset V → ℝ}
  {q : ℕ} {x y : V → ℕ} {i : V} {s : Finset V} {a p M u v : ℝ}
  {f : (V → ℕ) → ℝ}

lemma site_bound (hq : ∀ i, L i ⊆ range q) (hw : Rule G w a p)
    (hl : ∀ i ∈ s, M ≤ (L i).card) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : ∀ x ∈ Ω G L, |f x| ≤ 1) (h : Close G L s f u v)
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (he : ∀ j ∉ s, x j = y j) (i : V) :
    (∑ c ∈ range q, (evaluate G L w f x i c - evaluate G L w f y i c)) ≤
      q * (u * ham x y + v) - (a*M*u)*dis x y i + 4*G.maxDegree := by
  refine (sum_le_sum (fun c _ => trial_bound hw hu hv hf h hx hy he i c)).trans ?_
  have eq : (range q).filter (fun c => c ∈ L i) = L i := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (hq i)]
  have bad' : (((range q).filter fun c => c ∈ bad G x y i).card:ℝ) ≤ 2*G.maxDegree := by
    have hb : (range q).filter (fun c => c ∈ bad G x y i) ⊆ bad G x y i :=
      fun _ hc => (mem_filter.mp hc).2
    exact_mod_cast (card_le_card hb).trans (bad_count G x y i)
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,eq]
  simp only [sum_const,nsmul_eq_mul,card_range]
  have hsave : (a*M*u)*dis x y i ≤ ((L i).card:ℝ) * (p*u*dis x y i) := by
    by_cases hi : i ∈ s
    · have hm : a*M ≤ p*((L i).card:ℝ) :=
        (mul_le_mul_of_nonneg_left (hl i hi) hw.pos.le).trans
          (mul_le_mul_of_nonneg_right hw.first (Nat.cast_nonneg _))
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hu)
        (dis_nonneg x y i)]
    · simp [dis,he i hi]
  linarith only [hsave,bad']

variable [Nonempty V]

lemma close_step (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q) (hw : Rule G w a p)
    (hl : ∀ i ∈ s, M ≤ (L i).card) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : ∀ x ∈ Ω G L, |f x| ≤ 1) (h : Close G L s f u v) :
    Close G L s (markovApply (Ω G L) (kernel G L q w) f)
      ((1 - a*M / ((Fintype.card V:ℝ)*q)) * u) (v + 4*G.maxDegree / (q:ℝ)) := by
  intro x hx y hy he
  rw [kernel_apply,kernel_apply,← sub_div,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have ht := sum_le_sum (s := univ) (fun i _ => site_bound hq hw hl hu hv hf h hx hy he i)
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans_eq ?_
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum univ (dis x y) (a*M*u)]
  simp only [sum_const,card_univ,nsmul_eq_mul,ham]
  field_simp
  ring

lemma close_iterate (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q) (hw : Rule G w a p)
    (hM : 0 < M) (hMq : M ≤ q) (hl : ∀ i ∈ s, M ≤ (L i).card)
    (hf : ∀ x ∈ Ω G L, |f x| ≤ 1) (t : ℕ) :
    let T := Ω G L
    let K := kernel G L q w
    Close G L s (markovApply T (markovPow T K t) f)
      ((1 - a*M / ((Fintype.card V:ℝ)*q)) ^ t * 2) (t * (4*G.maxDegree / (q:ℝ))) := by
  intro T K
  have rev := reversible hq hq' hw
  have hN : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hr : 0 ≤ 1 - a*M / ((Fintype.card V:ℝ)*q) := by
    rw [sub_nonneg,div_le_one (by positivity)]
    exact (mul_le_of_le_one_left hM.le (hw.first.trans hw.one)).trans
      (hMq.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hN))
  have rng (k : ℕ) (x) (hx : x ∈ T) : |markovApply T (markovPow T K k) f x| ≤ 1 := by
    induction k generalizing x with
    | zero => rw [markovApply_zero _ _ hx]; exact hf x hx
    | succ k ih => rw [markovApply_succ]; exact rev.range ih hx
  induction t with
  | zero =>
    intro x hx y hy _
    rw [markovApply_zero _ _ hx,markovApply_zero _ _ hy]
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero]
    by_cases he : x = y
    · subst y; simp [ham_self]
    · linarith only [(abs_le.mp (hf _ hx)).2,(abs_le.mp (hf _ hy)).1,ham_one he]
  | succ t ih =>
    rw [markovApply_succ,pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul]
    exact close_step hq hq' hw hl (by positivity) (by positivity) (rng t) ih

theorem smooth (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q) (hw : Rule G w a p)
    (hM : 0 < M) (hMq : M ≤ q) (hl : ∀ i ∈ s, M ≤ (L i).card)
    (hf : ∀ x ∈ Ω G L, |f x| ≤ 1) (t : ℕ) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (he : ∀ j ∉ s, x j = y j) :
    let T := Ω G L
    let K := kernel G L q w
    markovApply T (markovPow T K t) f x - markovApply T (markovPow T K t) f y ≤
      2 * Fintype.card V * Real.exp (-(a*M/((Fintype.card V:ℝ)*q) * t)) +
        t * (4*G.maxDegree / (q:ℝ)) := by
  intro T K
  have h := close_iterate hq hq' hw hM hMq hl hf t x hx y hy he
  have hN : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  let r := a*M / ((Fintype.card V:ℝ)*q)
  have hr : 0 ≤ 1-r := by
    rw [sub_nonneg,div_le_one (by positivity)]
    exact (mul_le_of_le_one_left hM.le (hw.first.trans hw.one)).trans
      (hMq.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hN))
  have hpow : (1-r)^t ≤ Real.exp (-(r * t)) := by
    rw [show -(r*t) = (t:ℝ)*(-r) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hr (by linarith only [Real.add_one_le_exp (-r)]) _
  refine h.trans (add_le_add_left ?_ _)
  calc
    _ ≤ (Real.exp (-(r*t)) * 2) * (Fintype.card V:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpow (by norm_num))
        (ham_le x y) (ham_nonneg x y) (by positivity)
    _ = _ := by unfold r; ring

end Rising.Serial
end


/-! ## Evolution -/
section
/-! # From entropy decay to a bound for a warm start -/

open Finset ColoringFiveQuarters Endpoint Optimal
noncomputable section
namespace Rising.Rev
variable {X : Type*} [DecidableEq X] {T U : Finset X} {P : X → X → ℝ}
  {f g : X → ℝ} {r : ℝ} {x : X}

def run (T : Finset X) (P : X → X → ℝ) (t : ℕ) (f : X → ℝ) : X → ℝ :=
  markovApply T (markovPow T P t) f

lemma run_zero (P : X → X → ℝ) (hx : x ∈ T) (f : X → ℝ) :
    run T P 0 f x = f x := markovApply_zero _ _ hx _

lemma run_succ (T : Finset X) (P : X → X → ℝ) (t : ℕ) (f : X → ℝ) :
    run T P (t+1) f = markovApply T P (run T P t f) := markovApply_succ _ _ _ _

lemma run_add (P : X → X → ℝ) (t u : ℕ) (f : X → ℝ) (hx : x ∈ T) :
    run T P (t+u) f x = run T P t (run T P u f) x := by
  induction t generalizing x with
  | zero => rw [Nat.zero_add,run_zero P hx]
  | succ t ih =>
    rw [Nat.succ_add,run_succ,run_succ T P t]
    exact sum_congr rfl fun y hy => congrArg (P x y * ·) (ih hy)

lemma run_range (h : Rev T P) (t : ℕ) (hf : ∀ y ∈ T, |f y| ≤ 1) (x) (hx : x ∈ T) :
    |run T P t f x| ≤ 1 := by
  induction t generalizing x with
  | zero => rw [run_zero P hx]; exact hf _ hx
  | succ t ih => rw [run_succ]; exact h.range ih hx

omit [DecidableEq X] in
lemma transfer (h : Rev T P) (g f : X → ℝ) :
    finE T (fun y => g y * markovApply T P f y) =
    finE T (fun y => markovApply T P g y * f y) := by
  unfold finE markovApply
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [h.symm j hj i hi]
  ring

def Decays (T : Finset X) (P : X → X → ℝ) (r : ℝ) : Prop :=
  ∀ g : X → ℝ, (∀ x ∈ T, 0 ≤ g x) →
    ent T (markovApply T P g) ≤ (1-r) * ent T g

theorem warm (h : Rev T P) (hT : T.Nonempty) (hd : Decays T P r)
    (hg : ∀ y ∈ T, 0 ≤ g y) (hm : finE T g = 1) (hf : ∀ y ∈ T, |f y| ≤ 1) (t : ℕ) :
    finE T (fun y => g y * run T P t f y) - finE T f ≤
      2 * Real.sqrt (Real.exp (-(r*t)) * ent T g) := by
  induction t generalizing g with
  | zero =>
    rw [← finE_sub,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,one_mul]
    refine (finE_mono T (g := fun y => |g y-1|) ?_).trans ?_
    · intro y hy
      rw [run_zero P hy,← sub_one_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf _ hy)
    · have he := half_l1_sq_le_ent hT hg hm
      have hs := Real.sqrt_le_sqrt he
      rw [Real.sqrt_sq_eq_abs] at hs
      linarith only [(le_abs_self _).trans hs]
  | succ t ih =>
    rw [run_succ,h.transfer]
    refine (ih (fun y hy => h.step_nn hg hy) ((h.stationary g).trans hm)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
    have he := (hd _ hg).trans (mul_le_mul_of_nonneg_right
      (show 1-r ≤ Real.exp (-r) by linarith only [Real.add_one_le_exp (-r)]) (ent_nonneg hg))
    rw [Nat.cast_succ,show -(r*(t+1)) = -(r*t) + -r by ring,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

end Rising.Rev
end
end


/-! ## Warm -/
section
/-! # Smoothing on a subset and convergence in total variation -/

open Finset ColoringFiveQuarters Endpoint Optimal
noncomputable section
namespace Rising.Rev
variable {X : Type*} [DecidableEq X] {T U : Finset X} {P : X → X → ℝ}
  {r δ : ℝ} {x : X}

def density (T U : Finset X) (y : X) := if y ∈ U then (T.card:ℝ)/U.card else 0

lemma density_nn (T U : Finset X) (y : X) : 0 ≤ density T U y := by
  unfold density
  split <;> positivity

lemma density_mean (hU : U.Nonempty) (hs : U ⊆ T) :
    finE T (density T U) = 1 := by
  have hu : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hU
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (hU.mono hs)
  unfold finE density
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
  field_simp

lemma density_ent (hU : U.Nonempty) (hs : U ⊆ T) :
    ent T (density T U) = Real.log ((T.card:ℝ)/U.card) := by
  have hs' : (fun y => phi (density T U y)) =
      fun y => Real.log ((T.card:ℝ)/U.card) * density T U y := by
    funext y
    by_cases hy : y ∈ U <;> simp [phi,density,hy,mul_comm]
  rw [ent,hs',finE_smul,density_mean hU hs]
  simp [phi]

theorem smooth_tv (h : Rev T P) (hx : x ∈ T) (hd : Decays T P r)
    (hU : U.Nonempty) (hs : U ⊆ T) (hδ : 0 ≤ δ) (N : ℕ)
    (hclose : ∀ f : X → ℝ, (∀ y ∈ T, |f y| ≤ 1) → ∀ y ∈ U,
      run T P N f x - run T P N f y ≤ δ)
    (hsmall : Real.exp (-(r*N)) * Real.log ((T.card:ℝ)/U.card) ≤ (δ/2)^2) :
    tvDist T (markovPow T P N x) ≤ δ := by
  obtain ⟨f,hf,htv⟩ := tv_test T (markovPow T P N x)
  have hm := density_mean hU hs
  have he := h.warm ⟨x,hx⟩ hd (g := density T U) (fun y _ => density_nn T U y)
    hm (f := f) (fun y _ => hf y) N
  rw [density_ent hU hs] at he
  have hb := Real.sqrt_le_iff.mpr ⟨by positivity, hsmall⟩
  let F := run T P N f
  have hc : F x - δ ≤ finE T (fun y => density T U y * F y) := by
    have heq : F x - δ = finE T (fun y => (F x - δ) * density T U y) := by
      rw [finE_smul,hm,mul_one]
    rw [heq]
    apply finE_mono
    intro y _
    by_cases hy : y ∈ U
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (density_nn T U y)
      exact sub_le_comm.mp (hclose f (fun y _ => hf y) y hy)
    · simp [density,hy]
  change 2 * tvDist T (markovPow T P N x) = F x - finE T f at htv
  change finE T (fun y => density T U y * F y) - _ ≤ _ at he
  linarith only [hc,he,hb,htv]

theorem point_tv (h : Rev T P) (hx : x ∈ T) (hd : Decays T P r) (hδ : 0 ≤ δ)
    (N : ℕ) (hsmall : Real.exp (-(r*N)) * Real.log T.card ≤ (δ/2)^2) :
    tvDist T (markovPow T P N x) ≤ δ := by
  apply h.smooth_tv hx hd (singleton_nonempty x) (singleton_subset_iff.mpr hx) hδ
  · intro f _ y hy
    simpa [mem_singleton.mp hy] using hδ
  · simpa using hsmall

end Rising.Rev
end
end


/-! ## PinRatio -/
section
/-! # The cost of randomizing the long lists -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x : V → ℕ} {B : ℝ} {S : ℕ}

lemma pin_many (hx : x ∈ Ω G L) (s : Finset V) :
    (∏ i ∈ s, ((L i).card - G.degree i)) ≤ (pinned G L s x).card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩
  | @insert i s hi ih =>
    let U := pinned G L s x
    let A : (V → ℕ) → Finset ℕ := fun y => avail G L y i
    rw [prod_insert hi]
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    have hc : ((L i).card - G.degree i) * U.card ≤ (U.sigma A).card := by
      rw [card_sigma,Nat.mul_comm]
      have hh := sum_le_sum (s := U) (fun y _ => availCard_ge_sub_degree G L y i)
      simp only [sum_const,smul_eq_mul] at hh
      exact hh
    refine hc.trans (card_le_card_of_injOn (fun z : Σ _ : (V → ℕ), ℕ => recolor z.1 i z.2) ?_ ?_)
    · rintro ⟨y,c⟩ hy
      obtain ⟨hy,hc'⟩ := mem_sigma.mp hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨recolor_mem_Ω hy hc',fun j hj => ?_⟩
      simp only [mem_insert,not_or] at hj
      simpa [recolor,hj.1] using he j hj.2
    · rintro ⟨y,c⟩ hy ⟨z,d⟩ hz he
      have ey := (mem_filter.mp (mem_sigma.mp hy).1).2 i hi
      have ez := (mem_filter.mp (mem_sigma.mp hz).1).2 i hi
      change recolor y i c = recolor z i d at he
      have ec : c = d := by simpa [recolor] using congrFun he i
      have eyz : y = z := by
        funext j
        by_cases hj : j = i
        · subst j; exact ey.trans ez.symm
        · simpa [recolor,hj] using congrFun he j
      rw [eyz,ec]

noncomputable def long (L : V → Finset ℕ) (B : ℝ) := univ.filter fun i => B ≤ (L i).card

lemma pin_ratio (hx : x ∈ Ω G L) (hL : ∀ i, G.degree i + S ≤ (L i).card) (hS : 0 < S)
    (hb : (Fintype.card V:ℝ) ≤ B) :
    ((Ω G L).card:ℝ) / (pinned G L (long L B) x).card ≤ B ^ Fintype.card V := by
  have hu : 0 < ((pinned G L (long L B) x).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (pinned G L (long L B) x).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩)
  have hb0 := (Nat.cast_nonneg _).trans hb
  have hc : (Ω G L).card ≤ (Fintype.piFinset L).card :=
    card_le_card fun y hy => Fintype.mem_piFinset.mpr ((mem_Ω_iff ..).mp hy).1
  rw [Fintype.card_piFinset] at hc
  have hp := (Nat.cast_le (α := ℝ)).mpr (pin_many hx (long L B))
  have ht := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_prod] at ht hp
  rw [div_le_iff₀ hu]
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity)))
  rw [long,prod_filter,← card_univ,← prod_const,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro i _
  split
  · have hd : (G.degree i:ℝ) + 1 ≤ B := le_trans (by exact_mod_cast G.degree_lt_card_verts i) hb
    have hs : 1 ≤ (((L i).card - G.degree i : ℕ) : ℝ) := by
      have := hL i
      exact_mod_cast (show 1 ≤ (L i).card - G.degree i by omega)
    rw [Nat.cast_sub ((Nat.le_add_right _ _).trans (hL i))] at hs ⊢
    nlinarith only [hd,hs,mul_nonneg (Nat.cast_nonneg (α := ℝ) (G.degree i)) (sub_nonneg.mpr hs),
      mul_le_mul_of_nonneg_right hd (zero_le_one.trans hs)]
  · rename_i hl
    simpa using le_of_not_ge hl

end Rising.Serial
end


/-! ## Scale -/
section
/-! # A palette cutoff which disappears from the final bound -/

open Real
noncomputable section
namespace Rising.Scale
variable {n δ a : ℝ}

def size (n δ : ℝ) := 8*n/δ
def height (n δ : ℝ) := log (size n δ)
def cutoff (n δ a : ℝ) := (size n δ)^4/a

structure Data (n δ a : ℝ) : Prop where
  sites : 1 ≤ n
  pos : 0 < δ
  small : δ ≤ 1/2
  rate : 0 < a
  prob : a ≤ 1

namespace Data

lemma large (h : Data n δ a) : 8*n ≤ size n δ := by
  have hp := h.pos
  have hn := h.sites
  rw [size,le_div_iff₀ hp]
  exact mul_le_of_le_one_right (by linarith only [hn]) (by linarith only [h.small])

lemma npos (h : Data n δ a) : 0 < n := zero_lt_one.trans_le h.sites

lemma nle (h : Data n δ a) : n ≤ size n δ :=
  (show n ≤ 8*n by linarith only [h.sites]).trans h.large

lemma one (h : Data n δ a) : 1 ≤ size n δ := h.sites.trans h.nle

lemma xpos (h : Data n δ a) : 0 < size n δ := zero_lt_one.trans_le h.one

lemma high (h : Data n δ a) : 1 ≤ height n δ := by
  have hx : exp 1 ≤ size n δ := by linarith only [h.sites,h.large,Real.exp_one_lt_d9]
  simpa [height] using log_le_log (exp_pos 1) hx

lemma hpos (h : Data n δ a) : 0 < height n δ := zero_lt_one.trans_le h.high

lemma log_bound (h : Data n δ a) : height n δ ≤ 4 * log (n/δ) := by
  have hp := h.pos
  have hn := h.npos
  have ht : (2:ℝ) ≤ n/δ := (le_div_iff₀ hp).mpr (by linarith only [h.small,h.sites])
  have hl := log_le_log (by norm_num) ht
  rw [height,size,show 8*n/δ = 2^3 * (n/δ) by ring, log_mul (by norm_num) (by positivity),log_pow]
  norm_num
  linarith only [hl]

lemma cut (h : Data n δ a) : n ≤ cutoff n δ a := by
  refine h.nle.trans ?_
  rw [cutoff,le_div_iff₀ h.rate]
  exact (mul_le_of_le_one_right h.xpos.le h.prob).trans (le_self_pow₀ h.one (by decide))

lemma log_cut (h : Data n δ a) : log (cutoff n δ a) ≤ (4+1/a) * height n δ := by
  have hx := h.xpos
  have ha := h.rate
  rw [cutoff,div_eq_mul_inv,log_mul (by positivity) (by positivity),log_pow,add_mul,one_div]
  rw [Nat.cast_ofNat]
  exact add_le_add le_rfl ((log_le_self (show 0 ≤ a⁻¹ by positivity)).trans
    (le_mul_of_one_le_right (by positivity) h.high))

lemma tail (h : Data n δ a) :
    (n * log (cutoff n δ a)) / cutoff n δ a ≤ (δ/2)^2 := by
  have hx := h.xpos
  have ha := h.rate
  have hn := h.npos
  have hp := h.pos
  have h1 : log (cutoff n δ a) ≤ 5 * size n δ / a := by
    calc
      _ ≤ (4+1/a)*height n δ := h.log_cut
      _ ≤ (5/a)*size n δ :=
        mul_le_mul (by field_simp; linarith only [h.prob])
          (log_le_self hx.le) h.hpos.le (by positivity)
      _ = _ := by ring
  have hc := hn.trans_le h.cut
  calc
    _ ≤ (size n δ * (5 * size n δ / a)) / cutoff n δ a :=
      div_le_div_of_nonneg_right (mul_le_mul h.nle h1
        (log_nonneg (h.sites.trans h.cut)) hx.le) hc.le
    _ = 5/(size n δ)^2 := by unfold cutoff; field_simp
    _ ≤ _ := by
      unfold size
      field_simp
      nlinarith only [h.sites,sq_nonneg (n-1)]

lemma entropy_time (h : Data n δ a) {x r : ℝ} {k : ℕ} (hp : 0 < x)
    (hx : x ≤ (cutoff n δ a) ^ (k : ℕ)) (hk : (k:ℝ) = n)
    (hr : (4+1/a)*height n δ ≤ r) :
    exp (-r) * log x ≤ (δ/2)^2 := by
  have hc := h.npos.trans_le h.cut
  have he : exp (-r) ≤ (cutoff n δ a)⁻¹ := by
    rw [exp_neg]
    exact (inv_le_inv₀ (exp_pos _) hc).mpr ((Real.log_le_iff_le_exp hc).mp (h.log_cut.trans hr))
  have hl := log_le_log hp hx
  rw [log_pow,hk] at hl
  calc
    _ ≤ exp (-r) * (n * log (cutoff n δ a)) := mul_le_mul_of_nonneg_left hl (exp_pos _).le
    _ ≤ (cutoff n δ a)⁻¹ * (n * log (cutoff n δ a)) :=
      mul_le_mul_of_nonneg_right he (mul_nonneg h.npos.le (log_nonneg (h.sites.trans h.cut)))
    _ ≤ _ := by rw [← div_eq_inv_mul]; exact h.tail

end Data
end Rising.Scale
end
end


/-! ## Clock -/
section
/-! # Two estimates for the same number of steps -/

open Real
noncomputable section
namespace Rising.Scale
variable {n δ a q S M c D : ℝ} {N : ℕ}

def factor (c a : ℝ) := 4 * (2/a + (4+1/a)/c)
def burn (n q M δ a : ℝ) : ℕ := ⌈n*q/(a*M) * height n δ⌉₊

lemma factor_pos (hc : 0 < c) (ha : 0 < a) : 0 < factor c a := by
  unfold factor
  positivity

namespace Data

lemma budget (h : Data n δ a) (hc : 0 < c) (hq : 0 < q) (hs : 0 < S)
    (hN : factor c a * n * (q/S) * log (n/δ) ≤ N) :
    2/a * (n*q/S) * height n δ ≤ N ∧
    (4+1/a)*height n δ ≤ c*S/(n*q)*N := by
  have hn := h.npos
  have hh := h.hpos
  have ha := h.rate
  have htime : 2/a * (n*q/S) * height n δ + (4+1/a)*height n δ * (n*q)/(c*S) ≤ N := by
    calc
      _ = ((2/a + (4+1/a)/c) * (n*q/S)) * height n δ := by field_simp
      _ ≤ ((2/a + (4+1/a)/c) * (n*q/S)) * (4 * log (n/δ)) :=
        mul_le_mul_of_nonneg_left h.log_bound (by positivity)
      _ ≤ N := by convert hN using 1; unfold factor; ring
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans htime, ?_⟩
  have he := (le_add_of_nonneg_left (by positivity)).trans htime
  rw [div_le_iff₀ (by positivity)] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [he]

lemma burn_le (h : Data n δ a) (hM : 0 < M) (hmq : M ≤ q) :
    (burn n q M δ a:ℝ) ≤ 2 * (n*q/(a*M)) * height n δ := by
  have hn := h.npos
  have hh := h.hpos
  have ha := h.rate
  have hq := hM.trans_le hmq
  have ht : 1 ≤ n*q/(a*M) := by
    rw [one_le_div (by positivity)]
    exact (mul_le_of_le_one_left hM.le h.prob).trans
      (hmq.trans (le_mul_of_one_le_left hq.le h.sites))
  have ht' := one_le_mul_of_one_le_of_one_le ht h.high
  unfold burn
  linarith only [ht',Nat.ceil_lt_add_one (show 0 ≤ n*q/(a*M) * height n δ by positivity)]

lemma burn_fits (h : Data n δ a) (hs : 0 < S) (hsm : S ≤ M) (hmq : M ≤ q)
    (hN : 2/a * (n*q/S) * height n δ ≤ N) : burn n q M δ a ≤ N := by
  have hM := hs.trans_le hsm
  have hq := hM.trans_le hmq
  have hn := h.npos
  have hh := h.hpos
  have ha := h.rate
  have he := div_le_div_of_nonneg_left (show 0 ≤ n*q by positivity)
    (mul_pos ha hs) (mul_le_mul_of_nonneg_left hsm ha.le)
  have hb : (burn n q M δ a:ℝ) ≤ N := by
    refine (h.burn_le hM hmq).trans (le_trans ?_ hN)
    rw [show 2/a * (n*q/S) = 2*(n*q/(a*S)) by field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hh.le
  exact_mod_cast hb

lemma cut_lower (h : Data n δ a) :
    16*n^2*height n δ/(a*δ) ≤ cutoff n δ a := by
  have hn := h.npos
  have hp := h.pos
  have ha := h.rate
  have hx := h.xpos
  have hn' := h.nle
  have ht := log_le_self hx.le
  have hx' : 2 ≤ size n δ := by linarith only [h.large,h.sites]
  calc
    _ = 2*n*height n δ*size n δ/a := by unfold size; field_simp; ring
    _ ≤ size n δ * size n δ * size n δ * size n δ/a := by
      apply div_le_div_of_nonneg_right _ ha.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hx' hn' hn.le hx.le) ht h.hpos.le (by positivity)) hx.le
    _ = _ := by unfold cutoff; ring

lemma burn_error (h : Data n δ a) (hm : cutoff n δ a ≤ M) (hmq : M ≤ q)
    (hd : D ≤ n) :
    2*n*exp (-(a*M/(n*q)*(burn n q M δ a:ℝ))) +
      (burn n q M δ a:ℝ) * (4*D/q) ≤ δ := by
  have hn := h.npos
  have hp := h.pos
  have ha := h.rate
  have hM := hn.trans_le (h.cut.trans hm)
  have hq := hM.trans_le hmq
  have he : exp (-(a*M/(n*q)*(burn n q M δ a:ℝ))) ≤ (size n δ)⁻¹ := by
    rw [exp_neg,inv_le_inv₀ (exp_pos _) h.xpos,← log_le_iff_le_exp h.xpos]
    change height n δ ≤ _
    calc
      _ = a*M/(n*q) * (n*q/(a*M)*height n δ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hb : (burn n q M δ a:ℝ) * (4*D/q) ≤ δ/2 := by
    calc
      _ ≤ 2*(n*q/(a*M))*height n δ * (4*n/q) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hq.le)
          (Nat.cast_nonneg (burn n q M δ a)) |>.trans
          (mul_le_mul_of_nonneg_right (h.burn_le hM hmq) (by positivity))
      _ = 8*n^2*height n δ/(a*M) := by field_simp; ring
      _ ≤ δ/2 := by
        have hl := h.cut_lower.trans hm
        rw [div_le_iff₀ (by positivity)] at hl
        rw [div_le_iff₀ (by positivity)]
        linarith only [hl]
  have he' : 2*n*(size n δ)⁻¹ = δ/4 := by unfold size; field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*n by positivity),he',hb,hp]

end Data
end Rising.Scale
end
end


/-! ## SerialMixing -/
section
/-! # Serial flip dynamics, from every starting coloring -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Rising.Rev Rising.Scale
noncomputable section
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {w : Finset V → ℝ}
  {q S N : ℕ} {x : V → ℕ} {a p κ δ : ℝ}

def cost (κ a : ℝ) := factor (speed κ a) a

lemma cost_pos (hk : 0 < κ) (ha : 0 < a) : 0 < cost κ a :=
  factor_pos (speed_pos hk ha) ha

lemma close_long (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) (hS : 0 < S)
    (hw : Rule G w a p) (hx : x ∈ Ω G L)
    (h : Data (Fintype.card V) δ a)
    (hN : 2/a * ((Fintype.card V:ℝ)*q/S) * height (Fintype.card V) δ ≤ N)
    (f : (V → ℕ) → ℝ) (hf : ∀ y ∈ Ω G L, |f y| ≤ 1) :
    let U := long L (Scale.cutoff (Fintype.card V) δ a)
    let T := Ω G L
    let K := kernel G L q w
    ∀ y ∈ pinned G L U x, run T K N f x - run T K N f y ≤ δ := by
  intro U T K y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  let n := (Fintype.card V:ℝ)
  let B := Scale.cutoff n δ a
  by_cases hqB : B ≤ q
  · let M := max (S:ℝ) B
    have hs : 0 < (S:ℝ) := by exact_mod_cast hS
    have hsm : (S:ℝ) ≤ M := le_max_left _ _
    have hmq : M ≤ q := max_le (by exact_mod_cast surplus_le hq hL) hqB
    have hm : B ≤ M := le_max_right _ _
    let t := burn n q M δ a
    have ht : t ≤ N := h.burn_fits hs hsm hmq hN
    have hl : ∀ i ∈ U, M ≤ (L i).card := fun i hi => max_le
      (by exact_mod_cast (Nat.le_add_left S _).trans (hL i)) (mem_filter.mp hi).2
    have hd : (G.maxDegree:ℝ) ≤ n := by unfold n; exact_mod_cast G.maxDegree_lt_card_verts.le
    have hf' := (reversible hq hq' hw).run_range (N-t) hf
    have hc := smooth hq hq' hw (hs.trans_le hsm) hmq hl hf' t hx hy (fun j hj => (he j hj).symm)
    have htime : N = t + (N-t) := (Nat.add_sub_of_le ht).symm
    rw [htime,run_add K t _ f hx,run_add K t _ f hy]
    exact hc.trans (h.burn_error hm hmq hd)
  · have ex : y = x := by
      funext i
      exact he i (fun hi => hqB ((mem_filter.mp hi).2.trans
        (by exact_mod_cast (card_le_card (hq i)).trans_eq (card_range q))))
    rw [ex,sub_self]
    exact h.pos.le

set_option maxHeartbeats 600000 in
theorem mixing (hq : ∀ i, L i ⊆ range q)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) (hS : 0 < S)
    (hk : 0 < κ) (hk1 : κ < 1) (hD : (G.maxDegree:ℝ)/S ≤ 1/κ-1)
    (hw : Rule G w a p) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hN : cost κ a * Fintype.card V * ((q:ℝ)/S) * Real.log (Fintype.card V/δ) ≤ N)
    (hx : x ∈ Ω G L) :
    tvDist (Ω G L) (markovPow (Ω G L) (kernel G L q w) N x) ≤ δ := by
  have hq' := hS.trans_le (surplus_le hq hL)
  have h : Data (Fintype.card V) δ a :=
    ⟨by exact_mod_cast Fintype.card_pos (α := V),hδ,hδ',hw.pos,hw.first.trans hw.one⟩
  obtain ⟨h₀,h₁⟩ := h.budget (speed_pos hk hw.pos) (by exact_mod_cast hq' : 0 < (q:ℝ))
    (by exact_mod_cast hS : 0 < (S:ℝ)) hN
  let U := pinned G L (long L (Scale.cutoff (Fintype.card V) δ a)) x
  have hu : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩
  have hp : 0 < ((Ω G L).card:ℝ)/U.card := div_pos
    (by exact_mod_cast card_pos.mpr (show (Ω G L).Nonempty from ⟨x,hx⟩))
    (by exact_mod_cast card_pos.mpr hu)
  exact (reversible hq hq' hw).smooth_tv hx
    (entropy_drop hq hq' hL hS hk hk1 hD hw ⟨x,hx⟩) hu (filter_subset _ _) hδ.le N
    (close_long hq hq' hL hS hw hx h h₀)
    (h.entropy_time hp (pin_ratio hx hL hS h.cut) rfl h₁)

end Rising.Serial
end
end


/-! ## Rules -/
section
/-! # Tree, flip and truncated versions of the serial proposal -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {w : Finset V → ℝ} {a p : ℝ}

def truncate (w : Finset V → ℝ) (U : Finset V) := if U.card ≤ 2 then w U else 0
def flip (P : ℕ → ℝ) (U : Finset V) := P U.card

open scoped Classical in
def tree (G : SimpleGraph V) (U : Finset V) :=
  if (G.induce (↑U : Set V)).IsTree then (1/2:ℝ) else 0

omit [Fintype V] [DecidableRel G.Adj] in
lemma Rule.truncate (hw : Rule G w a p) : Rule G (truncate w) a p where
  pos := hw.pos
  first := hw.first
  one := hw.one
  bounds U := by unfold Serial.truncate; split; exact hw.bounds U; norm_num
  singleton i := by simp [Serial.truncate,hw.singleton]
  pair i j hij := by simpa [Serial.truncate,hij.ne] using hw.pair i j hij

omit [Fintype V] [DecidableRel G.Adj] in
theorem flip_rule (G : SimpleGraph V) {P : ℕ → ℝ} (hP : ∀ k, 0 ≤ P k ∧ P k ≤ 1)
    (ha : 0 < a) (h1 : a ≤ P 1) (h2 : a ≤ P 2) : Rule G (flip P) a (P 1) where
  pos := ha
  first := h1
  one := (hP 1).2
  bounds U := hP _
  singleton i := by simp [flip]
  pair i j hij := by simpa [flip,hij.ne] using h2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma singleton_tree (G : SimpleGraph V) (i : V) :
    (G.induce (↑({i} : Finset V) : Set V)).IsTree := by
  rw [coe_singleton]
  exact SimpleGraph.IsTree.of_subsingleton

theorem tree_rule (G : SimpleGraph V) [DecidableRel G.Adj] : Rule G (tree G) (1/2) (1/2) where
  pos := by norm_num
  first := le_rfl
  one := by norm_num
  bounds U := by unfold tree; split <;> norm_num
  singleton i := by rw [tree,if_pos (singleton_tree G i)]
  pair i j hij := by
    have ht := SpareOne.tree_insert_leaf (singleton_tree G j) (v := i) (by simpa using hij.ne)
      (mem_singleton_self _) hij (fun _ hk _ => mem_singleton.mp hk)
    rw [tree,if_pos ht]

end Rising.Serial
end
end


/-! ## SerialTheorem -/
section
/-! # The four serial kernels with one uniform constant -/

open Finset ColoringFiveQuarters
namespace Rising

theorem serial_chains (r α : ℝ) (hr : 1 ≤ r) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (q S : ℕ),
      (∀ i, L i ⊆ range q) → (∀ i, G.degree i + S ≤ (L i).card) → 0 < S →
      1 + (G.maxDegree:ℝ)/S ≤ r →
      ∀ P : ℕ → ℝ, (∀ k, 0 ≤ P k ∧ P k ≤ 1) → α ≤ P 1 → α ≤ P 2 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ N : ℕ,
      C * Fintype.card V * ((q:ℝ)/S) * Real.log (Fintype.card V/δ) ≤ N →
      ∀ x ∈ Ω G L, ∀ w : Finset V → ℝ,
      w = Serial.tree G ∨ w = Serial.truncate (Serial.tree G) ∨
      w = Serial.flip P ∨ w = Serial.truncate (Serial.flip P) →
      tvDist (Ω G L) (markovPow (Ω G L) (Serial.kernel G L q w) N x) ≤ δ := by
  let κ := 1/(r+1)
  let a := min α (1/2)
  have hk : 0 < κ := by unfold κ; positivity
  have hk1 : κ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ha : 0 < a := lt_min hα (by norm_num)
  refine ⟨Serial.cost κ a,Serial.cost_pos hk ha,?_⟩
  intro V _ _ _ G _ L q S hq hl hs hd P hp h₁ h₂ δ hδ hδ' N hN x hx w hw
  have hD : (G.maxDegree:ℝ)/S ≤ 1/κ-1 := by
    simp only [κ, one_div, inv_inv, add_sub_cancel_right]
    linarith only [hd]
  have ht : Serial.Rule G (Serial.tree G) a (1/2) := by
    let h := Serial.tree_rule G
    exact ⟨ha,min_le_right _ _,h.one,h.bounds,h.singleton,
      fun i j hij => (min_le_right _ _).trans (h.pair i j hij)⟩
  have hf := Serial.flip_rule G hp ha ((min_le_left _ _).trans h₁) ((min_le_left _ _).trans h₂)
  have hh : ∃ p, Serial.Rule G w a p := by
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨_,ht⟩
    · exact ⟨_,ht.truncate⟩
    · exact ⟨_,hf⟩
    · exact ⟨_,hf.truncate⟩
  obtain ⟨_,hw⟩ := hh
  exact Serial.mixing hq hl hs hk hk1 hD hw hδ hδ' hN hx

end Rising
end


/-! ## TreeMove -/
section
/-! # A tree proposal changes exactly one legal tree -/

open Finset ColoringFiveQuarters Endpoint.Pinning
namespace Rising.Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ} {i : V} {q : ℕ}

omit [DecidableRel G.Adj] in
lemma change_colors (hne : x ≠ y) (he : kempeFlip G x i (y i) = y) :
    (changed univ x y = kempeCluster G x i (y i)) ∧
      ∀ j ∈ kempeCluster G x i (y i),
        (x j = x i ∧ y j = y i) ∨ (x j = y i ∧ y j = x i) := by
  have hi : x i ≠ y i := by
    intro e
    rw [← e,kempeFlip_eq_self_of_eq] at he
    exact hne he
  have hc (j) (hj : j ∈ kempeCluster G x i (y i)) :
      (x j = x i ∧ y j = y i) ∨ (x j = y i ∧ y j = x i) := by
    have hf := (congrFun he j).symm
    rw [kempeFlip,if_pos hj] at hf
    rcases kempeCluster_color G x i (y i) hj with h | h
    · exact Or.inl ⟨h,by simpa [h] using hf⟩
    · exact Or.inr ⟨h,by simpa [h,hi.symm] using hf⟩
  refine ⟨?_,hc⟩
  ext j
  simp only [changed,mem_filter,mem_univ,true_and]
  constructor
  · intro hj
    by_contra hn
    have hf := congrFun he j
    rw [kempeFlip,if_neg hn] at hf
    exact hj hf
  · intro hj
    rcases hc j hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact h₁.symm ▸ h₂.symm ▸ hi
    · exact h₁.symm ▸ h₂.symm ▸ hi.symm

omit [DecidableRel G.Adj] in
lemma tree_of_move (hne : x ≠ y) (he : kempeFlip G x i (y i) = y)
    (ht : (G.induce (↑(kempeCluster G x i (y i)) : Set V)).IsTree) :
    TreeFlip G univ x y := by
  obtain ⟨hc,hu⟩ := change_colors hne he
  rw [TreeFlip,hc]
  refine ⟨ht,fun j hj k hk => ?_⟩
  rcases hu j hj with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;>
    rcases hu k hk with ⟨e₃,e₄⟩ | ⟨e₃,e₄⟩ <;> simp [e₁,e₂,e₃,e₄]

open scoped Classical in
lemma tree_trial (hq : ∀ i, L i ⊆ range q) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (hne : x ≠ y) (i : V) :
    (∑ c ∈ range q, trial G L (tree G) x i c y) =
      if i ∈ changed univ x y then
        (if TreeFlip G univ x y then (1/2:ℝ)/(changed univ x y).card else 0)
      else 0 := by
  rw [picked hq hy hne]
  by_cases hi : x i = y i
  · have h : kempeFlip G x i (y i) ≠ y := by
      rw [← hi,kempeFlip_eq_self_of_eq]
      exact hne
    rw [if_neg h,if_neg (show i ∉ changed univ x y by simp [changed,hi])]
  rw [if_pos (show i ∈ changed univ x y from mem_filter.mpr ⟨mem_univ _,hi⟩)]
  by_cases ht : TreeFlip G univ x y
  · rw [if_pos ht,if_pos (SpareOne.treeFlip_kempe hx hy ht hi),
      SpareOne.treeFlip_cluster hx hy ht hi,tree,if_pos ht.1]
  rw [if_neg ht]
  split
  · rename_i he
    rw [tree,if_neg (fun h => ht (tree_of_move hne he h)),zero_div]
  · rfl

end Rising.Serial
end


/-! ## TreeKernel -/
section
/-! # Agreement with the lazy tree kernel used in the counting algorithm -/

open Finset ColoringFiveQuarters Endpoint.Pinning
namespace Rising

lemma tv_congr {X : Type*} [DecidableEq X] {T : Finset X} {K P : X → X → ℝ}
    (he : ∀ x ∈ T, ∀ y ∈ T, K x y = P x y) (t : ℕ) {x : X} (hx : x ∈ T) :
    tvDist T (markovPow T K t x) = tvDist T (markovPow T P t x) := by
  have hc (y) (hy : y ∈ T) : markovPow T K t x y = markovPow T P t x y := by
    induction t generalizing x with
    | zero => simp [markovPow]
    | succ t ih =>
      rw [markovPow,markovPow]
      exact sum_congr rfl fun z hz => by rw [he x hx z hz,ih hz]
  unfold tvDist
  congr 1
  exact sum_congr rfl fun y hy => by rw [hc y hy]

namespace Serial
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ} {q : ℕ}

lemma tree_off (hq : ∀ i, L i ⊆ range q) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (hne : x ≠ y) :
    kernel G L q (tree G) x y = SpareOne.kernel G L q x y := by
  unfold kernel
  simp_rw [tree_trial hq hx hy hne]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  by_cases ht : TreeFlip G univ x y
  · have hn : (changed univ x y).Nonempty := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hp : 0 < ((changed univ x y).card:ℝ) := by exact_mod_cast card_pos.mpr hn
    rw [if_pos ht,SpareOne.kernel_of_treeFlip G L q ht]
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  · simp [ht,SpareOne.kernel,SpareOne.proposal,hne]

variable [Nonempty V]

theorem tree_kernel (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (x) (hx : x ∈ Ω G L) (y) (hy : y ∈ Ω G L) :
    kernel G L q (tree G) x y = SpareOne.kernel G L q x y := by
  by_cases hn : x = y
  · subst y
    have h := (reversible hq hq' (tree_rule G)).row x hx
    have h' := (SpareOne.kernel_isRevPSD G L q hq hq').row_sum x hx
    have he : ∑ y ∈ (Ω G L).erase x, kernel G L q (tree G) x y =
        ∑ y ∈ (Ω G L).erase x, SpareOne.kernel G L q x y :=
      sum_congr rfl fun y hy => tree_off hq hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    rw [← sum_erase_add _ _ hx,he] at h
    rw [← sum_erase_add _ _ hx] at h'
    exact add_left_cancel (h.trans h'.symm)
  · exact tree_off hq hx hy hn

theorem tree_mixing {S N : ℕ} {κ δ : ℝ} (hq : ∀ i, L i ⊆ range q)
    (hL : ∀ i, G.degree i + S ≤ (L i).card) (hS : 0 < S)
    (hk : 0 < κ) (hk1 : κ < 1) (hD : (G.maxDegree:ℝ)/S ≤ 1/κ-1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hN : cost κ (1/2) * Fintype.card V * ((q:ℝ)/S) * Real.log (Fintype.card V/δ) ≤ N)
    (hx : x ∈ Ω G L) :
    tvDist (Ω G L) (markovPow (Ω G L) (SpareOne.kernel G L q) N x) ≤ δ := by
  rw [← tv_congr (tree_kernel hq (hS.trans_le (surplus_le hq hL))) N hx]
  exact mixing hq hL hS hk hk1 hD (tree_rule G) hδ hδ' hN hx

end Serial
end Rising
end


/-! ## Loose -/
section
/-! # Trading an exchange for single-site updates near a second spare -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Nearby
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {B : Finset V} {q m d : ℕ}

lemma small_single (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hB : B.card ≤ m) (hc : Root.Joined G B) (hk : k ∈ B) (hl : G.degree k + 2 ≤ (L k).card)
    (hf : ∀ x ∈ Ω G L, 0 ≤ f x) (hσ : σ ∈ Ω G L) :
    Pays (pinned G L B σ) B f (fun i => loss (Ω G L) (siteView i) f) (fun _ => baseCost q m) := by
  have hp (i : V) (x) (hx : x ∈ pinned G L B σ) :=
    loss_nn (siteView i) hf (mem_filter.mp hx).1
  refine small_by_paths (R := fun _ _ => False)
    (fun i _ => (card_le_card (hq i)).trans_eq (card_range _)) hq' hB hσ
    (fun x hx => hf _ (mem_filter.mp hx).1) (fun i _ => hp i) ?_ ?_
  · intro K hK h x hx y hy
    have he : σ ∈ pinned G L B σ := mem_filter.mpr ⟨hσ,fun _ _ => rfl⟩
    exact Root.loose_paths hL disjoint_compl_right hc hk hl K hK f
      (Root.pin_bound hK he Subset.rfl h) x y (Root.legal_pinned.mpr hx) (Root.legal_pinned.mpr hy)
  · rintro x hx y hy (⟨i,hi,he⟩ | ⟨_,_,_,_,hFalse,_⟩)
    · refine (loss_diff _ hf (mem_filter.mp hx).1 (mem_filter.mp hy).1 (single_view he)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add
        (single_le_sum (fun j _ => hp j x hx) hi)
        (single_le_sum (fun j _ => hp j y hy) hi)) (by norm_num)
    · contradiction

omit [Fintype V] in
lemma exterior {x y : V → ℕ} (hi : i ∈ B) (hj : j ∈ B)
    (he : pairView i j x = pairView i j y) : Split.outside B x = Split.outside B y := by
  funext z
  have hz : z.val ≠ i := fun h => z.property (h ▸ hi)
  have hz' : z.val ≠ j := fun h => z.property (h ▸ hj)
  have H := congrFun (congrArg Prod.fst he) z.val
  simpa [Split.outside,pairView,recolor,hz,hz'] using H

theorem pay_pair (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hB : B.card ≤ m) (hc : Root.Joined G B) (hk : k ∈ B) (hl : G.degree k + 2 ≤ (L k).card)
    (hi : i ∈ B) (hj : j ∈ B) (hf : ∀ x ∈ Ω G L, 0 ≤ f x) :
    lossAt (Ω G L) (pairView i j) f ≤
      baseCost q m * ∑ v ∈ B, lossAt (Ω G L) (siteView v) f := by
  have h₁ := refine_loss (A := Split.outside B) hf Subset.rfl (pairView i j)
    (fun _ _ _ _ he => exterior hi hj he)
  rw [loss_mean] at h₁
  have h₂ := pays_average (T := Ω G L) (a := B) (f := f)
      (J := fun i => loss (Ω G L) (siteView i) f) (D := fun _ => baseCost q m)
      (Split.outside B) (fun x hx => by
        have he : x ∈ pinned G L univ x := mem_filter.mpr ⟨hx,fun _ _ => rfl⟩
        have hh := Split.fiber (subset_univ B) he
        rw [show pinned G L univ x = Ω G L by simp [pinned]] at hh
        rw [hh]
        exact small_single hq hq' hL hB hc hk hl hf hx)
  rw [← mul_sum] at h₂
  simp only [loss_mean] at h₂
  exact h₁.trans h₂

end Rising.Nearby
end
end


/-! ## Neighborhood -/
section
/-! # Bounded neighborhoods are connected and have bounded overlap -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Nearby
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {B : Finset V} {q m d : ℕ}

lemma last_step (h : j ∈ ball G univ i (d+1)) :
    ∃ k ∈ ball G univ i d, j = k ∨ G.Adj k j := by
  simpa only [ball,inter_univ,mem_biUnion,mem_insert,SimpleGraph.mem_neighborFinset] using h

lemma extend (h : j ∈ ball G univ i d) (he : k = j ∨ G.Adj j k) :
    k ∈ ball G univ i (d+1) := by
  rw [ball,inter_univ]
  exact mem_biUnion.mpr ⟨j,h,by simpa using he⟩

lemma shift (h : j ∈ ball G univ i d) (he : k = i ∨ G.Adj k i) :
    j ∈ ball G univ k (d+1) := by
  induction d generalizing j with
  | zero =>
    have hh : j = i := by simpa [ball] using h
    subst j
    exact extend (mem_ball G (mem_univ _) _) (he.imp_left Eq.symm)
  | succ d ih =>
    obtain ⟨u,hu,he'⟩ := last_step h
    exact extend (ih hu) he'

lemma reverse (h : j ∈ ball G univ i d) : i ∈ ball G univ j d := by
  induction d generalizing j with
  | zero => simp [ball] at h ⊢; exact h.symm
  | succ d ih =>
    obtain ⟨u,hu,he⟩ := last_step h
    exact shift (ih hu) (he.imp_right SimpleGraph.Adj.symm)

lemma joined (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d : ℕ) :
    Root.Joined G (ball G univ i d) := by
  rintro A hs ⟨u,hu⟩
  by_contra hc
  have eq (j k) (hj : j ∈ ball G univ i d) (hk : k ∈ ball G univ i d)
      (ha : G.Adj j k) : j ∈ A ↔ k ∈ A := by
    constructor
    · intro h
      by_contra h'
      exact hc ⟨j,h,k,hk,h',ha⟩
    · intro h
      by_contra h'
      exact hc ⟨k,h,j,hj,h',ha.symm⟩
  have same (m : ℕ) (hm : ball G univ i m ⊆ ball G univ i d)
      (j) (hj : j ∈ ball G univ i m) : j ∈ A ↔ i ∈ A := by
    induction m generalizing j with
    | zero => have : j = i := by simpa [ball] using hj
              rw [this]
    | succ m ih =>
      obtain ⟨k,hk,ha⟩ := last_step hj
      have sub := Subset.trans (ball_subset_succ G univ i m) hm
      refine Iff.trans ?_ (ih sub k hk)
      rcases ha with rfl | ha
      · rfl
      · exact eq _ _ (hm hj) (sub hk) ha.symm
  have hi := (same d Subset.rfl u (hs.1 hu)).mp hu
  exact hs.2 fun j hj => (same d Subset.rfl _ hj).mpr hi

lemma overlap {g : V → ℝ} (hg : ∀ i, 0 ≤ g i) (hd : G.maxDegree+1 ≤ q) (d : ℕ) :
    (∑ i, ∑ j ∈ ball G univ i d, g j) ≤ (q:ℝ)^d * ∑ i, g i := by
  have h (i) : (∑ j ∈ ball G univ i d, g j) =
      ∑ j, if j ∈ ball G univ i d then g j else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [h]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg j)
  have sub : univ.filter (fun i => j ∈ ball G univ i d) ⊆ ball G univ j d :=
    fun _ hi => reverse (mem_filter.mp hi).2
  exact_mod_cast (card_le_card sub).trans ((card_ball_le G univ j d).trans (Nat.pow_le_pow_left hd d))

end Rising.Nearby
end
end


/-! ## NearEntropy -/
section
/-! # Entropy tensorization when a second spare is always nearby -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Nearby
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {B : Finset V} {q m d : ℕ}

def HasSpare (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (d : ℕ) : Prop :=
  ∀ i, (L i).card = G.degree i + 1 →
    ∃ k ∈ ball G univ i d, G.degree k + 2 ≤ (L k).card

def payment (q d : ℕ) := (q : ℝ) * baseCost q (q^(d+1)) * (q:ℝ)^(d+1)
def constant (q d : ℕ) := 1 + budget q * (1 + payment q d)

lemma payment_nn (q d : ℕ) : 0 ≤ payment q d := by
  have h := baseCost_nn q (q^(d+1))
  unfold payment
  positivity

lemma constant_one (q d : ℕ) : 1 ≤ constant q d :=
  le_add_of_nonneg_right (mul_nonneg (budget_nn _) (add_nonneg zero_le_one (payment_nn _ _)))

omit [DecidableEq V] in
lemma degree_bound (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) : G.maxDegree + 1 ≤ q := by
  have h : G.maxDegree ≤ q-1 := G.maxDegree_le_of_forall_degree_le _ fun i => by
    have := (hL i).trans ((card_le_card (hq i)).trans_eq (card_range _))
    omega
  omega

lemma pay_edges (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hd : HasSpare G L d)
    (hf : ∀ x ∈ Ω G L, 0 ≤ f x) :
    (∑ i, ∑ j ∈ tightEdges G L univ i, lossAt (Ω G L) (pairView i j) f) ≤
      payment q d * ∑ i, lossAt (Ω G L) (siteView i) f := by
  let e := fun i => lossAt (Ω G L) (siteView i) f
  have he (i) : 0 ≤ e i := lossAt_nn hf _
  have hg := degree_bound hq hq' hL
  let C := baseCost q (q^(d+1))
  have hc : 0 ≤ C := baseCost_nn _ _
  have hb (i : V) : ∑ j ∈ tightEdges G L univ i, lossAt (Ω G L) (pairView i j) f ≤
      (q:ℝ)*C * ∑ j ∈ ball G univ i (d+1), e j := by
    let B := ball G univ i (d+1)
    have hs : B.card ≤ q^(d+1) :=
      (card_ball_le G _ _ _).trans (Nat.pow_le_pow_left hg _)
    have sub : tightEdges G L univ i ⊆ G.neighborFinset i :=
      fun j hj => (G.mem_neighborFinset ..).mpr (mem_filter.mp hj).2.1
    have hq'' : (tightEdges G L univ i).card ≤ q :=
      (card_le_card sub).trans ((G.card_neighborFinset_eq_degree i).le.trans
        ((G.degree_le_maxDegree i).trans ((Nat.le_succ _).trans hg)))
    refine (sum_le_sum (g := fun _ => C * ∑ j ∈ B, e j) ?_).trans ?_
    · intro j hj
      obtain ⟨hij,hi,_⟩ := (mem_filter.mp hj).2
      obtain ⟨k,hk,hl⟩ := hd i hi
      exact pay_pair hq hq' hL hs (joined G i _) (ball_subset_succ G univ i d hk) hl
        (mem_ball G (mem_univ _) _) (extend (mem_ball G (mem_univ _) _) (Or.inr hij)) hf
    rw [sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq'')
      (mul_nonneg hc (sum_nonneg fun j _ => he j))
  refine (sum_le_sum (s := univ) fun i _ => hb i).trans ?_
  rw [← mul_sum,payment,mul_assoc ((q:ℝ)*baseCost q (q^(d+1)))]
  exact mul_le_mul_of_nonneg_left (overlap he hg (d+1)) (mul_nonneg (Nat.cast_nonneg q) hc)

theorem entropy (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hd : HasSpare G L d)
    (hσ : σ ∈ Ω G L) (hf : ∀ x ∈ Ω G L, 0 ≤ f x) :
    ent (Ω G L) f ≤ constant q d * ∑ i, lossAt (Ω G L) (siteView i) f := by
  have he : pinned G L univ σ = Ω G L := by simp [pinned]
  have h := exchange_entropy (s := univ) hq hq' hL hσ (f := f) (by rwa [he])
  rw [he] at h
  have z := pay_edges hq hq' hL hd hf
  have hn : 0 ≤ ∑ i, lossAt (Ω G L) (siteView i) f :=
    sum_nonneg fun _ _ => lossAt_nn hf _
  refine h.trans ?_
  unfold constant
  linarith only [hn,mul_le_mul_of_nonneg_left z (budget_nn q)]

end Rising.Nearby
end
end


/-! ## Rejection -/
section
/-! # Rejection of colors outside the list, or already used by a neighbor -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Nearby
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {B : Finset V} {q m d : ℕ}

open Rising.Rev
variable {x y : V → ℕ}

def next (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (x : V → ℕ) (i : V) (c : ℕ) :=
  if recolor x i c ∈ Ω G L then recolor x i c else x

def proposal (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (q : ℕ)
    (x y : V → ℕ) : ℝ :=
  (∑ i, ∑ c ∈ range q, if next G L x i c = y then (1:ℝ) else 0) / ((Fintype.card V:ℝ)*q)

omit [Fintype V] in
lemma recolor_eq (he : siteView i y = siteView i x) : recolor x i (y i) = y := by
  funext j
  by_cases h : j = i
  · simp [recolor,h]
  · simpa [recolor,siteView,h] using congrFun he.symm j

lemma propose_step (hq : ∀ i, L i ⊆ range q) (hy : y ∈ Ω G L) (i : V) :
    (if siteView i y = siteView i x then (1:ℝ) else 0) ≤
      ∑ c ∈ range q, if next G L x i c = y then (1:ℝ) else 0 := by
  have hn (c) (_ : c ∈ range q) : 0 ≤ if next G L x i c = y then (1:ℝ) else 0 :=
    by split <;> norm_num
  split
  · rename_i he
    have h := single_le_sum hn (hq i (((mem_Ω_iff ..).mp hy).1 i))
    simpa [next,recolor_eq he,hy] using h
  · exact sum_nonneg hn

lemma off (hq : ∀ i, L i ⊆ range q) (hy : y ∈ Ω G L) (hne : x ≠ y) :
    proposal G L q x y = ((overlaps univ siteView x y).card:ℝ) / ((Fintype.card V:ℝ)*q) := by
  unfold proposal overlaps
  congr 1
  have eq : ((univ.filter fun i => siteView i y = siteView i x).card:ℝ) =
      ∑ i, if siteView i y = siteView i x then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [eq]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem _ (hq i (((mem_Ω_iff ..).mp hy).1 i))]
  · have iff : next G L x i (y i) = y ↔ siteView i y = siteView i x := by
      constructor
      · intro h
        unfold next at h
        split at h
        · exact single_view fun j hj => by rw [← h]; simp [recolor,hj]
        · contradiction
      · intro h; simp [next,recolor_eq h,hy]
    simp only [iff]
  · intro c _ h
    apply if_neg
    unfold next
    split
    · intro he
      exact h (by simpa [recolor] using congrFun he i)
    · exact hne

variable [Nonempty V]

lemma proposal_rev (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q) :
    Rev (Ω G L) (proposal G L q) where
  nonneg x _ y _ := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> norm_num) (by positivity)
  row x hx := by
    have hs (i : V) (c : ℕ) : next G L x i c ∈ Ω G L := by
      unfold next
      split
      · assumption
      · exact hx
    unfold proposal
    rw [← sum_div,sum_comm]
    simp_rw [sum_comm (s := Ω G L) (t := range q)]
    simp [hs]
    exact hq'.ne'
  symm x hx y hy := by
    by_cases h : x = y
    · rw [h]
    · rw [off hq hy h,off hq hx (Ne.symm h)]
      simp [overlaps,eq_comm]

end Rising.Nearby
end
end


/-! ## SingleRate -/
section
/-! # The heat bath and the uniform rejection rule have a common rate -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Nearby
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {B : Finset V} {q m d : ℕ}

open Rising.Rev
variable {x y : V → ℕ}

lemma proposal_min (hq : ∀ i, L i ⊆ range q) (hy : y ∈ Ω G L) :
    1 / ((Fintype.card V:ℝ)*q) * (overlaps univ siteView x y).card ≤ proposal G L q x y := by
  unfold proposal
  rw [div_mul_eq_mul_div,one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => propose_step (x := x) hq hy i))
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

lemma bath_min (hq : ∀ i, L i ⊆ range q) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) :
    1 / ((Fintype.card V:ℝ)*q) * (overlaps univ siteView x y).card ≤ heatBathKernel G L x y := by
  have h (i : V) : (if siteView i y = siteView i x then 1/(q:ℝ) else 0) ≤
      siteHeatBathKernel G L i x y := by
    split
    · rename_i he
      have ha : y i ∈ avail G L x i := (recolor_mem_Ω_iff hx _ _).mp (by rw [recolor_eq he]; exact hy)
      rw [siteHeatBathKernel,if_pos ⟨ha,recolor_eq he⟩,pInv]
      apply one_div_le_one_div_of_le
      · exact_mod_cast card_pos.mpr (show (avail G L x i).Nonempty from ⟨_,ha⟩)
      · have sub : avail G L x i ⊆ L i := filter_subset _ _
        exact_mod_cast (card_le_card (sub.trans (hq i))).trans_eq (card_range _)
    · unfold siteHeatBathKernel pInv
      split <;> positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun i _ => h i))
    (Nat.cast_nonneg (Fintype.card V)))
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  unfold overlaps
  exact le_of_eq (by ring)

variable [Nonempty V]
def rate (n q d : ℕ) := 1 / ((n:ℝ)*q*constant q d)

theorem decays (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hd : HasSpare G L d)
    (hσ : σ ∈ Ω G L) {P : (V → ℕ) → (V → ℕ) → ℝ}
    (hP : P = heatBathKernel G L ∨ P = proposal G L q) :
    Rev (Ω G L) P ∧ Decays (Ω G L) P (rate (Fintype.card V) q d) := by
  have hr : Rev (Ω G L) P := by
    rcases hP with rfl | rfl
    · exact Rev.ofPSD heatBath_isRevPSD
    · exact proposal_rev hq hq'
  refine ⟨hr,fun f hf => ?_⟩
  have hm : ∀ x ∈ Ω G L, ∀ y ∈ Ω G L,
      1 / ((Fintype.card V:ℝ)*q) * (overlaps univ siteView x y).card ≤ P x y := by
    intro x hx y hy
    rcases hP with rfl | rfl
    · exact bath_min hq hx hy
    · exact proposal_min hq hy
  have hc := hr.dominate hf univ siteView (by positivity) (k := 1)
    (fun x hx i _ => card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩) hm
  rw [Nat.cast_one,mul_one] at hc
  have hp : 0 < constant q d := zero_lt_one.trans_le (constant_one q d)
  have ht : rate (Fintype.card V) q d * ent (Ω G L) f ≤
      ent (Ω G L) f - ent (Ω G L) (markovApply (Ω G L) P f) := by
    unfold rate
    refine (mul_le_mul_of_nonneg_left (entropy hq hq' hL hd hσ hf) (by positivity)).trans ?_
    rw [← mul_assoc,← div_div,div_mul_cancel₀ _ hp.ne']
    exact hc
  linarith only [ht]

end Rising.Nearby
end
end


/-! ## PointBound -/
section
/-! # Converting a rate into a time for at most q^n states -/

open Finset ColoringFiveQuarters Optimal Rising.Scale
namespace Rising.Rev

theorem point_bound {X : Type*} [DecidableEq X] {T : Finset X} {P : X → X → ℝ}
    {x : X} {n q N : ℕ} {δ R : ℝ} (hP : Rev T P) (hd : Decays T P (1/R))
    (hx : x ∈ T) (hn : 0 < n) (hq : 0 < q) (hc : (T.card:ℝ) ≤ (q:ℝ)^n)
    (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hN : 4 * (4+(q:ℝ)) * R * Real.log (n/δ) ≤ N) :
    tvDist T (markovPow T P N x) ≤ δ := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h : Data n δ (1/q) :=
    ⟨by exact_mod_cast hn,hδ,hδ',by positivity,one_div_le_one_div_of_le zero_lt_one hq' |>.trans
      (by norm_num)⟩
  have hq'' : (q:ℝ) ≤ Scale.cutoff n δ (1/q) := by
    rw [Scale.cutoff,one_div,div_inv_eq_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.one)
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
  refine hP.point_tv hx hd hδ.le N (h.entropy_time ht
    (hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hq'' n)) rfl ?_)
  rw [one_div_one_div,div_mul_eq_mul_div,one_mul,le_div_iff₀ hR]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.log_bound (show 0 ≤ 4+(q:ℝ) by positivity)) hR.le).trans ?_
  refine le_trans (le_of_eq ?_) hN
  ring

end Rising.Rev
end


/-! ## SingleTheorem -/
section
/-! # Single-site mixing from a second spare at bounded graph distance -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Nearby
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {B : Finset V} {q m d : ℕ}

lemma walk_mem (p : G.Walk i j) : j ∈ ball G univ i p.length := by
  induction p with
  | nil => exact mem_ball G (mem_univ _) _
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact shift ih (Or.inr h)

lemma near (hr : G.Reachable i j) (hl : G.dist i j ≤ d) : j ∈ ball G univ i d := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  have h := walk_mem p
  rw [hp] at h
  induction d,hl using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ball_subset_succ G _ _ _ ih

def cost (q d : ℕ) := 4 * (4+(q:ℝ)) * q * constant q d

lemma cost_pos (hq : 0 < q) (d : ℕ) : 0 < cost q d := by
  have : 0 < constant q d := zero_lt_one.trans_le (constant_one _ _)
  unfold cost
  positivity

variable [Nonempty V]

theorem mixing (hq : ∀ i, L i ⊆ range q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hd : ∀ i, (L i).card = G.degree i + 1 →
      ∃ j, G.Reachable i j ∧ G.dist i j ≤ d ∧ G.degree j + 2 ≤ (L j).card)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) {N : ℕ}
    (hN : cost q d * Fintype.card V * Real.log (Fintype.card V/δ) ≤ N)
    (hσ : σ ∈ Ω G L) :
    tvDist (Ω G L) (markovPow (Ω G L) (heatBathKernel G L) N σ) ≤ δ ∧
    tvDist (Ω G L) (markovPow (Ω G L) (proposal G L q) N σ) ≤ δ := by
  have hq' : 0 < q := Serial.surplus_le hq hL
  have hs : HasSpare G L d := by
    intro i hi
    obtain ⟨j,hr,hl,hj⟩ := hd i hi
    exact ⟨j,near hr hl,hj⟩
  have hc : ((Ω G L).card:ℝ) ≤ (q:ℝ)^Fintype.card V := by
    rw [← show pinned G L univ σ = Ω G L by simp [pinned]]
    exact pin_size (fun i _ => (card_le_card (hq i)).trans_eq (card_range _)) hq' card_univ.le
  have hp : 0 < constant q d := zero_lt_one.trans_le (constant_one _ _)
  have ha (P) (hP : P = heatBathKernel G L ∨ P = proposal G L q) :
      tvDist (Ω G L) (markovPow (Ω G L) P N σ) ≤ δ := by
    obtain ⟨hr,he⟩ := decays hq hq' hL hs hσ hP
    apply hr.point_bound he hσ Fintype.card_pos hq' hc (by positivity) hδ hδ'
    refine le_trans (le_of_eq ?_) hN
    unfold cost
    ring
  exact ⟨ha _ (Or.inl rfl),ha _ (Or.inr rfl)⟩

end Rising.Nearby
end
end


/-! ## Thin -/
section
/-! # Independent thinning of a finite set -/

open Finset
noncomputable section
namespace Rising.Thin
variable {V : Type*} {t u : ℝ} {W A B : Finset V} {i : V} {f g : Finset V → ℝ}

def mean (t : ℝ) (W : Finset V) (f : Finset V → ℝ) :=
  ∑ A ∈ W.powerset, t^A.card * (1-t)^(W.card - A.card) * f A

lemma empty (t : ℝ) (f : Finset V → ℝ) : mean t ∅ f = f ∅ := by simp [mean]

lemma mono (ht : 0 ≤ t) (hu : t ≤ 1) (h : ∀ A ⊆ W, f A ≤ g A) : mean t W f ≤ mean t W g :=
  sum_le_sum fun _ hA => mul_le_mul_of_nonneg_left (h _ (mem_powerset.mp hA))
    (mul_nonneg (pow_nonneg ht _) (pow_nonneg (sub_nonneg.mpr hu) _))

lemma cong (t : ℝ) (h : ∀ A ⊆ W, f A = g A) : mean t W f = mean t W g :=
  sum_congr rfl fun _ hA => congrArg (_ * ·) (h _ (mem_powerset.mp hA))

lemma nonneg (ht : 0 ≤ t) (hu : t ≤ 1) (h : ∀ A ⊆ W, 0 ≤ f A) : 0 ≤ mean t W f :=
  sum_nonneg fun _ hA => mul_nonneg
    (mul_nonneg (pow_nonneg ht _) (pow_nonneg (sub_nonneg.mpr hu) _)) (h _ (mem_powerset.mp hA))

lemma add (t : ℝ) (W : Finset V) (f g : Finset V → ℝ) :
    mean t W (fun A => f A + g A) = mean t W f + mean t W g := by
  simp only [mean,mul_add,sum_add_distrib]

lemma sub (t : ℝ) (W : Finset V) (f g : Finset V → ℝ) :
    mean t W (fun A => f A - g A) = mean t W f - mean t W g := by
  simp only [mean,mul_sub,sum_sub_distrib]

lemma smul (t : ℝ) (W : Finset V) (u : ℝ) (f : Finset V → ℝ) :
    mean t W (fun A => u * f A) = u * mean t W f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 

lemma sums {I : Type*} (t : ℝ) (W : Finset V) (S : Finset I) (f : I → Finset V → ℝ) :
    mean t W (fun A => ∑ i ∈ S, f i A) = ∑ i ∈ S, mean t W (f i) := by
  unfold mean
  simp_rw [mul_sum]
  rw [sum_comm]

variable [DecidableEq V]

lemma split (hi : i ∉ W) (t : ℝ) (f : Finset V → ℝ) :
    mean t (insert i W) f = (1-t) * mean t W f + t * mean t W (fun A => f (insert i A)) := by
  unfold mean
  rw [sum_powerset_insert hi,mul_sum,mul_sum,card_insert_of_notMem hi]
  congr 1
  · apply sum_congr rfl
    intro A hA
    have ha := card_le_card (mem_powerset.mp hA)
    rw [show W.card + 1 - A.card = (W.card - A.card)+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro A hA
    have ha := fun h => hi (mem_powerset.mp hA h)
    rw [card_insert_of_notMem ha,pow_succ,Nat.add_sub_add_right]
    ring

lemma one (W : Finset V) (f : Finset V → ℝ) : mean 1 W f = f W := by
  induction W using Finset.induction_on generalizing f with
  | empty => exact empty _ _
  | @insert i W hi ih => rw [split hi,ih,ih]; ring

lemma const (t : ℝ) (W : Finset V) (a : ℝ) : mean t W (fun _ => a) = a := by
  induction W using Finset.induction_on with
  | empty => exact empty _ _
  | @insert i W hi ih => rw [split hi,ih]; ring

end Rising.Thin
end
end


/-! ## Derivative -/
section
/-! # An exact derivative formula for the entropy of a random restriction -/

open Finset
noncomputable section
namespace Rising.Thin
variable {V : Type*} {t u : ℝ} {W A B : Finset V} {i : V} {f g : Finset V → ℝ}

variable [DecidableEq V]

def drift (f : Finset V → ℝ) (A : Finset V) := ∑ i ∈ A, (f A - f (A.erase i))

lemma drift_insert (hi : i ∉ A) (f : Finset V → ℝ) :
    drift f (insert i A) = f (insert i A) - f A + drift (fun B => f (insert i B)) A := by
  rw [drift,sum_insert hi,erase_insert hi,drift]
  congr 1
  exact sum_congr rfl fun j hj => by rw [erase_insert_of_ne (show i ≠ j from fun he => hi (he ▸ hj))]

lemma mean_drift (hi : i ∉ W) (t : ℝ) (f : Finset V → ℝ) :
    mean t (insert i W) (drift f) = (1-t)*mean t W (drift f) +
      t * (mean t W (fun A => f (insert i A)) - mean t W f +
        mean t W (drift fun A => f (insert i A))) := by
  rw [split hi,← sub,← add]
  congr 2
  exact cong t fun A hA => drift_insert (fun h => hi (hA h)) f

theorem derivative (ht : 0 < t) (W : Finset V) (f : Finset V → ℝ) :
    HasDerivAt (fun u => mean u W f) (mean t W (drift f) / t) t := by
  induction W using Finset.induction_on generalizing f with
  | empty =>
    simp only [empty,drift,sum_empty,zero_div]
    exact hasDerivAt_const _ _
  | @insert i W hi ih =>
    have eq : (fun u => mean u (insert i W) f) =
        fun u => (1-u)*mean u W f + u*mean u W (fun A => f (insert i A)) :=
      funext fun _ => split hi _ _
    rw [eq,mean_drift hi]
    have h := (((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id' t)).fun_mul
      (ih f)).fun_add ((hasDerivAt_id' t).fun_mul (ih (fun A => f (insert i A))))
    convert h using 1 <;> try rfl
    field_simp
    ring

lemma ratio (ht : 0 < t) (W : Finset V) (f : Finset V → ℝ) (m : ℕ) :
    HasDerivAt (fun u => mean u W f / u^(m+1))
      ((mean t W (drift f) - (m+1:ℝ) * mean t W f) / t^(m+2)) t := by
  have hd : HasDerivAt (fun u : ℝ => u^(m+1)) ((m+1:ℝ) * t^m) t := by
    simpa using! (hasDerivAt_id' t).pow (m+1)
  convert (derivative ht W f).fun_div hd (by positivity) using 1 <;> try rfl
  rw [pow_succ, pow_succ]
  field_simp

theorem lower (ht : 0 < t) (hu : t ≤ 1) {m : ℕ}
    (h : ∀ A ⊆ W, drift f A ≤ (m+1:ℝ) * f A) :
    t^(m+1) * f W ≤ mean t W f := by
  let F := fun u => mean u W f / u^(m+1)
  have hc : ContinuousOn F (Set.Icc t 1) := fun u hU =>
    (ratio (ht.trans_le hU.1) W f m).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ F (interior (Set.Icc t 1)) := fun u hU =>
    (ratio (ht.trans_le (interior_subset hU).1) W f m).differentiableAt.differentiableWithinAt
  have hm : AntitoneOn F (Set.Icc t 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc hd
    intro u hU
    obtain ⟨hl,hr⟩ := interior_subset hU
    have hp := ht.trans_le hl
    unfold F
    rw [(ratio hp W f m).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [sub_nonpos,← smul]
    exact mono hp.le hr h
  have he := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  simp only [F,one,one_pow,div_one] at he
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp he

end Rising.Thin
end
end


/-! ## Restriction -/
section
/-! # Entropy left after a random partial assignment -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Parallel
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ x y : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {U A B : Finset V} {q m d : ℕ} {t : ℝ}

def residual (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (f : (V → ℕ) → ℝ) (U : Finset V) :=
  finE (Ω G L) fun x => ent (pinned G L U x) f

lemma exterior_fiber (hx : x ∈ Ω G L) (U : Finset V) :
    (Ω G L).filter (fun y => Split.outside U y = Split.outside U x) = pinned G L U x := by
  have h := Split.fiber (subset_univ U)
    (show x ∈ pinned G L univ x from mem_filter.mpr ⟨hx,fun _ _ => rfl⟩)
  rw [show pinned G L univ x = Ω G L by simp [pinned]] at h
  exact h

lemma residual_eq (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (f : (V → ℕ) → ℝ) (U : Finset V) :
    residual G L f U = lossAt (Ω G L) (Split.outside U) f := by
  rw [lossAt,total_entropy]
  exact finE_congr _ fun x hx => by rw [exterior_fiber hx]

lemma full (hT : (Ω G L).Nonempty) (f : (V → ℕ) → ℝ) :
    residual G L f univ = ent (Ω G L) f := by
  have hp (x) : pinned G L univ x = Ω G L := by simp [pinned]
  simp_rw [residual,hp]
  exact finE_const _ hT _

lemma reveal (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (f : (V → ℕ) → ℝ) (U : Finset V) (i : V) :
    residual G L f U - residual G L f (U.erase i) =
      finE (Ω G L) (fun x => ent (pinned G L U x) (given (pinned G L U x) (fun y => y i) f)) := by
  unfold residual
  rw [← finE_given (Ω G L) (Split.outside U) (fun x => ent (pinned G L (U.erase i) x) f),
    ← finE_sub]
  apply finE_congr
  intro x hx
  rw [given,exterior_fiber hx]
  let T := pinned G L U x
  have he := total_entropy T (fun y => y i) f
  have he' : finE T (fun y => ent (pinned G L (U.erase i) y) f) =
      ent T f - ent T (given T (fun y => y i) f) := by
    rw [he]
    exact finE_congr _ fun y hy => by rw [pinned_erase hy]
  rw [he',sub_sub_cancel]

def exponent (q : ℕ) := 32*q^2

lemma drift_bound (hq : ∀ i, L i ⊆ range q) (hq' : 2 ≤ q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hf : ∀ x ∈ Ω G L, 0 ≤ f x) (U : Finset V) :
    Thin.drift (residual G L f) U ≤ ((exponent q:ℝ)+1) * residual G L f U := by
  have hq₀ : 0 < q := by omega
  have hk : 0 < 1/(q:ℝ) := by positivity
  have hk1 : 1/(q:ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hq')
  have hD : (G.maxDegree:ℝ) ≤ 1/(1/q)-1 := by
    rw [one_div_one_div,le_sub_iff_add_le]
    exact_mod_cast Nearby.degree_bound hq hq₀ hL
  unfold Thin.drift
  simp_rw [reveal]
  rw [← finE_sum,residual,← finE_smul]
  refine finE_mono _ fun x hx => ?_
  let T := pinned G L U x
  have hf' : ∀ y ∈ T, 0 ≤ f y := fun y hy => hf _ (mem_filter.mp hy).1
  have hp := Projection.uniform hq hL hx hk hk1 hD U f hf'
  rw [← mul_sum] at hp
  have hscale : (1/(q:ℝ))^2/32 = 1/(exponent q:ℝ) := by
    unfold exponent
    push_cast
    field_simp
  rw [hscale,one_div,inv_mul_le_iff₀ (by unfold exponent; positivity)] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (ent_nonneg hf'))

theorem restriction (hq : ∀ i, L i ⊆ range q) (hq' : 2 ≤ q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hT : (Ω G L).Nonempty)
    (hf : ∀ x ∈ Ω G L, 0 ≤ f x) (ht : 0 < t) (hu : t ≤ 1) :
    t^(exponent q+1) * ent (Ω G L) f ≤ Thin.mean t univ (residual G L f) := by
  rw [← full hT f]
  exact Thin.lower ht hu fun U _ => drift_bound hq hq' hL hf U

end Rising.Parallel
end
end


/-! ## Cluster -/
section
/-! # Components as least sets closed under retained edges -/

open Finset
noncomputable section
namespace Rising.Cluster
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {U A B W : Finset V} {i j k : V} {g : Finset V → ℝ} {t : ℝ}

def Closed (G : SimpleGraph V) (U A : Finset V) : Prop :=
  ∀ i ∈ A, ∀ j ∈ U, G.Adj i j → j ∈ A

open scoped Classical in
def part (G : SimpleGraph V) (U : Finset V) (i : V) :=
  U.filter fun j => i ∈ U ∧ ∀ A, Closed G U A → i ∈ A → j ∈ A

lemma mem : j ∈ part G U i ↔ j ∈ U ∧ i ∈ U ∧ ∀ A, Closed G U A → i ∈ A → j ∈ A :=
  by classical exact mem_filter

lemma sub (G : SimpleGraph V) (U : Finset V) (i : V) : part G U i ⊆ U :=
  fun _ h => (mem.mp h).1

lemma self (G : SimpleGraph V) (hi : i ∈ U) : i ∈ part G U i :=
  mem.mpr ⟨hi,hi,fun _ _ h => h⟩

lemma absent (G : SimpleGraph V) (hi : i ∉ U) : part G U i = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ h => hi (mem.mp h).2.1

lemma least (hc : Closed G U A) (hi : i ∈ A) : part G U i ⊆ A :=
  fun _ h => (mem.mp h).2.2 _ hc hi

lemma closed (G : SimpleGraph V) (U : Finset V) (i : V) : Closed G U (part G U i) := by
  intro j hj k hk he
  obtain ⟨_,hi,h⟩ := mem.mp hj
  exact mem.mpr ⟨hk, hi, fun A hA h' => hA j (h A hA h') k hk he⟩

lemma outside (h : Closed G U B) : Closed G U (U \ B) := by
  intro i hi j hj he
  refine mem_sdiff.mpr ⟨hj, fun e => (mem_sdiff.mp hi).2 ?_⟩
  exact h j e i (mem_sdiff.mp hi).1 he.symm

lemma separated (h : Closed G U B) : ∀ i ∈ B, ∀ j ∈ U \ B, ¬ G.Adj i j :=
  fun i hi j hj he => (mem_sdiff.mp hj).2 (h i hi j (mem_sdiff.mp hj).1 he)

lemma inside (h : Closed G U B) (hs : B ⊆ U) (hi : i ∈ B) : part G B i = part G U i := by
  have he : Closed G U (part G B i) := fun j hj k hk he =>
    closed G B i _ hj _ (h _ (sub G B i hj) _ hk he) he
  exact Subset.antisymm
    (least (A := part G U i) (fun j hj k hk => closed G U i j hj k (hs hk)) (self G (hs hi)))
    (least he (self G hi))

lemma same (hj : j ∈ part G U i) : part G U j = part G U i := by
  have hi : i ∈ part G U j := by
    by_contra hn
    have h := least (outside (closed G U j)) (mem_sdiff.mpr ⟨(mem.mp hj).2.1,hn⟩) hj
    exact (mem_sdiff.mp h).2 (self G (sub G U i hj))
  exact Subset.antisymm (least (closed G U i) hj) (least (closed G U j) hi)

lemma grow (hi : i ∈ A) [Fintype V] [DecidableRel G.Adj] :
    part G (W ∪ A) i ⊆ A ∪ A.biUnion (fun j => (G.neighborFinset j).biUnion (part G W)) := by
  apply least _ (mem_union_left _ hi)
  intro j hj k hk he
  rcases mem_union.mp hk with hk | hk
  · apply mem_union_right
    rcases mem_union.mp hj with hj | hj
    · exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨k,(G.mem_neighborFinset ..).mpr he,self G hk⟩⟩
    · obtain ⟨u,hu,h⟩ := mem_biUnion.mp hj
      obtain ⟨v,hv,hj⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨v,hv,closed G W v _ hj _ hk he⟩⟩
  · exact mem_union_left _ hk

lemma grow_size [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (hi : i ∈ A) :
    ((part G (W ∪ A) i).card:ℝ) ≤
      A.card + ∑ j ∈ A, ∑ k ∈ G.neighborFinset j, ((part G W k).card:ℝ) := by
  have h := (card_le_card (grow (W := W) (G := G) hi)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)) _))
  exact_mod_cast h

end Rising.Cluster
end
end


/-! ## Conditional -/
section
/-! # Conditioning on a fixed set of retained vertices -/

open Finset
noncomputable section
namespace Rising.Cluster
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {U A B W : Finset V} {i j k : V} {g : Finset V → ℝ} {t : ℝ}

open Thin

lemma event (h : A ⊆ W) (t : ℝ) (g : Finset V → ℝ) :
    mean t W (fun U => if A ⊆ U then g U else 0) =
      t^A.card * mean t (W \ A) (fun U => g (U ∪ A)) := by
  induction A using Finset.induction_on generalizing W g with
  | empty => simp
  | @insert i A hi ih =>
    have hiW := h (mem_insert_self i A)
    have hA : A ⊆ W.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun he => hi (he ▸ hj),h (mem_insert_of_mem hj)⟩
    have hsplit := Thin.split (notMem_erase i W) t (fun U => if insert i A ⊆ U then g U else 0)
    rw [insert_erase hiW] at hsplit
    have hz : mean t (W.erase i) (fun U => if insert i A ⊆ U then g U else 0) = 0 := by
      refine Eq.trans ?_ (Thin.const t (W.erase i) 0)
      apply Thin.cong
      intro U hU
      rw [if_neg (show ¬insert i A ⊆ U from fun hh => notMem_erase _ _ (hU (hh (mem_insert_self ..))))]
    have hiff (U : Finset V) : insert i A ⊆ insert i U ↔ A ⊆ U := by
      refine ⟨fun hh j hj => ?_,fun hh => insert_subset_insert i hh⟩
      exact (mem_insert.mp (hh (mem_insert_of_mem hj))).resolve_left (fun e => hi (e ▸ hj))
    rw [hsplit,hz, mul_zero,zero_add]
    simp_rw [hiff]
    rw [ih hA (fun U => g (insert i U)),card_insert_of_notMem hi,pow_succ',mul_assoc]
    have he : W.erase i \ A = W \ insert i A := by ext; simp [and_assoc,and_left_comm]
    simp_rw [he,union_insert]

lemma decreasing (ht : 0 ≤ t) (hu : t ≤ 1) (hi : i ∉ W) (hg : Antitone g) :
    mean t W (fun U => g (insert i U)) ≤ mean t (insert i W) g := by
  have hm := Thin.mono ht hu (W := W) (f := fun U => g (insert i U)) (g := g)
    (fun U _ => hg (subset_insert _ _))
  rw [Thin.split hi]
  linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu)]

end Rising.Cluster
end
end


/-! ## Growth -/
section
/-! # A weighted component-size bound by exposing the root first -/

open Finset
noncomputable section
namespace Rising.Cluster
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {U A B W : Finset V} {i j k : V} {g : Finset V → ℝ} {t : ℝ}

open Thin
variable [Fintype V] [DecidableRel G.Adj]

structure Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : Prop where
  pos : 0 ≤ t
  prob : t ≤ 1
  subcritical : (G.maxDegree:ℝ) * (2*t) ≤ 1

lemma neighbor_sum (h : Sparse G t) (hg : ∀ U, 0 ≤ g U)
    (ih : ∀ k, mean t W (fun U => ((part G U k).card:ℝ)*g U) ≤ 2*t*mean t W g)
    (j : V) : mean t W (fun U => (∑ k ∈ G.neighborFinset j, ((part G U k).card:ℝ))*g U)
      ≤ mean t W g := by
  have hn := Thin.nonneg h.pos h.prob (W := W) (f := g) (fun U _ => hg U)
  simp_rw [sum_mul]
  rw [Thin.sums t W _ (fun k U => ((part G U k).card:ℝ) * g U)]
  refine (sum_le_sum (fun k _ => ih k)).trans ?_
  rw [sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree,← mul_assoc]
  have h₁ := mul_le_mul_of_nonneg_right
    (show (G.degree j:ℝ) ≤ G.maxDegree by exact_mod_cast G.degree_le_maxDegree j)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.pos)
  exact mul_le_of_le_one_left hn (h₁.trans h.subcritical)

lemma roots (h : Sparse G t) (hg : ∀ U, 0 ≤ g U)
    (ih : ∀ k, mean t W (fun U => ((part G U k).card:ℝ)*g U) ≤ 2*t*mean t W g)
    (hi : i ∈ A) :
    mean t W (fun U => ((part G (U ∪ A) i).card:ℝ)*g U) ≤ 2*A.card*mean t W g := by
  refine (Thin.mono h.pos h.prob (fun U _ =>
    mul_le_mul_of_nonneg_right (grow_size G U hi) (hg U))).trans ?_
  simp_rw [add_mul,sum_mul]
  rw [Thin.add,Thin.smul,Thin.sums t W A
    (fun j U => ∑ k ∈ G.neighborFinset j, ((part G U k).card:ℝ) * g U)]
  have he (j) : mean t W (fun U => ∑ k ∈ G.neighborFinset j, ((part G U k).card:ℝ)*g U)
      ≤ mean t W g := by
    simp_rw [← sum_mul]
    exact neighbor_sum h hg ih j
  have hs := sum_le_sum (s := A) (fun j _ => he j)
  rw [sum_const,nsmul_eq_mul] at hs
  linarith only [hs]

theorem weighted_root (h : Sparse G t) (hg : ∀ U, 0 ≤ g U) (hm : Antitone g)
    (W : Finset V) (i : V) :
    mean t W (fun U => ((part G U i).card:ℝ)*g U) ≤ 2*t*mean t W g := by
  induction W using Finset.strongInductionOn generalizing g i with
  | _ W ih =>
    by_cases hi : i ∈ W
    · let F := fun U => g (insert i U)
      have hi' := notMem_erase i W
      have hm' : Antitone F := fun _ _ hsub => hm (insert_subset_insert _ hsub)
      have hg' : ∀ U, 0 ≤ F U := fun _ => hg _
      have hr := roots h hg'
        (fun k => ih _ (erase_ssubset hi) hg' hm' k) (mem_singleton_self i)
      simp only [card_singleton,Nat.cast_one,mul_one,union_singleton] at hr
      have hz : mean t (W.erase i) (fun U => ((part G U i).card:ℝ)*g U) = 0 := by
        refine Eq.trans ?_ (Thin.const t (W.erase i) 0)
        exact Thin.cong _ fun U hu => by simp [absent G (show i ∉ U from fun e => hi' (hu e))]
      have hd := decreasing h.pos h.prob hi' hm
      rw [← insert_erase hi,Thin.split hi',hz,mul_zero,zero_add]
      refine (mul_le_mul_of_nonneg_left hr h.pos).trans ?_
      rw [← mul_assoc,mul_comm t]
      exact mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) h.pos)
    · have hz : mean t W (fun U => ((part G U i).card:ℝ)*g U) = 0 := by
        refine Eq.trans ?_ (Thin.const t W 0)
        exact Thin.cong _ fun U hu => by simp [absent G (show i ∉ U from fun e => hi (hu e))]
      rw [hz]
      exact mul_nonneg (mul_nonneg (by norm_num) h.pos)
        (Thin.nonneg h.pos h.prob (fun U _ => hg U))

theorem short (h : Sparse G t) (hg : ∀ U, 0 ≤ g U) (hm : Antitone g)
    (hi : i ∈ A) (hA : A.card ≤ 2) :
    mean t univ (fun U => if A ⊆ U then ((part G U i).card:ℝ)*g U else 0) ≤
      4 * mean t univ (fun U => if A ⊆ U then g U else 0) := by
  rw [event (subset_univ A),event (subset_univ A),mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.pos _)
  let F := fun U => g (U ∪ A)
  have hm' : Antitone F := fun _ _ hsub => hm (union_subset_union hsub Subset.rfl)
  have hg' : ∀ U, 0 ≤ F U := fun _ => hg _
  refine (roots h hg' (weighted_root h hg' hm' _) hi).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Thin.nonneg h.pos h.prob (fun U _ => hg' U))
  linarith only [show (A.card:ℝ) ≤ 2 by exact_mod_cast hA]

end Rising.Cluster
end
end


/-! ## Marginal -/
section
/-! # Nonnegative decreasing increments for submodular costs -/

open Finset
namespace Rising
variable {I : Type*} [DecidableEq I] {F : Finset I → ℝ}

structure Diminishing (F : Finset I → ℝ) : Prop where
  empty : F ∅ = 0
  mono : Monotone F
  less : ∀ A B : Finset I, A ⊆ B → ∀ i ∉ B,
    F (insert i B) - F B ≤ F (insert i A) - F A

namespace Diminishing

theorem increments (h : Diminishing F) (E : Finset I) :
    ∃ d : I → Finset I → ℝ, (∀ e A, 0 ≤ d e A) ∧
      (∀ e, Antitone (d e)) ∧ ∀ A, F (E ∩ A) = ∑ i ∈ E ∩ A, d i A := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ _ _ _ => le_rfl,fun _ => by simp [h.empty]⟩
  | @insert i E hi ih =>
    obtain ⟨d,h₀,hm,hs⟩ := ih
    let D := fun A => F (insert i (E ∩ A)) - F (E ∩ A)
    let g := fun e => if e = i then D else d e
    refine ⟨g,?_,?_,?_⟩
    · intro e A
      by_cases he : e = i
      · simp only [g,he,if_true,D]
        exact sub_nonneg.mpr (h.mono (subset_insert _ _))
      · simpa only [g,if_neg he] using h₀ e A
    · intro e
      by_cases he : e = i
      · simp only [g,he,if_true]
        exact fun A B hAB => h.less _ _ (inter_subset_inter Subset.rfl hAB) _
          (fun hi' => hi (mem_inter.mp hi').1)
      · simpa only [g,if_neg he] using hm e
    · intro A
      have hx : F (E ∩ A) = ∑ e ∈ E ∩ A, g e A := by
        rw [hs]
        exact sum_congr rfl fun e he => by
          have hn : e ≠ i := fun het => hi (het ▸ (mem_inter.mp he).1)
          simp [g,hn]
      by_cases hA : i ∈ A
      · rw [insert_inter_of_mem hA,sum_insert (fun h' => hi (mem_inter.mp h').1),← hx]
        simp [g,D]
      · rw [insert_inter_of_notMem hA,hx]

theorem parts (h : Diminishing F) [Fintype I] :
    ∃ d : I → Finset I → ℝ, (∀ e A, 0 ≤ d e A) ∧
      (∀ e, Antitone (d e)) ∧ ∀ A, F A = ∑ i ∈ A, d i A := by
  obtain ⟨d,h₀,hm,hs⟩ := h.increments univ
  exact ⟨d,h₀,hm,fun A => by simpa using hs A⟩

theorem sum {J : Type*} (S : Finset J) (g : J → Finset I → ℝ)
    (h : ∀ j ∈ S, Diminishing (g j)) : Diminishing (fun A => ∑ j ∈ S, g j A) where
  empty := sum_eq_zero fun j hj => (h _ hj).empty
  mono _ _ hab := sum_le_sum fun j hj => (h _ hj).mono hab
  less A B hab i hi := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_le_sum fun j hj => (h _ hj).less A B hab i hi

end Diminishing
end Rising
end


/-! ## Atoms -/
section
/-! # Short supports and the cost of their selected increments -/

open Finset
noncomputable section
namespace Rising.Charge
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {U A B W : Finset V} {i j : V} {e : V × V}
  {F : Finset (V × V) → ℝ} {d : V × V → Finset (V × V) → ℝ} {t : ℝ}

def support (e : V × V) : Finset V := {e.1,e.2}

def atoms (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  (U ×ˢ U).filter fun e => e.1 = e.2 ∨ G.Adj e.1 e.2

omit [Fintype V] in
lemma mem : e ∈ atoms G U ↔ e.1 ∈ U ∧ e.2 ∈ U ∧ (e.1 = e.2 ∨ G.Adj e.1 e.2) := by
  simp [atoms,and_assoc]

omit [Fintype V] in
lemma enclosed (he : e ∈ atoms G U) : support e ⊆ U := by
  simp [support,insert_subset_iff,singleton_subset_iff,(mem.mp he).1,(mem.mp he).2.1]

omit [Fintype V] in
lemma mono (G : SimpleGraph V) [DecidableRel G.Adj] (h : A ⊆ B) : atoms G A ⊆ atoms G B :=
  fun _ he => mem.mpr ⟨h (mem.mp he).1,h (mem.mp he).2.1,(mem.mp he).2.2⟩

lemma within (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (atoms G univ).filter (fun e => support e ⊆ U) = atoms G U := by
  ext e
  simp only [mem_filter,mem,mem_univ,true_and,support,insert_subset_iff,singleton_subset_iff]
  tauto

omit [Fintype V] in
lemma split (hc : Cluster.Closed G U A) (ha : A ⊆ U) :
    atoms G U = atoms G A ∪ atoms G (U \ A) := by
  refine Subset.antisymm ?_ (union_subset (mono _ ha) (mono _ sdiff_subset))
  intro e he
  obtain ⟨hi,hj,h⟩ := mem.mp he
  by_cases hi' : e.1 ∈ A
  · exact mem_union_left _ (mem.mpr ⟨hi',h.elim (fun eq => eq ▸ hi') (hc _ hi' _ hj),h⟩)
  · have h₁ := mem_sdiff.mpr ⟨hi,hi'⟩
    exact mem_union_right _ (mem.mpr
      ⟨h₁,h.elim (fun eq => eq ▸ h₁) (Cluster.outside hc _ h₁ _ hj),h⟩)

omit [Fintype V] in
lemma apart (h : Disjoint A B) : Disjoint (atoms G A) (atoms G B) :=
  disjoint_left.mpr fun _ ha hb => disjoint_left.mp h (mem.mp ha).1 (mem.mp hb).1

def weight (G : SimpleGraph V) (U : Finset V) (e : V × V) : ℝ :=
  (Cluster.part G U e.1).card

def work (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V × V → Finset (V × V) → ℝ) (U : Finset V) :=
  ∑ e ∈ atoms G U, weight G U e * d e (atoms G U)

lemma average (h : Cluster.Sparse G t) (hn : ∀ e A, 0 ≤ d e A) (hd : ∀ e, Antitone (d e))
    (hmono : Monotone F) (hf : ∀ A, F A = ∑ e ∈ A, d e A) :
    Thin.mean t univ (work G d) ≤ 4 * F (atoms G univ) := by
  have hw : work G d = fun U => ∑ e ∈ atoms G univ,
      if support e ⊆ U then weight G U e * d e (atoms G U) else 0 := by
    funext U
    rw [← sum_filter,within,work]
  have hu : (fun U => F (atoms G U)) = fun U => ∑ e ∈ atoms G univ,
      if support e ⊆ U then d e (atoms G U) else 0 := by
    funext U
    rw [← sum_filter,within,← hf]
  have hall : Thin.mean t univ (fun U => F (atoms G U)) ≤ F (atoms G univ) := by
    refine le_trans ?_ (Thin.const t (univ : Finset V) (F (atoms G univ))).le
    refine Thin.mono h.pos h.prob fun U hU => ?_
    exact hmono (mono _ hU)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hall (by norm_num))
  rw [hw,hu,Thin.sums t _ _ (fun e U => if support e ⊆ U then weight G U e * d e (atoms G U) else 0),
    Thin.sums t _ _ (fun e U => if support e ⊆ U then d e (atoms G U) else 0),mul_sum]
  apply sum_le_sum
  intro e _
  have hs : (support e).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact Cluster.short h (fun U => hn e (atoms G U)) (fun _ _ hU => hd e (mono G hU))
    (show e.1 ∈ support e by simp [support]) hs

end Rising.Charge
end
end


/-! ## LargeFirst -/
section
/-! # Remove a largest component without sorting the increments -/

open Finset
noncomputable section
namespace Rising.Charge
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {U A B W : Finset V} {i j : V} {e : V × V}
  {F : Finset (V × V) → ℝ} {d : V × V → Finset (V × V) → ℝ} {t : ℝ}

def discount (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V × V → Finset (V × V) → ℝ) (M : ℝ) (U : Finset V) :=
  ∑ e ∈ atoms G U, (M - weight G U e) * d e (atoms G U)

omit [Fintype V] in
lemma balance (hf : ∀ A, F A = ∑ e ∈ A, d e A) (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℝ) (U : Finset V) :
    discount G d M U = M * F (atoms G U) - work G d U := by
  rw [discount,hf,mul_sum,work,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sub_mul .. 

omit [Fintype V] in
lemma remove (hd : ∀ e, Antitone (d e)) (hf : ∀ A, F A = ∑ e ∈ A, d e A)
    (hmax : ∀ j ∈ U, (Cluster.part G U j).card ≤ (Cluster.part G U i).card) :
    let A := Cluster.part G U i
    let B := U \ A
    work G d B + A.card * (F (atoms G U) - F (atoms G B)) ≤ work G d U := by
  intro A B
  have hA := Cluster.closed G U i
  have hB : Cluster.Closed G U B := Cluster.outside hA
  have hb : B ⊆ U := sdiff_subset
  have hz : ∑ e ∈ atoms G A, ((A.card:ℝ) - weight G U e) * d e (atoms G U) = 0 := by
    apply sum_eq_zero
    intro e he
    rw [weight,Cluster.same (show e.1 ∈ Cluster.part G U i from (mem.mp he).1),sub_self,zero_mul]
  have hdisc : discount G d A.card U ≤ discount G d A.card B := by
    unfold discount
    rw [split hA (Cluster.sub G U i),sum_union (apart disjoint_sdiff_self_right)]
    change (∑ e ∈ atoms G A, ((A.card:ℝ) - weight G U e) * d e (atoms G A ∪ atoms G B)) +
      (∑ e ∈ atoms G B, ((A.card:ℝ) - weight G U e) * d e (atoms G A ∪ atoms G B)) ≤ _
    simp_rw [← show atoms G U = atoms G A ∪ atoms G B from split hA (Cluster.sub G U i),hz,zero_add]
    apply sum_le_sum
    intro e he
    have h₁ := (mem.mp he).1
    rw [weight,weight,Cluster.inside hB hb h₁]
    apply mul_le_mul_of_nonneg_left (hd e (mono G hb))
    apply sub_nonneg.mpr
    exact_mod_cast hmax e.1 (hb h₁)
  rw [balance hf,balance hf] at hdisc
  linarith only [hdisc]

variable {C : ℝ} {H : Finset V → ℝ}

def Local (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V → ℝ)
    (F : Finset (V × V) → ℝ) (C : ℝ) : Prop :=
  ∀ U : Finset V, ∀ i ∈ U,
    let A := Cluster.part G U i
    H U - H (U \ A) ≤ C * A.card * (F (atoms G U) - F (atoms G (U \ A)))

omit [Fintype V] in
theorem bound (h₀ : H ∅ = 0) (hC : 0 ≤ C) (h : Local G H F C)
    (hd : ∀ e, Antitone (d e)) (hf : ∀ A, F A = ∑ e ∈ A, d e A) (U : Finset V) :
    H U ≤ C * work G d U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp [work,atoms,h₀]
    obtain ⟨i,hi,hmax⟩ := exists_max_image U (fun i => (Cluster.part G U i).card) hU
    have hs := sdiff_ssubset (Cluster.sub G U i) ⟨i,Cluster.self G hi⟩
    have h₁ := ih _ hs
    have h₂ := h U i hi
    have h₃ := remove hd hf hmax
    dsimp only at h₂ h₃
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hC]

theorem expectation (h₀ : H ∅ = 0) (hC : 0 ≤ C) (h : Local G H F C)
    (hF : Diminishing F) (ht : Cluster.Sparse G t) :
    Thin.mean t univ H ≤ C * (4 * F (atoms G univ)) := by
  obtain ⟨d,hn,hd,hf⟩ := hF.parts
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (average ht hn hd hF.mono hf) hC)
  rw [← Thin.smul]
  exact Thin.mono ht.pos ht.prob (fun U _ => bound h₀ hC h hd hf U)

end Rising.Charge
end
end


/-! ## Gap -/
section
/-! # The Jensen gap of a fair bit -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Bits
variable {X Y I : Type*} {T : Finset X} {f g : X → ℝ} {x y : X} {a b : ℝ}
  {u v : X → X} {τ : I → X → X} {A B : Finset I} {e : I}

def half (a b : ℝ) := (a+b)/2
def gap (a b : ℝ) := half (phi a) (phi b) - phi (half a b)

lemma half_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ half a b := by unfold half; positivity

lemma half_mean (T : Finset X) (f g : X → ℝ) :
    finE T (fun x => half (f x) (g x)) = half (finE T f) (finE T g) := by
  unfold half finE
  rw [← sum_div,sum_add_distrib]
  ring

lemma gap_zero (a : ℝ) : gap a a = 0 := by
  simp [gap,half,show (a+a)/2=a by ring]

lemma gap_decompose (a b : ℝ) :
    2*gap a b = smallDiff a (half a b) + smallDiff b (half a b) := by
  unfold gap smallDiff half
  ring

lemma gap_sqrt (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ 4*gap a b := by
  rcases (half_nn ha hb).eq_or_lt with h | h
  · unfold half at h
    have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    rw [h₁,h₂,gap_zero]
    simp
  · linarith only [gap_decompose a b,smallDiff_sqrt ha h,smallDiff_sqrt hb h,
      sq_nonneg (Real.sqrt a + Real.sqrt b - 2*Real.sqrt (half a b))]

lemma gap_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ gap a b := by
  linarith only [gap_sqrt ha hb,sq_nonneg (Real.sqrt a - Real.sqrt b)]

private lemma one_side (hf : ∀ x ∈ T, 0 ≤ f x) (hg : ∀ x ∈ T, 0 ≤ g x)
    (hs : ∀ x ∈ T, 0 < f x → 0 < g x) :
    (Real.log (finE T f) - Real.log (finE T g)) * finE T f ≤
      finE T (fun x => (Real.log (f x) - Real.log (g x)) * f x) := by
  by_cases hp : ∃ x ∈ T, 0 < f x
  · obtain ⟨y,hy,hy'⟩ := hp
    have h₁ := Dual.mean_pos ⟨y,hy⟩ hf ⟨y,hy,hy'⟩
    have h₂ := Dual.mean_pos ⟨y,hy⟩ hg ⟨y,hy,hs y hy hy'⟩
    have h : finE T (fun x => (Real.log (g x)-Real.log (finE T g))*f x) ≤
        finE T (fun x => (Real.log (f x)-Real.log (finE T f))*f x +
          ((finE T f / finE T g)*g x - f x)) := by
      apply finE_mono
      intro x hx
      rcases (hf x hx).eq_or_lt with hz | ha
      · rw [← hz,mul_zero,mul_zero,zero_add,sub_zero]
        exact mul_nonneg (div_nonneg h₁.le h₂.le) (hg x hx)
      · have hb := hs x hx ha
        have ht := Dual.log_bound h₁ ha (div_pos hb h₂)
        rw [Real.log_div hb.ne' h₂.ne'] at ht
        rwa [show finE T f/finE T g*g x = finE T f*(g x/finE T g) by ring]
    simp_rw [sub_mul,finE_add,finE_sub,finE_smul,div_mul_cancel₀ _ h₂.ne'] at h
    simp_rw [sub_mul,finE_sub]
    linarith only [h]
  · push Not at hp
    have hz (x) (hx : x ∈ T) := le_antisymm (hp x hx) (hf x hx)
    rw [← finE_smul]
    exact finE_mono T fun x hx => by simp [hz x hx]

lemma gap_jensen (hf : ∀ x ∈ T, 0 ≤ f x) (hg : ∀ x ∈ T, 0 ≤ g x) :
    gap (finE T f) (finE T g) ≤ finE T (fun x => gap (f x) (g x)) := by
  let m := fun x => half (f x) (g x)
  have hm (x) (hx : x ∈ T) : 0 ≤ m x := half_nn (hf x hx) (hg x hx)
  have hl := one_side hf hm (fun x hx ha => by unfold m half; linarith only [ha,hg x hx])
  have hr := one_side hg hm (fun x hx hb => by unfold m half; linarith only [hb,hf x hx])
  have eq (a b : ℝ) : gap a b = half ((Real.log a-Real.log (half a b))*a)
      ((Real.log b-Real.log (half a b))*b) := by unfold gap phi half; ring
  simp_rw [eq]
  rw [half_mean,← half_mean]
  change half ((Real.log (finE T f)-Real.log (finE T m))*finE T f)
    ((Real.log (finE T g)-Real.log (finE T m))*finE T g) ≤ _
  exact div_le_div_of_nonneg_right (add_le_add hl hr) (by norm_num)

end Rising.Bits
end
end


/-! ## Bit -/
section
/-! # Reversible involutions and two-point conditional averages -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Bits
variable {X Y I : Type*} {T : Finset X} {f g : X → ℝ} {x y : X} {a b : ℝ}
  {u v : X → X} {τ : I → X → X} {A B : Finset I} {e : I}

structure Bit (T : Finset X) (u : X → X) : Prop where
  into : ∀ x ∈ T, u x ∈ T
  twice : Function.Involutive u

def toss (u : X → X) (f : X → ℝ) (x : X) := half (f x) (f (u x))
def loss (T : Finset X) (u : X → X) (f : X → ℝ) :=
  finE T fun x => gap (f x) (f (u x))

lemma map_mean {U : Finset X} (hu : ∀ x ∈ T, u x ∈ U) (hv : ∀ x ∈ U, u x ∈ T)
    (h : Function.Involutive u) (f : X → ℝ) :
    finE T (fun x => f (u x)) = finE U f := by
  have hc : T.card = U.card := card_bij' (fun x _ => u x) (fun x _ => u x)
    hu hv (fun x _ => h x) (fun x _ => h x)
  unfold finE
  rw [hc]
  congr 1
  exact sum_bij' (fun x _ => u x) (fun x _ => u x) hu hv
    (fun x _ => h x) (fun x _ => h x) (fun _ _ => rfl)

lemma toss_commute (h : Function.Commute u v) (f : X → ℝ) :
    toss u (toss v f) = toss v (toss u f) := by
  funext x
  simp only [toss,half,h x]
  ring

lemma toss_congr (h : Bit T u) (he : ∀ x ∈ T, f x = g x) (hx : x ∈ T) :
    toss u f x = toss u g x := by rw [toss,toss,he x hx,he _ (h.into _ hx)]

lemma ent_congr (he : ∀ x ∈ T, f x = g x) : ent T f = ent T g := by
  rw [ent,ent,finE_congr T he]
  exact congrArg (· - _) (finE_congr T fun x hx => congrArg phi (he x hx))

namespace Bit

lemma mean (h : Bit T u) (f : X → ℝ) : finE T (toss u f) = finE T f := by
  unfold toss
  rw [half_mean,map_mean h.into h.into h.twice]
  unfold half
  ring

lemma nn (h : Bit T u) (hf : ∀ x ∈ T, 0 ≤ f x) (x) (hx : x ∈ T) : 0 ≤ toss u f x :=
  half_nn (hf x hx) (hf _ (h.into _ hx))

lemma paid (h : Bit T u) (hf : ∀ x ∈ T, 0 ≤ f x) : 0 ≤ loss T u f :=
  finE_nonneg T fun x hx => gap_nn (hf x hx) (hf _ (h.into _ hx))

lemma drop (h : Bit T u) (f : X → ℝ) :
    loss T u f = ent T f - ent T (toss u f) := by
  unfold loss gap
  rw [finE_sub]
  change finE T (toss u (fun x => phi (f x))) - finE T (fun x => phi (toss u f x)) = _
  rw [h.mean,ent,ent,h.mean]
  ring

lemma diminishes (h : Bit T u) (h' : Bit T v) (hc : Function.Commute u v)
    (hf : ∀ x ∈ T, 0 ≤ f x) : loss T u (toss v f) ≤ loss T u f := by
  let a := fun x => gap (f x) (f (u x))
  change _ ≤ finE T a
  rw [← h'.mean a]
  apply finE_mono
  intro x hx
  have hu (b : Bool) (_ : b ∈ (univ : Finset Bool)) :
      0 ≤ (if b then f (v x) else f x) := by split; exact hf _ (h'.into _ hx); exact hf _ hx
  have hv (b : Bool) (_ : b ∈ (univ : Finset Bool)) :
      0 ≤ (if b then f (u (v x)) else f (u x)) := by
    split
    · exact hf _ (h.into _ (h'.into _ hx))
    · exact hf _ (h.into _ hx)
  have hh := gap_jensen hu hv
  simpa [finE,Fintype.sum_bool,toss,half,a,hc x,add_comm] using hh

end Bit
end Rising.Bits
end
end


/-! ## Sweep -/
section
/-! # A full round of commuting fair bits has diminishing entropy gains -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Bits
variable {X Y I : Type*} {T : Finset X} {f g : X → ℝ} {x y : X} {a b : ℝ}
  {u v : X → X} {τ : I → X → X} {A B : Finset I} {e : I}

structure Family (T : Finset X) (τ : I → X → X) : Prop where
  bit : ∀ i, Bit T (τ i)
  commute : ∀ i j, Function.Commute (τ i) (τ j)

def sweep (τ : I → X → X) (A : Finset I) (f : X → ℝ) :=
  A.toList.foldr (fun i => toss (τ i)) f

def cost (T : Finset X) (τ : I → X → X) (f : X → ℝ) (A : Finset I) :=
  ent T f - ent T (sweep τ A f)

lemma sweep_empty (τ : I → X → X) (f : X → ℝ) : sweep τ ∅ f = f := by simp [sweep]

namespace Family
variable [DecidableEq I]

lemma insert_eq (h : Family T τ) (he : e ∉ A) (f : X → ℝ) :
    sweep τ (insert e A) f = toss (τ e) (sweep τ A f) := by
  exact (toList_insert he).foldr_eq' (f := fun i => toss (τ i))
    (fun i _ j _ g => toss_commute (h.commute j i) g) f

lemma sweep_nn (h : Family T τ) (hf : ∀ x ∈ T, 0 ≤ f x) (A : Finset I) :
    ∀ x ∈ T, 0 ≤ sweep τ A f x := by
  induction A using Finset.induction_on with
  | empty => rwa [sweep_empty]
  | @insert i A hi ih => rw [h.insert_eq hi]; exact (h.bit i).nn ih

lemma union_eq (h : Family T τ) (hab : Disjoint A B) (f : X → ℝ) :
    sweep τ (A ∪ B) f = sweep τ A (sweep τ B f) := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union,sweep_empty]
  | @insert i A hi ih =>
    obtain ⟨hi',ha⟩ := disjoint_insert_left.mp hab
    rw [insert_union,h.insert_eq (notMem_union.mpr ⟨hi,hi'⟩),h.insert_eq hi,ih ha]

lemma restrict (h : Family T τ) (hs : A ⊆ B) (f : X → ℝ) :
    sweep τ B f = sweep τ (B \ A) (sweep τ A f) := by
  rw [← h.union_eq disjoint_sdiff_self_left,sdiff_union_of_subset hs]

lemma monotone (h : Family T τ) (hf : ∀ x ∈ T, 0 ≤ f x) (A : Finset I) :
    ent T (sweep τ A f) ≤ ent T f := by
  induction A using Finset.induction_on with
  | empty => rw [sweep_empty]
  | @insert i A hi ih =>
    rw [h.insert_eq hi]
    have hp := (h.bit i).paid (h.sweep_nn hf A)
    rw [(h.bit i).drop] at hp
    exact (sub_nonneg.mp hp).trans ih

lemma marginal (h : Family T τ) (he : e ∉ A) (f : X → ℝ) :
    cost T τ f (insert e A) - cost T τ f A = loss T (τ e) (sweep τ A f) := by
  rw [cost,cost,h.insert_eq he,(h.bit e).drop]
  ring

lemma smaller (h : Family T τ) (hf : ∀ x ∈ T, 0 ≤ f x) (e : I) (A : Finset I) :
    loss T (τ e) (sweep τ A f) ≤ loss T (τ e) f := by
  induction A using Finset.induction_on with
  | empty => rw [sweep_empty]
  | @insert i A hi ih =>
    rw [h.insert_eq hi]
    exact ((h.bit e).diminishes (h.bit i) (h.commute e i) (h.sweep_nn hf A)).trans ih

theorem diminishing (h : Family T τ) (hf : ∀ x ∈ T, 0 ≤ f x) :
    Diminishing (cost T τ f) where
  empty := by rw [cost,sweep_empty,sub_self]
  mono A B hs := by
    rw [cost,cost,h.restrict hs]
    exact sub_le_sub_left (h.monotone (h.sweep_nn hf A) _) _
  less A B hs e he := by
    rw [h.marginal he,h.marginal (fun ha => he (hs ha)),h.restrict hs]
    exact h.smaller (h.sweep_nn hf A) _ _

lemma last (h : Family T τ) (hf : ∀ x ∈ T, 0 ≤ f x)
    (he : e ∈ A) (he' : e ∉ B) (hs : B ⊆ A) :
    loss T (τ e) (sweep τ B f) ≤ cost T τ f A - cost T τ f B := by
  rw [← h.marginal he']
  exact sub_le_sub ((h.diminishing hf).mono (insert_subset he hs)) le_rfl

end Family
end Rising.Bits
end
end


/-! ## Information -/
section
/-! # Averaging a different part of the graph cannot increase a bit's cost -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Bits
variable {X Y I : Type*} {T : Finset X} {f g : X → ℝ} {x y : X} {a b : ℝ}
  {u v : X → X} {τ : I → X → X} {A B : Finset I} {e : I}

variable [DecidableEq Y] {H : X → Y}

namespace Bit
lemma fiber_map (h : Bit T u) (H : X → Y)
    (hc : ∀ x ∈ T, ∀ y ∈ T, H y = H x → H (u y) = H (u x)) (hx : x ∈ T) (f : X → ℝ) :
    given T H (fun y => f (u y)) x = given T H f (u x) := by
  apply map_mean _ _ h.twice
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.into y hy,hc _ hx _ hy he⟩
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hm := hc _ (h.into _ hx) _ hy he
    rw [h.twice] at hm
    exact mem_filter.mpr ⟨h.into y hy,hm⟩

lemma absorbed (h : Bit T u) (hi : ∀ x ∈ T, H (u x) = H x) (f : X → ℝ) :
    given T H (toss u f) = given T H f := by
  funext x
  have ht : Bit (T.filter fun y => H y = H x) u := by
    refine ⟨?_,h.twice⟩
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.into _ hy,(hi y hy).trans he⟩
  exact ht.mean f

lemma data_processing (h : Bit T u) (hf : ∀ x ∈ T, 0 ≤ f x) (H : X → Y)
    (hc : ∀ x ∈ T, ∀ y ∈ T, H y = H x → H (u y) = H (u x)) :
    loss T u (given T H f) ≤ loss T u f := by
  unfold loss
  rw [← finE_given T H (fun x => gap (f x) (f (u x)))]
  apply finE_mono
  intro x hx
  rw [← h.fiber_map H hc hx f]
  exact gap_jensen (T := T.filter fun y => H y = H x)
    (fun y hy => hf y (mem_filter.mp hy).1)
    (fun y hy => hf _ (h.into y (mem_filter.mp hy).1))

end Bit

namespace Family
variable [DecidableEq I]

lemma absorbed (h : Family T τ) (hi : ∀ i ∈ A, ∀ x ∈ T, H (τ i x) = H x) (f : X → ℝ) :
    given T H (sweep τ A f) = given T H f := by
  induction A using Finset.induction_on with
  | empty => rw [sweep_empty]
  | @insert i A hnot ih =>
    rw [h.insert_eq hnot,(h.bit i).absorbed (hi i (mem_insert_self i A))]
    exact ih fun j hj => hi _ (mem_insert_of_mem hj)

lemma compare (h : Family T τ) (hf : ∀ x ∈ T, 0 ≤ f x)
    (he : e ∈ A) (he' : e ∉ B) (hs : B ⊆ A)
    (hi : ∀ i ∈ B, ∀ x ∈ T, H (τ i x) = H x)
    (hc : ∀ x ∈ T, ∀ y ∈ T, H y = H x → H (τ e y) = H (τ e x)) :
    loss T (τ e) (given T H f) ≤ cost T τ f A - cost T τ f B := by
  rw [← h.absorbed hi f]
  exact ((h.bit e).data_processing (h.sweep_nn hf B) H hc).trans (h.last hf he he' hs)

lemma full (h : Family T τ) (hf : ∀ x ∈ T, 0 ≤ f x)
    (hi : ∀ i ∈ A, ∀ x ∈ T, H (τ i x) = H x) :
    cost T τ f A ≤ ent T f - ent T (given T H f) := by
  rw [cost,← h.absorbed hi f]
  exact sub_le_sub_left (given_ent_le (h.sweep_nn hf A) _) _

end Family
end Rising.Bits
end
end


/-! ## Switch -/
section
/-! # When can a prescribed two-color set be flipped? -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Rising.Charge
noncomputable section
namespace Rising.Switch
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ} {i j k : V}
  {p : ℕ × ℕ} {S A B U : Finset V} {q a b : ℕ} {e : V × V}

def tone (p : ℕ × ℕ) (a : ℕ) : Prop := a = p.1 ∨ a = p.2

lemma swap_tone (p : ℕ × ℕ) (a : ℕ) :
    tone p (Equiv.swap p.1 p.2 a) ↔ tone p a := by
  by_cases h : tone p a
  · rcases h with h | h <;> simp [tone,h]
  · rw [show Equiv.swap p.1 p.2 a = a from
      Equiv.swap_apply_of_ne_of_ne (fun e => h (Or.inl e)) (fun e => h (Or.inr e))]

lemma both (ha : tone p a) (hb : tone p b) (h : a ≠ b) : Equiv.swap p.1 p.2 a = b := by
  rcases ha with h₁ | h₁ <;> rcases hb with h₂ | h₂ <;> subst a <;> subst b <;> simp_all

def change (p : ℕ × ℕ) (S : Finset V) (x : V → ℕ) (i : V) :=
  if i ∈ S then Equiv.swap p.1 p.2 (x i) else x i

def Free (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ) (S : Finset V) (x : V → ℕ) : Prop :=
  (∀ i ∈ S, tone p (x i) ∧ p.1 ∈ L i ∧ p.2 ∈ L i) ∧
  ∀ i ∈ S, ∀ j ∉ S, G.Adj i j → ¬tone p (x j)

open scoped Classical in
def flip (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ) (S : Finset V) (x : V → ℕ) :=
  if Free G L p S x then change p S x else x

def step (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ) (e : V × V) :=
  flip G L p (Charge.support e)

omit [Fintype V] [DecidableRel G.Adj] in
lemma same_tone (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ)
    (S : Finset V) (x : V → ℕ) (i : V) :
    tone p (flip G L p S x i) ↔ tone p (x i) := by
  unfold flip
  split
  · rw [change]; split; exact swap_tone _ _; rfl
  · rfl

omit [Fintype V] [DecidableRel G.Adj] in
lemma invariant (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ)
    (S A : Finset V) (x : V → ℕ) :
    Free G L p S (flip G L p A x) ↔ Free G L p S x := by
  simp only [Free,same_tone]

omit [Fintype V] [DecidableRel G.Adj] in
lemma twice (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ) (S : Finset V) :
    Function.Involutive (flip G L p S) := by
  intro x
  by_cases h : Free G L p S x
  · have h' := (invariant G L p S S x).mpr h
    rw [flip,if_pos h',flip,if_pos h]
    funext i
    by_cases hi : i ∈ S <;> simp [change,hi]
  · simp [flip,h]

omit [Fintype V] [DecidableRel G.Adj] in
lemma flip_yes (h : Free G L p S x) : flip G L p S x = change p S x := if_pos h

omit [Fintype V] [DecidableRel G.Adj] in
lemma flip_no (h : ¬ Free G L p S x) : flip G L p S x = x := if_neg h

omit [Fintype V] [DecidableRel G.Adj] in
lemma commute (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ) (A B : Finset V) :
    Function.Commute (flip G L p A) (flip G L p B) := by
  intro x
  by_cases hA : Free G L p A x
  · have hA' := (invariant G L p A B x).mpr hA
    by_cases hB : Free G L p B x
    · have hB' := (invariant G L p B A x).mpr hB
      rw [flip_yes hA',flip_yes hB',flip_yes hB,flip_yes hA]
      funext i
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [change,ha,hb]
    · have hB' := mt (invariant G L p B A x).mp hB
      rw [flip_no hB',flip_no hB]
  · have hA' := mt (invariant G L p A B x).mp hA
    rw [flip_no hA',flip_no hA]

end Rising.Switch
end
end


/-! ## LegalSwitch -/
section
/-! # Legality in both directions, with arbitrary lists -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Rising.Charge
noncomputable section
namespace Rising.Switch
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ} {i j k : V}
  {p : ℕ × ℕ} {S A B U : Finset V} {q a b : ℕ} {e : V × V}

lemma Free.legal (h : Free G L p S x) (hx : x ∈ Ω G L) : change p S x ∈ Ω G L := by
  obtain ⟨hc,hp⟩ := (mem_Ω_iff ..).mp hx
  rw [mem_Ω_iff]
  constructor
  · intro i
    by_cases hi : i ∈ S
    · obtain ⟨h₁,h₂,h₃⟩ := h.1 i hi
      rw [change,if_pos hi]
      rcases h₁ with he | he
      · rwa [he,Equiv.swap_apply_left]
      · rwa [he,Equiv.swap_apply_right]
    · rw [change,if_neg hi]
      exact hc i
  · intro i j he
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa [change,hi,hj] using hp _ _ he
    · rw [change,if_pos hi,change,if_neg hj]
      intro ht
      exact h.2 i hi j hj he (ht ▸ (swap_tone p (x i)).mpr (h.1 i hi).1)
    · rw [change,if_neg hi,change,if_pos hj]
      intro ht
      exact h.2 j hj i hi he.symm (ht.symm ▸ (swap_tone p (x j)).mpr (h.1 j hj).1)
    · simpa [change,hi,hj] using hp _ _ he

lemma family (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (p : ℕ × ℕ) :
    Bits.Family (Ω G L) (step G L p) where
  bit e := by
    refine ⟨fun x hx => ?_,twice _ _ _ _⟩
    unfold step flip
    split
    · rename_i h; exact h.legal hx
    · exact hx
  commute _ _ := commute G L p _ _

lemma recovers (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (hS : ∀ i ∈ S, tone p (x i))
    (he : change p S x = y) : flip G L p S x = y := by
  refine (flip_yes ?_).trans he
  obtain ⟨h₁,h₂⟩ := (mem_Ω_iff ..).mp hx
  obtain ⟨h₃,h₄⟩ := (mem_Ω_iff ..).mp hy
  constructor
  · intro i hi
    refine ⟨hS i hi,?_⟩
    have e := congrFun he i
    rw [change,if_pos hi] at e
    have hm := h₃ i
    rw [← e] at hm
    have hl := h₁ i
    rcases hS i hi with h | h
    · rw [h,Equiv.swap_apply_left] at hm
      exact ⟨h ▸ hl,hm⟩
    · rw [h,Equiv.swap_apply_right] at hm
      exact ⟨hm,h ▸ hl⟩
  · intro i hi j hj hij h
    have e := congrFun he i
    have e' := congrFun he j
    rw [change,if_pos hi,both (hS i hi) h (h₂ _ _ hij)] at e
    rw [change,if_neg hj] at e'
    exact h₄ _ _ hij (e.symm.trans e')

omit [Fintype V] [DecidableRel G.Adj] in
lemma fixed (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ) (x : V → ℕ) (hi : i ∉ S) :
    flip G L p S x i = x i := by
  unfold flip
  split <;> simp [change,hi]

omit [Fintype V] in
lemma exterior (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (p : ℕ × ℕ) (x : V → ℕ)
    (he : e ∈ atoms G B) : Split.outside B (step G L p e x) = Split.outside B x := by
  funext i
  exact fixed G L p x (fun hi => i.property (Charge.enclosed he hi))

end Rising.Switch
end
end


/-! ## Exterior -/
section
/-! # Short swaps commute with averaging across a separated region -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Rising.Charge
noncomputable section
namespace Rising.Switch
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ} {i j k : V}
  {p : ℕ × ℕ} {S A B U : Finset V} {q a b : ℕ} {e : V × V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma outside_eq (he : Split.outside B y = Split.outside B x) (hi : i ∉ B) : y i = x i :=
  congrFun he ⟨i,hi⟩

omit [Fintype V] [DecidableRel G.Adj] in
omit [DecidableEq V] in
lemma free_outside (h : Free G L p S x) (hd : Disjoint S B)
    (hn : ∀ i ∈ S, ∀ j ∈ B, ¬ G.Adj i j) (he : Split.outside B y = Split.outside B x) :
    Free G L p S y := by
  refine ⟨fun i hi => ?_,fun i hi j hj e => ?_⟩
  · rw [outside_eq he (disjoint_left.mp hd hi)]
    exact h.1 i hi
  · rw [outside_eq he (fun h' => hn i hi j h' e)]
    exact h.2 i hi j hj e

omit [Fintype V] [DecidableRel G.Adj] in
lemma respects (L : V → Finset ℕ) (p : ℕ × ℕ) (hd : Disjoint S B)
    (hn : ∀ i ∈ S, ∀ j ∈ B, ¬ G.Adj i j) (he : Split.outside B y = Split.outside B x) :
    Split.outside B (flip G L p S y) = Split.outside B (flip G L p S x) := by
  by_cases h : Free G L p S x
  · rw [flip_yes h,flip_yes (free_outside h hd hn he)]
    funext i
    simp only [Split.outside,change,outside_eq he i.property]
  · rw [flip_no h,flip_no (mt (fun hy => free_outside hy hd hn he.symm) h)]
    exact he

theorem transfer (p : ℕ × ℕ) {f : (V → ℕ) → ℝ} (hf : ∀ x ∈ Ω G L, 0 ≤ f x)
    (hc : Cluster.Closed G U A) (ha : A ⊆ U) (he : e ∈ atoms G A) :
    Bits.loss (Ω G L) (step G L p e) (given (Ω G L) (Split.outside (U \ A)) f) ≤
      Bits.cost (Ω G L) (step G L p) f (atoms G U) -
      Bits.cost (Ω G L) (step G L p) f (atoms G (U \ A)) := by
  have hsub := Charge.enclosed he
  refine (family G L p).compare hf (Charge.mono G ha he)
    (disjoint_left.mp (Charge.apart disjoint_sdiff_self_right) he)
    (Charge.mono G sdiff_subset) (fun _ hi x _ => exterior G L p x hi) ?_
  intro x _ y _ h
  exact respects L p (Disjoint.mono_left hsub disjoint_sdiff_self_right)
    (fun i hi => Cluster.separated hc i (hsub hi)) h

open scoped Classical in
def tag (p : ℕ × ℕ) (x : V → ℕ) (i : V) := if tone p (x i) then p.1 else x i

omit [Fintype V] [DecidableRel G.Adj] in
lemma tag_unchanged (G : SimpleGraph V) (L : V → Finset ℕ) (p : ℕ × ℕ)
    (e : V × V) (x : V → ℕ) : tag p (step G L p e x) = tag p x := by
  funext i
  unfold tag step
  by_cases hi : tone p (x i)
  · rw [if_pos ((same_tone ..).mpr hi),if_pos hi]
  · rw [if_neg (mt (same_tone ..).mp hi),if_neg hi]
    unfold flip
    split
    · rename_i h
      rw [change,if_neg (fun h' => hi (h.1 i h').1)]
    · rfl

lemma full (p : ℕ × ℕ) {f : (V → ℕ) → ℝ} (hf : ∀ x ∈ Ω G L, 0 ≤ f x) :
    Bits.cost (Ω G L) (step G L p) f (atoms G univ) ≤ lossAt (Ω G L) (tag p) f :=
  (family G L p).full hf (fun e _ x _ => tag_unchanged G L p e x)

end Rising.Switch
end
end


/-! ## GapBound -/
section
/-! # Bounding a conditional entropy by elementary two-point moves -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Bits
variable {X Y I : Type*} {T : Finset X} {f g : X → ℝ} {x y : X} {a b : ℝ}
  {u v : X → X} {τ : I → X → X} {A B : Finset I} {e : I}

lemma oscillation {K : ℝ} (hT : T.Nonempty) (hs : (T.card:ℝ) ≤ K)
    (hf : ∀ x ∈ T, 0 ≤ f x) (hg : ∀ x ∈ T, 0 ≤ g x)
    (h : ∀ x ∈ T, ∀ y ∈ T, (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤ 4*g x) :
    ent T f ≤ 16*K^2 * finE T g := by
  have hn := finE_nonneg T hg
  have hk := (Nat.cast_nonneg _).trans hs
  rcases (finE_nonneg T hf).eq_or_lt with hz | hp
  · rw [Small.ent_zero hf hz.symm]
    positivity
  apply le_of_mul_le_mul_left _ hp
  apply Small.ent_bound hT hf hp
  intro x hx y hy
  have hu (z) (hz : z ∈ T) : f z ≤ K*finE T f :=
    (Small.value_le hf hz).trans (mul_le_mul_of_nonneg_right hs hp.le)
  have he := (Small.value_le hg hx).trans (mul_le_mul_of_nonneg_right hs hn)
  have h' := (h _ hx _ hy).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  refine (sqrt_delta (hf x hx) (hf y hy) (by positivity) (hu x hx) (hu y hy) h').trans_eq ?_
  ring

theorem bound [DecidableEq Y] {H : X → Y} {K : ℝ} (hf : ∀ x ∈ T, 0 ≤ f x)
    (S : Finset I) (hu : ∀ i ∈ S, Bit T (τ i))
    (hs : ∀ x ∈ T, ((T.filter (fun y => H y = H x)).card:ℝ) ≤ K)
    (h : ∀ x ∈ T, ∀ y ∈ T, H x = H y → x ≠ y → ∃ i ∈ S, τ i x = y) :
    ent T f - ent T (given T H f) ≤ 16*K^2 * ∑ i ∈ S, loss T (τ i) f := by
  let g := fun x => ∑ i ∈ S, gap (f x) (f (τ i x))
  have hn (x) (hx : x ∈ T) (i) (hi : i ∈ S) :=
    gap_nn (hf x hx) (hf _ ((hu i hi).into x hx))
  have hg (x) (hx : x ∈ T) : 0 ≤ g x := sum_nonneg (hn x hx)
  have he : (∑ i ∈ S, loss T (τ i) f) = finE T g :=
    (finE_sum T S (fun i x => gap (f x) (f (τ i x)))).symm
  rw [total_entropy,he,← finE_given T H g,← finE_smul]
  apply finE_mono
  intro x hx
  refine oscillation ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ (hs x hx)
    (fun y hy => hf y (mem_filter.mp hy).1) (fun y hy => hg y (mem_filter.mp hy).1) ?_
  intro y hy z hz
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  by_cases eh : y = z
  · subst z
    rw [sub_self,zero_pow (by decide)]
    exact mul_nonneg (by norm_num) (hg _ hy)
  obtain ⟨i,hi,hi'⟩ := h y hy z hz (ey.trans ez.symm) eh
  refine (gap_sqrt (hf y hy) (hf z hz)).trans ?_
  rw [← hi']
  exact mul_le_mul_of_nonneg_left (single_le_sum (hn y hy) hi) (by norm_num)

end Rising.Bits
end
end


/-! ## Realize -/
section
/-! # Each legal singleton or adjacent exchange is a free short bit -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal Rising.Charge
noncomputable section
namespace Rising.Switch
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ} {i j k : V}
  {p : ℕ × ℕ} {S A B U : Finset V} {q a b : ℕ} {e : V × V}

open Potts.WSK

lemma palette (ha : a ∈ range q) (hb : b ∈ range q) (hn : a ≠ b) :
    ∃ p ∈ wskPairs q, tone p a ∧ tone p b := by
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · exact ⟨(a,b),mem_wskPairs.mpr ⟨mem_range.mp ha,mem_range.mp hb,h⟩,Or.inl rfl,Or.inr rfl⟩
  · exact ⟨(b,a),mem_wskPairs.mpr ⟨mem_range.mp hb,mem_range.mp ha,h⟩,Or.inr rfl,Or.inl rfl⟩

lemma site (hq : ∀ i, L i ⊆ range q) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (h : siteView i x = siteView i y) (hn : x ≠ y) :
    ∃ p ∈ wskPairs q, step G L p (i,i) x = y := by
  have he := Nearby.recolor_eq h.symm
  have hi : x i ≠ y i := by
    intro hh
    rw [← hh] at he
    exact hn (by simpa [recolor] using he)
  obtain ⟨p,hp,hx',hy'⟩ := palette (hq _ (((mem_Ω_iff ..).mp hx).1 i))
    (hq _ (((mem_Ω_iff ..).mp hy).1 i)) hi
  refine ⟨p,hp,recovers hx hy ?_ ?_⟩
  · simpa [Charge.support] using hx'
  · refine Eq.trans ?_ he
    funext j
    by_cases hj : j = i
    · subst j; simp [change,Charge.support,recolor,both hx' hy' hi]
    · simp [change,Charge.support,recolor,hj]

lemma pair (hq : ∀ i, L i ⊆ range q) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (hij : G.Adj i j) (h : pairView i j x = pairView i j y) (hn : x ≠ y) :
    ∃ p ∈ wskPairs q, step G L p (i,j) x = y := by
  obtain ⟨_,_,_,h₁,h₂,he⟩ := Serial.pair_exchange hij h hn
  have hne := ((mem_Ω_iff ..).mp hx).2 i j hij
  obtain ⟨p,hp,hi,hj⟩ := palette (hq _ (((mem_Ω_iff ..).mp hx).1 i))
    (hq _ (((mem_Ω_iff ..).mp hx).1 j)) hne
  refine ⟨p,hp,recovers hx hy ?_ ?_⟩
  · intro k hk
    simp [Charge.support] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  · funext k
    by_cases ki : k = i
    · subst k; simp [change,Charge.support,both hi hj hne,h₂]
    by_cases kj : k = j
    · subst k; simp [change,Charge.support,both hj hi hne.symm,h₁]
    · simpa [change,Charge.support,ki,kj] using he k (mem_univ _) ki kj

lemma fiber_size {Y : Type} [DecidableEq Y] {H : (V → ℕ) → Y} (hq : ∀ i, L i ⊆ range q)
    (hq' : 0 < q) (hS : S.card ≤ 2)
    (he : ∀ x y, H x = H y → Split.outside S x = Split.outside S y) (hx : x ∈ Ω G L) :
    (((Ω G L).filter fun y => H y = H x).card:ℝ) ≤ (q:ℝ)^2 := by
  have h : (Ω G L).filter (fun y => H y = H x) ⊆ pinned G L S x := by
    rw [← Parallel.exterior_fiber hx]
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,he y x (mem_filter.mp hy).2⟩
  exact ((Nat.cast_le (α := ℝ)).mpr (card_le_card h)).trans
    (pin_size (fun i _ => (card_le_card (hq i)).trans_eq (card_range _)) hq' hS)

end Rising.Switch
end
end


/-! ## ShortCost -/
section
/-! # Pay directly with fair bits along the short paths -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Parallel
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ x y : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {U A B : Finset V} {q m d : ℕ} {t : ℝ}

open Potts.WSK
def options (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (i : V) :=
  insert i (G.neighborFinset i ∩ U)

def expense (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (q : ℕ)
    (U : Finset V) (f : (V → ℕ) → ℝ) (i : V) (x : V → ℕ) :=
  2 * ∑ j ∈ options G U i, ∑ p ∈ wskPairs q,
    Bits.gap (f x) (f (Switch.step G L p (i,j) x))

lemma opt (hi : i ∈ U) (hj : j ∈ options G U i) : (i,j) ∈ Charge.atoms G U := by
  apply Charge.mem.mpr
  rcases mem_insert.mp hj with rfl | h
  · exact ⟨hi,hi,Or.inl rfl⟩
  · exact ⟨hi,(mem_inter.mp h).2,Or.inr ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1)⟩

lemma expense_nn (hf : ∀ x ∈ Ω G L, 0 ≤ f x) (q : ℕ) (U : Finset V) (i) (x)
    (hx : x ∈ Ω G L) : 0 ≤ expense G L q U f i x :=
  mul_nonneg (by norm_num) (sum_nonneg fun j _ =>
    sum_nonneg fun p _ => Bits.gap_nn (hf _ hx) (hf _ (((Switch.family G L p).bit (i,j)).into _ hx)))

lemma local_step (hq : ∀ i, L i ⊆ range q) (hf : ∀ x ∈ Ω G L, 0 ≤ f x)
    (ha : A ⊆ U) (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (h : Root.Move G A G.Adj x y) :
    (Real.sqrt (f x) - Real.sqrt (f y))^2 ≤
      2 * ((∑ i ∈ A, expense G L q U f i x) + ∑ i ∈ A, expense G L q U f i y) := by
  have nn (z) (hz : z ∈ Ω G L) (i) (_ : i ∈ A) := expense_nn hf q U i z hz
  have hn := sum_nonneg (nn y hy)
  by_cases he : x = y
  · rw [he,sub_self,zero_pow (by decide)]
    exact mul_nonneg (by norm_num) (add_nonneg hn hn)
  have hit : ∃ i ∈ A, ∃ j ∈ options G U i, ∃ p ∈ wskPairs q, Switch.step G L p (i,j) x = y := by
    rcases h with ⟨i,hi,h⟩ | ⟨i,hi,j,hj,hij,hs⟩
    · exact ⟨i,hi,i,mem_insert_self ..,Switch.site hq hx hy (single_view h) he⟩
    · have he' : j ∈ options G U i :=
        mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hij,ha hj⟩)
      exact ⟨i,hi,j,he',Switch.pair hq hx hy hij (swap_view hs) he⟩
  obtain ⟨i,hi,j,hj,p,hp,hxy⟩ := hit
  have hg (j) (_ : j ∈ options G U i) (p) (_ : p ∈ wskPairs q) :=
    Bits.gap_nn (hf _ hx) (hf _ (((Switch.family G L p).bit (i,j)).into _ hx))
  have h₁ := single_le_sum (hg j hj) hp
  rw [hxy] at h₁
  have h₂ := h₁.trans (single_le_sum (fun j hj => sum_nonneg (hg j hj)) hj)
  have h₃ := single_le_sum (nn x hx) hi
  unfold expense at h₃ ⊢
  unfold expense at hn
  linarith only [h₂,h₃,hn,Bits.gap_sqrt (hf _ hx) (hf _ hy)]

theorem local_entropy (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hf : ∀ x ∈ Ω G L, 0 ≤ f x) (U : Finset V) :
    residual G L f U ≤ budget q * ∑ i ∈ U, finE (Ω G L) (expense G L q U f i) := by
  rw [residual_eq,lossAt,mul_sum]
  apply pays_average
  intro σ hσ
  rw [exterior_fiber hσ,Pays,← mul_sum]
  exact bounded_pays hq hq' hL hσ (R := G.Adj)
    (fun _ hx => hf _ (mem_filter.mp hx).1)
    (fun i _ x hx => expense_nn hf q U i x (mem_filter.mp hx).1)
    (fun _ _ _ _ h _ _ => h)
    (fun _ ha _ hx _ hy => local_step hq hf ha (mem_filter.mp hx).1 (mem_filter.mp hy).1)

end Rising.Parallel
end
end


/-! ## ParallelCost -/
section
/-! # The cost of each revealed component, charged after smaller components -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Parallel
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ x y : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {U A B : Finset V} {q m d : ℕ} {t : ℝ}

open Potts.WSK Rising.Charge

def total (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (q : ℕ) (f : (V → ℕ) → ℝ) (E : Finset (V × V)) :=
  ∑ p ∈ wskPairs q, Bits.cost (Ω G L) (Switch.step G L p) f E

lemma diminishing (hf : ∀ x ∈ Ω G L, 0 ≤ f x) (q : ℕ) :
    Diminishing (total G L q f) :=
  Diminishing.sum _ _ fun p _ => (Switch.family G L p).diminishing hf

lemma residual_diff (hs : B ⊆ U) (f : (V → ℕ) → ℝ) :
    residual G L f U - residual G L f B =
    residual G L (given (Ω G L) (Split.outside B) f) U := by
  have he : ∀ x ∈ Ω G L,
      given (Ω G L) (Split.outside U) (given (Ω G L) (Split.outside B) f) x =
      given (Ω G L) (Split.outside U) f x := by
    intro x hx
    have H (g : (V → ℕ) → ℝ) : given (Ω G L) (Split.outside U) g x =
        finE (pinned G L U x) g := by rw [given,exterior_fiber hx]
    rw [H,H]
    refine Eq.trans ?_ (finE_given (pinned G L U x) (Split.outside B) f)
    exact finE_congr _ fun y hy => by
      rw [given,given,Split.fiber hs hy,exterior_fiber (mem_filter.mp hy).1]
  rw [residual_eq,residual_eq,residual_eq,lossAt,lossAt,lossAt,Bits.ent_congr he]
  ring

lemma fixed_zero (L : V → Finset ℕ) (f : (V → ℕ) → ℝ)
    (p : ℕ × ℕ) {e : V × V} (he : e ∈ atoms G B) :
    Bits.loss (Ω G L) (Switch.step G L p e) (given (Ω G L) (Split.outside B) f) = 0 := by
  have h (x) := same_given (Ω G L) (Split.outside B) f (Switch.exterior G L p x he)
  unfold Bits.loss
  simp_rw [h,Bits.gap_zero]
  simp [finE]

lemma mean_expense (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (q : ℕ) (U : Finset V) (f : (V → ℕ) → ℝ) (i : V) :
    finE (Ω G L) (expense G L q U f i) =
      2 * ∑ j ∈ options G U i, ∑ p ∈ wskPairs q, Bits.loss (Ω G L) (Switch.step G L p (i,j)) f := by
  unfold expense
  rw [finE_smul,finE_sum (Ω G L) (options G U i)
    (fun j x => ∑ p ∈ wskPairs q, Bits.gap (f x) (f (Switch.step G L p (i,j) x)))]
  congr 1
  exact sum_congr rfl fun j _ => finE_sum _ _ (fun p x =>
    Bits.gap (f x) (f (Switch.step G L p (i,j) x)))

lemma cost_component (hg : G.maxDegree + 1 ≤ q) (hf : ∀ x ∈ Ω G L, 0 ≤ f x)
    (hc : Cluster.Closed G U A) (ha : A ⊆ U) :
    let g := given (Ω G L) (Split.outside (U \ A)) f
    (∑ i ∈ U, finE (Ω G L) (expense G L q U g i)) ≤
      A.card * (2*q*(total G L q f (atoms G U) - total G L q f (atoms G (U \ A)))) := by
  intro g
  let Z := total G L q f (atoms G U) - total G L q f (atoms G (U \ A))
  have hn : 0 ≤ Z := sub_nonneg.mpr ((diminishing hf q).mono (Charge.mono G sdiff_subset))
  have hz (i) (hi : i ∈ U) (hi' : i ∉ A) : finE (Ω G L) (expense G L q U g i) = 0 := by
    rw [mean_expense]
    suffices hh : ∀ j ∈ options G U i, ∀ p ∈ wskPairs q,
        Bits.loss (Ω G L) (Switch.step G L p (i,j)) g = 0 by
      rw [sum_eq_zero (fun j hj => sum_eq_zero (hh j hj)),mul_zero]
    intro j hj p _
    have h := opt hi hj
    rw [Charge.split hc ha] at h
    exact fixed_zero L f p ((mem_union.mp h).resolve_left (fun e => hi' (Charge.mem.mp e).1))
  rw [← sum_subset ha hz]
  refine (sum_le_card_nsmul A _ (2*q*Z) ?_).trans_eq (nsmul_eq_mul ..)
  intro i hi
  rw [mean_expense,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh : (options G U i).card ≤ q :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_le_card inter_subset_left).trans
      ((G.card_neighborFinset_eq_degree i).le.trans (G.degree_le_maxDegree i))) |>.trans hg)
  refine (sum_le_card_nsmul _ _ Z ?_).trans ?_
  · intro j hj
    have he : (i,j) ∈ atoms G A := by
      have h := opt (ha hi) hj
      rw [Charge.split hc ha] at h
      exact (mem_union.mp h).resolve_right (fun e => (mem_sdiff.mp (Charge.mem.mp e).1).2 hi)
    unfold Z total
    rw [← sum_sub_distrib]
    exact sum_le_sum fun p _ => Switch.transfer p hf hc ha he
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hn

end Rising.Parallel
end
end


/-! ## Colorwise -/
section
/-! # Color-pair entropy tensorization with components of size at most two -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Parallel
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ x y : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {U A B : Finset V} {q m d : ℕ} {t : ℝ}

open Potts.WSK Rising.Charge

lemma residual_empty (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (f : (V → ℕ) → ℝ) : residual G L f ∅ = 0 := by
  have h (x) (hx : x ∈ Ω G L) : pinned G L ∅ x = {x} := by
    ext y
    rw [pinned,mem_filter,mem_singleton]
    constructor
    · intro he; exact funext fun i => he.2 i (notMem_empty _)
    · intro he; subst y; exact ⟨hx,fun _ _ => rfl⟩
  unfold residual
  have he : finE (Ω G L) (fun x => ent (pinned G L ∅ x) f) = finE (Ω G L) (fun _ => 0) :=
    finE_congr _ fun x hx => by rw [h x hx]; simp [ent,finE]
  rw [he]
  simp [finE]

lemma pays (hq : ∀ i, L i ⊆ range q) (hq' : 0 < q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hf : ∀ x ∈ Ω G L, 0 ≤ f x) :
    Local G (residual G L f) (total G L q f) (2*q*budget q) := by
  intro U i _ A
  let B := U \ A
  let g := given (Ω G L) (Split.outside B) f
  have hg (x) (_ : x ∈ Ω G L) : 0 ≤ g x := finE_nonneg _ fun y hy => hf _ (mem_filter.mp hy).1
  rw [residual_diff (show B ⊆ U from sdiff_subset)]
  refine (local_entropy hq hq' hL hg U).trans ?_
  have he := cost_component (Nearby.degree_bound hq hq' hL) hf (Cluster.closed G U i)
    (Cluster.sub G U i)
  exact (mul_le_mul_of_nonneg_left he (budget_nn _)).trans_eq (by unfold A; ring)

def retention (q : ℕ) := 1/(2*(q:ℝ))
def constant (q : ℕ) := 1 + (2*q*budget q*4) / (retention q)^(exponent q + 1)

lemma constant_one (q : ℕ) : 1 ≤ constant q := by
  have := budget_nn q
  unfold constant retention
  exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq V] in
lemma sparse (hq : 0 < q) (hd : G.maxDegree + 1 ≤ q) :
    Cluster.Sparse G (retention q) := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h' : (G.maxDegree:ℝ) ≤ q := by exact_mod_cast (Nat.le_succ _).trans hd
  unfold retention
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [h]),?_⟩
  field_simp
  exact h'

theorem colorwise (hq : ∀ i, L i ⊆ range q) (hq' : 2 ≤ q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hT : (Ω G L).Nonempty)
    (hf : ∀ x ∈ Ω G L, 0 ≤ f x) :
    ent (Ω G L) f ≤ constant q *
      ∑ p ∈ wskPairs q, (ent (Ω G L) f -
        ent (Ω G L) (Bits.sweep (Switch.step G L p) (atoms G univ) f)) := by
  have hp : 0 < q := by omega
  have ht : 0 < retention q := by unfold retention; positivity
  have hs := sparse hp (Nearby.degree_bound hq hp hL)
  have hc := budget_nn q
  have h₁ := restriction hq hq' hL hT hf ht hs.prob
  have h₂ := Charge.expectation (residual_empty G L f) (by positivity)
    (pays hq hp hL hf) (diminishing hf q) hs
  let F := total G L q f (atoms G univ)
  have hn : 0 ≤ F := (diminishing hf q).empty.symm.le.trans
    ((diminishing hf q).mono (empty_subset _))
  change _ ≤ constant q * F
  unfold constant
  rw [add_mul,one_mul]
  refine le_add_of_nonneg_of_le hn ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  change _ ≤ 2*q*budget q*4*F
  exact le_trans (le_of_eq (mul_comm _ _)) ((h₁.trans h₂).trans_eq (by unfold F; ring))

theorem colorwise_full (hq : ∀ i, L i ⊆ range q) (hq' : 2 ≤ q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hT : (Ω G L).Nonempty)
    (hf : ∀ x ∈ Ω G L, 0 ≤ f x) :
    ent (Ω G L) f ≤ constant q * ∑ p ∈ wskPairs q, lossAt (Ω G L) (Switch.tag p) f := by
  refine (colorwise hq hq' hL hT hf).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => Switch.full p hf)
    (zero_le_one.trans (constant_one q))

end Rising.Parallel
end
end


/-! ## SweepKernel -/
section
/-! # A stochastic matrix for simultaneous fair-bit updates -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Bits
variable {X Y I : Type*} {T : Finset X} {f g : X → ℝ} {x y : X} {a b : ℝ}
  {u v : X → X} {τ : I → X → X} {A B : Finset I} {e : I}

variable [DecidableEq X] [DecidableEq I]

def kernel (τ : I → X → X) (A : Finset I) (x y : X) :=
  sweep τ A (fun z => if z = y then 1 else 0) x

namespace Family

lemma terms (h : Family T τ) (he : e ∉ A) (x y : X) :
    kernel τ (insert e A) x y = half (kernel τ A x y) (kernel τ A (τ e x) y) := by
  rw [kernel,h.insert_eq he]
  rfl

lemma equivariant (h : Family T τ) (A : Finset I) (e : I) (x y : X) :
    kernel τ A (τ e x) y = kernel τ A x (τ e y) := by
  induction A using Finset.induction_on generalizing x with
  | empty =>
    have he : τ e x = y ↔ x = τ e y := by
      constructor
      · intro h'; rw [← h',(h.bit e).twice]
      · intro h'; rw [h',(h.bit e).twice]
    simp [kernel,sweep_empty,he]
  | @insert i A hi ih =>
    rw [h.terms hi,h.terms hi,h.commute i e x,ih,ih]

lemma symmetric (h : Family T τ) (A : Finset I) (x y : X) :
    kernel τ A x y = kernel τ A y x := by
  induction A using Finset.induction_on generalizing x y with
  | empty => simp [kernel,sweep_empty,eq_comm]
  | @insert i A hi ih =>
    rw [h.terms hi,h.terms hi,ih x y,ih (τ i x) y,h.equivariant A i y x]

lemma action (h : Family T τ) (A : Finset I) (hx : x ∈ T) (f : X → ℝ) :
    markovApply T (kernel τ A) f x = sweep τ A f x := by
  induction A using Finset.induction_on generalizing x with
  | empty => simp [markovApply,kernel,sweep_empty,ite_mul,hx]
  | @insert i A hi ih =>
    rw [h.insert_eq hi,toss,← ih hx,← ih ((h.bit i).into x hx)]
    simp only [markovApply,h.terms hi,half,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]

omit [DecidableEq X] in
lemma constants (h : Family T τ) (A : Finset I) (a : ℝ) :
    sweep τ A (fun _ => a) = fun _ => a := by
  induction A using Finset.induction_on with
  | empty => rw [sweep_empty]
  | @insert i A hi ih =>
    rw [h.insert_eq hi,ih]
    funext x
    unfold toss half
    ring

theorem reversible (h : Family T τ) (A : Finset I) : Rev T (kernel τ A) where
  nonneg x hx y _ := h.sweep_nn (f := fun z => if z = y then 1 else 0)
    (fun _ _ => by split <;> norm_num) A x hx
  row x hx := by
    have he := h.action A hx (fun _ => 1)
    rw [h.constants] at he
    simpa [markovApply] using he
  symm x _ y _ := h.symmetric A x y

end Family
end Rising.Bits
end
end


/-! ## Mixture -/
section
/-! # Uniform mixtures of reversible kernels -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Rev
variable {X Y I : Type*} {T : Finset X} {f : X → ℝ} {x y : X}
  {S : Finset I} {M : I → X → X → ℝ} {C : ℝ}

def project [DecidableEq X] [DecidableEq Y] (T : Finset X) (H : X → Y) (x y : X) :=
  let U := T.filter fun z => H z = H x
  if y ∈ U then 1/(U.card:ℝ) else 0

theorem projection [DecidableEq X] [DecidableEq Y] (T : Finset X) (H : X → Y) : Rev T (project T H) where
  nonneg x _ y _ := by unfold project; dsimp only; split <;> positivity
  row x hx := by
    let U := T.filter fun z => H z = H x
    have hu : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have hp : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hu
    change (∑ y ∈ T, if y ∈ U then 1/(U.card:ℝ) else 0) = 1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _),
      sum_const,nsmul_eq_mul]
    field_simp
    rfl
  symm x hx y hy := by
    by_cases he : H x = H y
    · simp [project,hx,hy,he]
    · simp [project,hx,hy,he,Ne.symm he]

lemma project_apply [DecidableEq X] [DecidableEq Y] (T : Finset X) (H : X → Y) (f : X → ℝ) :
    markovApply T (project T H) f = given T H f := by
  funext x
  let U := T.filter fun z => H z = H x
  change (∑ y ∈ T, (if y ∈ U then 1/(U.card:ℝ) else 0) * f y) = finE U f
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _),← mul_sum,finE]
  ring

def uniform (S : Finset I) (M : I → X → X → ℝ) (x y : X) := finE S fun i => M i x y

lemma mean_sum {Z : Type*} (S : Finset I) (U : Finset Z) (g : I → Z → ℝ) :
    (∑ z ∈ U, finE S (fun i => g i z)) = finE S (fun i => ∑ z ∈ U, g i z) :=
  (finE_sum S U (fun z i => g i z)).symm

lemma mix (h : ∀ i ∈ S, Rev T (M i)) (hs : S.Nonempty) : Rev T (uniform S M) where
  nonneg x hx y hy := finE_nonneg S (fun i hi => (h i hi).nonneg x hx y hy)
  row x hx := by
    unfold uniform
    rw [mean_sum S T (fun i y => M i x y)]
    exact (finE_congr _ fun i hi => (h i hi).row x hx).trans (finE_const _ hs _)
  symm x hx y hy := finE_congr _ fun i hi => (h i hi).symm x hx y hy

lemma mixture_apply (T : Finset X) (M : I → X → X → ℝ) (S : Finset I) (f : X → ℝ) (x : X) :
    markovApply T (uniform S M) f x = finE S (fun i => markovApply T (M i) f x) := by
  unfold markovApply uniform finE
  simp_rw [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]

lemma mean_swap (T : Finset X) (S : Finset I) (g : I → X → ℝ) :
    finE T (fun x => finE S (fun i => g i x)) = finE S (fun i => finE T (g i)) := by
  unfold finE
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

lemma mix_loss (h : ∀ i ∈ S, Rev T (M i)) (hs : S.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) :
    finE S (fun i => ent T f - ent T (markovApply T (M i) f)) ≤
      ent T f - ent T (markovApply T (uniform S M) f) := by
  have he (i) (hi : i ∈ S) : ent T f - ent T (markovApply T (M i) f) =
      finE T (fun x => phi (f x) - phi (markovApply T (M i) f x)) := by
    rw [ent,ent,(h _ hi).stationary,finE_sub]
    ring
  rw [finE_congr S he,← mean_swap T S (fun i x => phi (f x) - phi (markovApply T (M i) f x)),
    ent,ent,(mix h hs).stationary,sub_sub_sub_cancel_right,← finE_sub]
  apply finE_mono
  intro x hx
  rw [finE_sub,finE_const _ hs,mixture_apply]
  exact sub_le_sub_left (sub_nonneg.mp (ent_nonneg (f := fun i => markovApply T (M i) f x)
    (fun i hi => (h i hi).step_nn hf hx))) _

theorem mix_decays (h : ∀ i ∈ S, Rev T (M i)) (hs : S.Nonempty) (hc : 0 < C)
    (hat : ∀ f : X → ℝ, (∀ x ∈ T, 0 ≤ f x) →
      ent T f ≤ C * ∑ i ∈ S, (ent T f - ent T (markovApply T (M i) f))) :
    Decays T (uniform S M) (1/(C*S.card)) := by
  intro f hf
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hl : 1/(C*S.card)*ent T f ≤ ent T f - ent T (markovApply T (uniform S M) f) := by
    refine le_trans ?_ (mix_loss h hs hf)
    unfold finE
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right (hat f hf) hp.le]
  linarith only [hl]

end Rising.Rev
end
end


/-! ## ParallelMixing -/
section
/-! # Logarithmically many rounds of parallel component resampling -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Parallel
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ x y : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {U A B : Finset V} {q m d : ℕ} {t : ℝ}

open Potts.WSK

/-- With the short rule, toss independent fair coins for singleton and
two-vertex components. Both orientations of an edge index the same coin
average. Its second application preserves the first uniform draw in law.
The full rule samples uniformly conditional on the two-color support and
the labels off that support. -/
def update (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (short : Bool) (p : ℕ × ℕ) : (V → ℕ) → (V → ℕ) → ℝ :=
  if short then Bits.kernel (Switch.step G L p) (Charge.atoms G univ)
  else Rev.project (Ω G L) (Switch.tag p)

def kernel (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (q : ℕ) (short : Bool) := Rev.uniform (wskPairs q) (update G L short)

def rounds (q : ℕ) := 4 * (4+(q:ℝ)) * (constant q * (wskPairs q).card)

lemma pairs (hq : 2 ≤ q) : (wskPairs q).Nonempty :=
  ⟨(0,1),mem_wskPairs.mpr ⟨by omega,by exact hq,by decide⟩⟩

lemma rounds_pos (hq : 2 ≤ q) : 0 < rounds q := by
  have h : 0 < (wskPairs q).card := card_pos.mpr (pairs hq)
  have hp := zero_lt_one.trans_le (constant_one q)
  unfold rounds
  positivity

lemma update_rev (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (short : Bool) (p : ℕ × ℕ) : Rev (Ω G L) (update G L short p) := by
  cases short
  · exact Rev.projection _ _
  · exact (Switch.family G L p).reversible _

theorem decays (hq : ∀ i, L i ⊆ range q) (hq' : 2 ≤ q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) (hT : (Ω G L).Nonempty) (short : Bool) :
    Rev.Decays (Ω G L) (kernel G L q short) (1/(constant q * (wskPairs q).card)) := by
  apply Rev.mix_decays (fun p _ => update_rev G L short p) (pairs hq') (zero_lt_one.trans_le (constant_one q))
  intro f hf
  cases short
  · simp only [update,Bool.false_eq_true,if_false,Rev.project_apply]
    exact colorwise_full hq hq' hL hT hf
  · refine (colorwise hq hq' hL hT hf).trans_eq ?_
    congr 1
    apply sum_congr rfl
    intro p _
    have h := Bits.ent_congr (T := Ω G L) (fun x hx =>
      (Switch.family G L p).action (Charge.atoms G univ) hx f)
    exact congrArg (ent (Ω G L) f - ·) h.symm

theorem mixing [Nonempty V] (hq : ∀ i, L i ⊆ range q) (hq' : 2 ≤ q)
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) {N : ℕ}
    (hN : rounds q * Real.log (Fintype.card V/δ) ≤ N)
    (hx : x ∈ Ω G L) (short : Bool) :
    tvDist (Ω G L) (markovPow (Ω G L) (kernel G L q short) N x) ≤ δ := by
  have hp : 0 < q := by omega
  have hc : ((Ω G L).card:ℝ) ≤ (q:ℝ)^Fintype.card V := by
    rw [← show pinned G L univ x = Ω G L by simp [pinned]]
    exact pin_size (fun i _ => (card_le_card (hq i)).trans_eq (card_range _)) hp card_univ.le
  have hr : Rev (Ω G L) (kernel G L q short) :=
    Rev.mix (fun p _ => update_rev G L short p) (pairs hq')
  have h₁ := zero_lt_one.trans_le (constant_one q)
  have h₂ := card_pos.mpr (pairs hq')
  exact hr.point_bound (decays hq hq' hL ⟨x,hx⟩ short) hx Fintype.card_pos hp hc
    (by positivity) hδ hδ' hN

end Rising.Parallel
end
end


/-! ## WSK -/
section
/-! # Identification with the Wang–Swendsen–Kotecký transition matrix -/

open Finset ColoringFiveQuarters Endpoint.Pinning Optimal
noncomputable section
namespace Rising.Parallel
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {σ x y : V → ℕ} {i j k : V}
  {f : (V → ℕ) → ℝ} {U A B : Finset V} {q m d : ℕ} {t : ℝ}

open Potts.WSK

omit [Fintype V] [DecidableEq V] in
lemma tag_spec (p : ℕ × ℕ) (x y : V → ℕ) :
    Switch.tag p y = Switch.tag p x ↔
      ∀ v, if x v = p.1 ∨ x v = p.2 then (y v = p.1 ∨ y v = p.2) else y v = x v := by
  rw [funext_iff]
  apply forall_congr'
  intro v
  simp only [Switch.tag,Switch.tone]
  split_ifs <;> grind

lemma full_eq (hx : x ∈ Ω G (unifList q)) (y : V → ℕ) :
    kernel G (unifList q) q false x y = wskKernel G q x y := by
  unfold kernel Rev.uniform finE wskKernel
  rw [card_wskPairs]
  congr 1
  apply sum_congr rfl
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_wskPairs.mp hp
  have he : (Ω G (unifList q)).filter (fun z => Switch.tag p z = Switch.tag p x) =
      fiber G q x p.1 p.2 := by
    ext z
    rw [mem_filter,mem_fiber,tag_spec]
  rw [pairKernel_eq_fiber hx h₃.ne h₁ h₂ y]
  simp only [update,Bool.false_eq_true,if_false,Rev.project,he]

theorem wsk_logarithmic [Nonempty V] (hq : G.maxDegree + 1 ≤ q) (hq' : 2 ≤ q)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) {N : ℕ}
    (hN : rounds q * Real.log (Fintype.card V/δ) ≤ N)
    (hx : x ∈ Ω G (unifList q)) :
    tvDist (Ω G (unifList q)) (markovPow (Ω G (unifList q)) (wskKernel G q) N x) ≤ δ := by
  rw [← tv_congr (fun _ hx y _ => full_eq hx y) N hx]
  apply mixing _ hq' _ hδ hδ' hN hx false
  · exact fun _ => Subset.rfl
  · intro i
    simpa [unifList] using (Nat.succ_le_succ (G.degree_le_maxDegree i)).trans hq

end Rising.Parallel
end
end


/-! ## Cleaning -/
section
/-! # Repairing all conflicts touching the live set at one spare -/

open ColoringFiveQuarters
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

omit [DecidableEq V] in
lemma free (hq : G.maxDegree + 1 ≤ q) (x : V → ℕ) (i : V) :
    ∃ a ∈ range q, ∀ j, G.Adj i j → x j ≠ a := by
  have h := availCard_ge_sub_degree G (unifList q) x i
  simp only [availCard, unifList, card_range] at h
  have := G.degree_le_maxDegree i
  have ha : 0 < (avail G (unifList q) x i).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp ha
  exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩

lemma improve (hB : 0 < B) (h1 : B ≤ 1) (hq : G.maxDegree + 1 ≤ q)
    (hx : x ∈ pin q s σ) (hc : ¬Clean G s x) :
    ∃ i ∈ s, ∃ y ∈ pin q s σ, y ∈ pin q {i} x ∧ (law G hB).w x ≤ B * (law G hB).w y := by
  unfold Clean at hc
  push Not at hc
  obtain ⟨i,hi,j,hij,he⟩ := hc
  obtain ⟨a,ha,hfree⟩ := free hq x i
  exact ⟨i,hi,_,change_mem hi hx ha,change_mem (mem_singleton_self i)
    (own (mem_filter.mp hx).1 _) ha,
    (fresh_weight hB h1 (mem_filter.mp hx).1 ha hfree).2 ⟨j,hij,he⟩⟩

lemma repair (hq : G.maxDegree + 1 ≤ q) (hB : 0 < B) (h1 : B ≤ 1)
    (hf : ∀ x ∈ pin q s σ, 0 ≤ f x) (hx : x ∈ pin q s σ) (hu : u ⊆ s) :
    ∃ y ∈ pin q s σ, Clean G u y ∧ (law G hB).w x ≤ (law G hB).w y ∧
      (law G hB).w x * hell (f x) (f y) ≤ 9^u.card * (4 * energy (law G hB) q s σ f) := by
  let μ := law G hB
  have hD := energy_nn μ hf
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨x,hx,by simp [Clean],le_rfl,?_⟩
    change μ.w x * hell (f x) (f x) ≤ (9:ℝ)^((∅:Finset V).card) * (4 * energy μ q s σ f)
    simp only [hell,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  | @insert i u hi ih =>
    obtain ⟨his,hus⟩ := insert_subset_iff.mp hu
    obtain ⟨y,hy,hc,hle,hstep⟩ := ih hus
    obtain ⟨a,ha,hfree⟩ := free hq y i
    have hz := change_mem his hy ha
    have hw := (fresh_weight hB h1 (mem_filter.mp hy).1 ha hfree).1
    refine ⟨update y i a,hz,?_,hle.trans hw,?_⟩
    · intro j hj k hjk
      rcases mem_insert.mp hj with rfl | hj
      · rw [update_self,update_of_ne hjk.ne.symm]
        exact hfree k hjk
      · have hji : j ≠ i := by rintro rfl; contradiction
        rw [update_of_ne hji]
        by_cases he : k = i
        · subst k
          rw [update_self]
          exact (hfree j hjk.symm).symm
        · rw [update_of_ne he]
          exact hc j hj k hjk
    · have hp := one_step μ his hf hy hz (fun j hj => (update_of_ne hj _ _).symm)
        (μ.pos x).le hle (hle.trans hw)
      have h₁ := le_mul_of_one_le_left (b := 4 * energy μ q s σ f) (by positivity)
        (one_le_pow₀ (n := u.card) (by norm_num : (1:ℝ) ≤ 9))
      rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
      change μ.w x * hell (f x) (f y) ≤ 9^u.card * (4 * energy μ q s σ f) at hstep
      change μ.w x * hell (f x) (f (update y i a)) ≤ 9 * (9^u.card * (4 * energy μ q s σ f))
      linarith only [hstep,hp,h₁,hD,mul_le_mul_of_nonneg_left
        (hell_triangle (f x) (f y) (f (update y i a))) (μ.pos x).le]

end Rising.Low
end
end


/-! ## BoundaryGraph -/
section
/-! # Clean configurations are proper on the graph of edges meeting the live set -/

open ColoringFiveQuarters Endpoint.Pinning
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def touching (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ (i ∈ s ∨ j ∈ s)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance touchingDec (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    DecidableRel (touching G s).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj i j ∧ (i ∈ s ∨ j ∈ s)))

lemma clean_pin :
    x ∈ pinned (touching G s) (unifList q) s σ ↔ x ∈ pin q s σ ∧ Clean G s x := by
  rw [pinned,mem_filter,mem_Ω_iff,pin,mem_filter]
  constructor
  · rintro ⟨⟨hc,hp⟩,he⟩
    exact ⟨⟨in_space.mpr hc,he⟩,fun i hi j hij => (hp i j ⟨hij,Or.inl hi⟩).symm⟩
  · rintro ⟨⟨hc,he⟩,hp⟩
    refine ⟨⟨in_space.mp hc,fun i j h => ?_⟩,he⟩
    rcases h.2 with hi | hj
    · exact (hp i hi j h.1).symm
    · exact hp j hj i h.1.symm

lemma proper_paths (hq : G.maxDegree + 1 ≤ q)
    (hx : x ∈ pin q s σ) (hc : Clean G s x) (hy : y ∈ pin q s σ) (hd : Clean G s y)
    (hr : 0 < r) (hD : 0 ≤ D)
    (step : ∀ x ∈ pin q s σ, Clean G s x → ∀ y ∈ pin q s σ, Clean G s y →
      Root.Move G s G.Adj x y → r * hell (f x) (f y) ≤ D) :
    r * hell (f x) (f y) ≤ (25:ℝ)^s.card * D := by
  have hL (i : V) : (touching G s).degree i + 1 ≤ (unifList q i).card := by
    have H : touching G s ≤ G := fun _ _ he => he.1
    simpa [unifList] using (Nat.succ_le_succ ((SimpleGraph.degree_le_of_le (v := i) H).trans
      (G.degree_le_maxDegree i))).trans hq
  let T := pinned (touching G s) (unifList q) s σ
  have hm (x) (hx : x ∈ T) (y) (hy : y ∈ T) (h : Root.Move (touching G s) s G.Adj x y) :
      |Real.sqrt (f x) - Real.sqrt (f y)| ≤ Real.sqrt (D/r) := by
    obtain ⟨hx,hc⟩ := clean_pin.mp hx
    obtain ⟨hy,hd⟩ := clean_pin.mp hy
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,le_div_iff₀ hr,mul_comm]
    apply step _ hx hc _ hy hd
    rcases h with h' | ⟨i,hi,j,hj,hij,hx',hy',_,hrest⟩
    · exact Or.inl h'
    · exact Or.inr ⟨i,hi,j,hj,hij,hx',hy',hij,hrest⟩
  have h := Root.paths (f := fun x => Real.sqrt (f x)) hL (fun _ _ _ _ h _ _ => h.1)
    (Real.sqrt_nonneg (D/r)) hm (clean_pin.mpr ⟨hx,hc⟩) (clean_pin.mpr ⟨hy,hd⟩)
  have he := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [mul_pow,Real.sq_sqrt (div_nonneg hD hr.le),← pow_mul,mul_comm s.card,pow_mul,
    show (5:ℝ)^2 = 25 by norm_num] at he
  unfold hell
  refine (mul_le_mul_of_nonneg_left he hr.le).trans_eq ?_
  field_simp

end Rising.Low
end
end


/-! ## MixedCharge -/
section
/-! # A single local charge for one-site and pair resampling -/

open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

open Optimal (smallDiff)

def refresh (ν : Mass (V → ℕ)) (q : ℕ) (a : Finset V) (f : (V → ℕ) → ℝ)
    (x : V → ℕ) := E ν (pin q a x) f

def gap (ν : Mass (V → ℕ)) (q : ℕ) (a : Finset V) (f : (V → ℕ) → ℝ)
    (x : V → ℕ) := smallDiff (f x) (refresh ν q a f x)

def charge (G : SimpleGraph V) [DecidableRel G.Adj] (ν : Mass (V → ℕ))
    (q : ℕ) (η : ℝ) (f : (V → ℕ) → ℝ) (i : V) (x : V → ℕ) :=
  gap ν q {i} f x + η * ∑ j ∈ G.neighborFinset i, gap ν q {i,j} f x

def load (G : SimpleGraph V) [DecidableRel G.Adj] (ν : Mass (V → ℕ))
    (q : ℕ) (η : ℝ) (f : (V → ℕ) → ℝ) (s : Finset V) (σ : V → ℕ) :=
  Z ν (pin q s σ) * ∑ i ∈ s, E ν (pin q s σ) (charge G ν q η f i)

lemma gap_sqrt (ν : Mass (V → ℕ)) (hf : ∀ x ∈ space V q, 0 ≤ f x)
    (a : Finset V) (hx : x ∈ space V q) : hell (f x) (refresh ν q a f x) ≤ gap ν q a f x :=
  diff_lower ν (fun _ hy => hf _ (mem_filter.mp hy).1) (own hx a)

lemma gap_nn (ν : Mass (V → ℕ)) (hf : ∀ x ∈ space V q, 0 ≤ f x)
    (a : Finset V) (hx : x ∈ space V q) : 0 ≤ gap ν q a f x :=
  (hell_nn _ _).trans (gap_sqrt ν hf a hx)

lemma singleton_le (G : SimpleGraph V) [DecidableRel G.Adj] (ν : Mass (V → ℕ))
    (hη : 0 ≤ η) (hf : ∀ x ∈ space V q, 0 ≤ f x) (i : V) (hx : x ∈ space V q) :
    gap ν q {i} f x ≤ charge G ν q η f i x :=
  le_add_of_nonneg_right (mul_nonneg hη (sum_nonneg fun _ _ => gap_nn ν hf _ hx))

lemma charge_nn (G : SimpleGraph V) [DecidableRel G.Adj] (ν : Mass (V → ℕ))
    (hη : 0 ≤ η) (hf : ∀ x ∈ space V q, 0 ≤ f x) (i : V) (hx : x ∈ space V q) :
    0 ≤ charge G ν q η f i x := (gap_nn ν hf _ hx).trans (singleton_le G ν hη hf i hx)

lemma energy_le (G : SimpleGraph V) [DecidableRel G.Adj] (ν : Mass (V → ℕ))
    (hη : 0 ≤ η) (hf : ∀ x ∈ space V q, 0 ≤ f x) (s : Finset V) (σ : V → ℕ) :
    energy ν q s σ f ≤ load G ν q η f s σ := by
  unfold energy load
  apply mul_le_mul_of_nonneg_left _ (Z_nn _ _)
  apply sum_le_sum
  intro i hi
  rw [← site_diff ν hi]
  exact E_mono _ _ fun _ hx => singleton_le G ν hη hf i (mem_filter.mp hx).1

lemma load_nn (G : SimpleGraph V) [DecidableRel G.Adj] (ν : Mass (V → ℕ))
    (hη : 0 ≤ η) (hf : ∀ x ∈ space V q, 0 ≤ f x) (s : Finset V) (σ : V → ℕ) :
    0 ≤ load G ν q η f s σ :=
  (energy_nn ν (fun _ hx => hf _ (mem_filter.mp hx).1)).trans (energy_le G ν hη hf s σ)

lemma pair_point (ν : Mass (V → ℕ)) (hη : 0 ≤ η) (hf : ∀ x ∈ space V q, 0 ≤ f x)
    (hi : i ∈ s) (he : G.Adj i j) (hx : x ∈ pin q s σ) :
    η * ν.w x * hell (f x) (refresh ν q {i,j} f x) ≤ load G ν q η f s σ := by
  have hx' := (mem_filter.mp hx).1
  have h (i : V) (_ : i ∈ s) (x) (hx : x ∈ pin q s σ) :=
    charge_nn G ν hη hf i (mem_filter.mp hx).1
  have hp : η * hell (f x) (refresh ν q {i,j} f x) ≤ charge G ν q η f i x := by
    refine le_add_of_nonneg_of_le (gap_nn ν hf _ hx') ?_
    exact mul_le_mul_of_nonneg_left ((gap_sqrt ν hf _ hx').trans (single_le_sum
      (fun j _ => gap_nn ν hf {i,j} hx') ((G.mem_neighborFinset i j).mpr he))) hη
  rw [mul_comm η,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (ν.pos x).le).trans ((atom_le ν (h i hi) hx).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun i => E ν (pin q s σ) (charge G ν q η f i))
      (fun k hk => E_nonneg ν _ (h k hk)) hi) (Z_nn _ _)

lemma pair_step (ν : Mass (V → ℕ)) (hη : 0 ≤ η) (hf : ∀ x ∈ space V q, 0 ≤ f x)
    (hi : i ∈ s) (he : G.Adj i j) (hx : x ∈ pin q s σ) (hy : y ∈ pin q s σ)
    (hxy : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (hr : 0 ≤ r) (hrx : r ≤ ν.w x) (hry : r ≤ ν.w y) :
    η * r * hell (f x) (f y) ≤ 4 * load G ν q η f s σ := by
  have hyx : y ∈ pin q {i,j} x := by
    refine mem_filter.mpr ⟨(mem_filter.mp hy).1,fun k hk => ?_⟩
    simp only [mem_insert,mem_singleton,not_or] at hk
    exact (hxy k hk.1 hk.2).symm
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrx hη)
    (hell_nn _ _)).trans (pair_point ν hη hf hi he hx)
  have h₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hry hη)
    (hell_nn _ _)).trans (pair_point ν hη hf hi he hy)
  have eq : refresh ν q {i,j} f y = refresh ν q {i,j} f x := by rw [refresh,refresh,pin_swap hyx]
  rw [eq,hell_swap (f y)] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left
    (hell_triangle (f x) (refresh ν q {i,j} f x) (f y)) (mul_nonneg hη hr)]

end Rising.Low
end
end


/-! ## Bridge -/
section
/-! # One monochromatic edge suffices to implement a legal exchange -/

open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma bridge_weight {a' : ℕ} (hB : 0 < B) (h1 : B ≤ 1)
    (hx : x ∈ space V q) (ha : a' ∈ range q) (had : G.Adj i j)
    (he : x j = a') (hf : ∀ k, G.Adj i k → k ≠ j → x k ≠ a') :
    B * (law G hB).w x ≤ (law G hB).w (update x i a') := by
  have hy := change_mem (mem_singleton_self i) (own hx _) ha
  rw [factor_single G hB (own hx {i}),factor_single G hB hy,update_self]
  have hs : score B (G.neighborFinset i) x a' = B := by
    unfold score
    rw [← mul_prod_erase _ _ ((G.mem_neighborFinset _ _).mpr had)]
    have hrest : ∏ k ∈ (G.neighborFinset i).erase j, edgeAt B a' (x k) = 1 := by
      apply prod_eq_one
      intro k hk
      obtain ⟨hk,hki⟩ := mem_erase.mp hk
      exact if_neg (hf k ((G.mem_neighborFinset ..).mp hki) hk).symm
    rw [hrest,he,edgeAt,if_pos rfl,mul_one]
  rw [hs,mul_left_comm,mul_comm B]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hB.le (score_le hB h1 _ _ _)) (by positivity)

lemma via_single (hB : 0 < B) (h1 : B ≤ 1)
    (hf : ∀ x ∈ space V q, 0 ≤ f x)
    (hi : i ∈ s) (hj : j ∈ s) (hx : x ∈ pin q s σ) (hy : y ∈ pin q s σ)
    (hc : Clean G s y) (he : Root.Exchange G univ x y i j)
    (hr : 0 ≤ r) (hrx : r ≤ (law G hB).w x) (hry : r ≤ (law G hB).w y) :
    B*r * hell (f x) (f y) ≤ 16 * energy (law G hB) q s σ f := by
  obtain ⟨_,_,had,_,heq,hxy⟩ := he
  let z := update x i (y i)
  have ha := in_space.mp (mem_filter.mp hy).1 i
  have hz : z ∈ pin q s σ := change_mem hi hx ha
  have he (k) (hk : k ≠ j) : z k = y k := by
    by_cases e : k = i
    · subst k; simp [z]
    · rw [show z k = x k from update_of_ne e _ _]
      exact hxy _ (mem_univ _) e hk
  have hfree (k) (had' : G.Adj i k) (hk : k ≠ j) : x k ≠ y i := by
    rw [hxy k (mem_univ _) had'.ne.symm hk]
    exact hc i hi k had'
  have hzr : B*r ≤ (law G hB).w z :=
    (mul_le_mul_of_nonneg_left hrx hB.le).trans
      (bridge_weight hB h1 (mem_filter.mp hx).1 ha had heq hfree)
  have hf' (x) (hx : x ∈ pin q s σ) := hf x (mem_filter.mp hx).1
  have hle := mul_le_of_le_one_left hr h1
  have h₁ := one_step (law G hB) hi hf' hx hz (fun _ h => (update_of_ne h _ _).symm)
    (mul_nonneg hB.le hr) (hle.trans hrx) hzr
  have h₂ := one_step (law G hB) hj hf' hz hy he (mul_nonneg hB.le hr) hzr (hle.trans hry)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (hell_triangle (f x) (f z) (f y))
    (mul_nonneg hB.le hr)]

end Rising.Low
end
end


/-! ## JointPath -/
section
/-! # The combined scale B + η in a pinned region -/

open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def combined (G : SimpleGraph V) [DecidableRel G.Adj] (ν : Mass (V → ℕ))
    (q : ℕ) (B η : ℝ) (f : (V → ℕ) → ℝ) (s : Finset V) (σ : V → ℕ) :=
  2/(B+η) * load G ν q η f s σ

lemma energy_combined (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B) (h1 : B ≤ 1)
    (hη : 0 ≤ η) (hu : η ≤ 1) (hf : ∀ x ∈ space V q, 0 ≤ f x) (s : Finset V) (σ : V → ℕ) :
    energy (law G hB) q s σ f ≤ combined G (law G hB) q B η f s σ := by
  refine (energy_le G _ hη hf _ _).trans ?_
  exact le_mul_of_one_le_left (load_nn G _ hη hf _ _)
    ((one_le_div (by positivity)).mpr (by linarith only [h1,hu]))

lemma clean_step (hB : 0 < B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hf : ∀ x ∈ space V q, 0 ≤ f x)
    (hx : x ∈ pin q s σ) (hy : y ∈ pin q s σ) (hc : Clean G s y) (he : Root.Move G s G.Adj x y)
    (hr : 0 ≤ r) (hrx : r ≤ (law G hB).w x) (hry : r ≤ (law G hB).w y) :
    r * hell (f x) (f y) ≤ 10 * combined G (law G hB) q B η f s σ := by
  have hf' (x) (hx : x ∈ pin q s σ) := hf x (mem_filter.mp hx).1
  have hn := energy_nn (law G hB) hf'
  rcases he with ⟨i,hi,h⟩ | ⟨i,hi,j,hj,hij,h⟩
  · linarith only [one_step (law G hB) hi hf' hx hy h hr hrx hry,hn,
      energy_combined G hB h1 hη hu hf s σ]
  · have hs := via_single hB h1 hf hi hj hx hy hc h hr hrx hry
    have hp := pair_step (law G hB) hη hf hi hij hx hy
      (fun k => h.2.2.2.2.2 k (mem_univ _)) hr hrx hry
    rw [combined,← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hs,hp,energy_le G (law G hB) hη hf s σ]

def pathPrice (m : ℕ) := (8:ℝ)*9^m + 20*25^m

lemma path_pos (m : ℕ) : 0 < pathPrice m := by unfold pathPrice; positivity

theorem anchors (hq : G.maxDegree + 1 ≤ q) (hB : 0 < B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hσ : σ ∈ space V q) (hs : s.card ≤ m) (hf : ∀ x ∈ space V q, 0 ≤ f x) :
    ∃ z ∈ pin q s σ, ∀ x ∈ pin q s σ,
      (law G hB).w x * hell (f x) (f z) ≤
      pathPrice m * combined G (law G hB) q B η f s σ := by
  let μ := law G hB
  let D := combined G μ q B η f s σ
  have hf' (x) (hx : x ∈ pin q s σ) := hf x (mem_filter.mp hx).1
  have he : energy μ q s σ f ≤ D := energy_combined G hB h1 hη hu hf s σ
  have hD := (energy_nn μ hf').trans he
  obtain ⟨z,hz,hcz,_,_⟩ := repair hq hB h1 hf' (own hσ s) Subset.rfl
  refine ⟨z,hz,fun x hx => ?_⟩
  obtain ⟨y,hy,hcy,_,hxy⟩ := repair hq hB h1 hf' hx Subset.rfl
  have hyz : μ.w x * hell (f y) (f z) ≤ (25:ℝ)^s.card * (10*D) := by
    apply proper_paths hq hy hcy hz hcz (μ.pos x) (by positivity)
    exact fun v hv hc w hw hd hm => clean_step hB h1 hη hu hf hv hw hd hm (μ.pos x).le
      (clean_max hB h1 hv hc hx) (clean_max hB h1 hw hd hx)
  have h₁ : μ.w x * hell (f x) (f y) ≤ (9:ℝ)^m*(4*D) :=
    hxy.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hs)
      (mul_le_mul_of_nonneg_left he (by norm_num)) (mul_nonneg (by norm_num)
        (energy_nn _ hf')) (by positivity))
  have h₂ := hyz.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs)
    (by positivity))
  change μ.w x * hell (f x) (f z) ≤ pathPrice m * D
  unfold pathPrice
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (hell_triangle (f x) (f y) (f z)) (μ.pos x).le]

end Rising.Low
end
end


/-! ## Rare -/
section
/-! # Rare atoms are paid for by improving one conflicting vertex

The argument of Thermal.Small applies to any energy dominating the cost
of the single-site moves. The new anchor estimate supplies that energy. -/

open Optimal (smallDiff)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def meanPrice (Q m : ℕ) := (2 + 2 * (Q:ℝ)^m) * pathPrice m
def atomPrice (Q m : ℕ) :=
  (20 + 4*(Q:ℝ)^m) * meanPrice Q m +
    (((Q*m:ℕ):ℝ) + 1) * (1 + 4*((Q:ℝ)^m * meanPrice Q m))

lemma atom_nn (Q m : ℕ) : 0 ≤ atomPrice Q m := by
  unfold atomPrice meanPrice pathPrice
  positivity

lemma atom (hB : 0 < B) (h1 : B ≤ 1) (hq : G.maxDegree + 1 ≤ q)
    (hΔ : G.maxDegree ≤ Q) (hs : s.card ≤ m) (hf : ∀ x ∈ pin q s σ, 0 ≤ f x)
    (hmean : 0 < E (law G hB) (pin q s σ) f) (hx : x ∈ pin q s σ)
    (hcard : ((pin q s σ).card : ℝ) ≤ (Q : ℝ)^m)
    {D' : ℝ} (hen : energy (law G hB) q s σ f ≤ D')
    (hhell : ∀ x ∈ pin q s σ, (law G hB).w x * hell (f x) (E (law G hB) (pin q s σ) f)
      ≤ meanPrice Q m * D') :
    (law G hB).w x * smallDiff (f x) (E (law G hB) (pin q s σ) f) ≤ atomPrice Q m * D' := by
  let ν := law G hB
  let T := pin q s σ
  let M := E ν T f
  let D := D'
  let N := (Q : ℝ)^m
  let H := meanPrice Q m
  let d := Q*m
  have hD : 0 ≤ D := (energy_nn ν hf).trans hen
  have hH : 0 ≤ H := by unfold H meanPrice pathPrice; positivity
  have hn : 1 ≤ N := le_trans (by exact_mod_cast
    (show 1 ≤ (pin q s σ).card from card_pos.mpr ⟨x,hx⟩)) hcard
  have hxw := (ν.pos x).le
  have hft := hf x hx
  have hl : ν.w x * hell (f x) M ≤ H*D := hhell _ hx
  have hd' : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  let A := 20 + 4 * N
  have hA : 0 ≤ A := by unfold A; positivity
  have low (hle : smallDiff (f x) M ≤ A * hell (f x) M) :
      ν.w x * smallDiff (f x) M ≤ atomPrice Q m * D := by
    calc
      _ ≤ ν.w x * (A * hell (f x) M) := mul_le_mul_of_nonneg_left hle hxw
      _ ≤ A * (H * D) := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hl hA
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (show 0 ≤ ((d : ℝ)+1)*(1+4*(N*H)) by positivity)) hD
  by_cases hgood : Clean G s x
  · have hcap := cap_ratio (show 0 ≤ (1:ℝ) by norm_num) hx hf hcard
      (fun y hy => by rw [one_mul]; exact clean_max hB h1 hx hgood hy)
    rw [mul_one] at hcap
    exact low (diff_bounded hmean hft hn hcap)
  obtain ⟨i,hi,y,hy,hyx,hw⟩ := improve hB h1 hq hx hgood
  let a := P ν q i f x
  by_cases ha : 0 < a
  case neg =>
    have hfib := fiber_nonneg hi hf hx
    have hx' := own (mem_filter.mp hx).1 {i}
    have hz : f x = 0 := hft.eq_or_lt.elim Eq.symm fun h' =>
      False.elim (ha (mean_pos ν _ ⟨x,hx'⟩ hfib ⟨x,hx',h'⟩))
    refine low (diff_bounded hmean hft hn ?_)
    rw [hz]
    exact mul_nonneg (zero_le_one.trans hn) hmean.le
  have hcap := cap_ratio (pow_nonneg hB.le d) hx hf hcard
    (fun z hz => weight_ratio hB h1 hΔ hs hz hx)
  have hrare := diff_rare hmean hft ha hn hB
    hcap
  have haH : ν.w x * (hell a M / B) ≤ N * (H*D) :=
    heavy_mean ν hi hx hf hB ⟨y,hyx,hw⟩ (sum_cap hcard (mul_nonneg hH hD) hhell)
  have had : ν.w x * smallDiff (f x) a ≤ D := (edge_diff ν hi hf hx).trans hen
  change ν.w x * smallDiff (f x) M ≤ (A*H + ((d:ℝ)+1)*(1+4*(N*H)))*D
  refine (mul_le_mul_of_nonneg_left hrare hxw).trans ?_
  change ν.w x * (A * hell (f x) M + ((d:ℝ)+1) * (smallDiff (f x) a + 4*(hell a M/B))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hA,
    mul_le_mul_of_nonneg_left had (by positivity : 0 ≤ (d:ℝ)+1),
    mul_le_mul_of_nonneg_left haH (by positivity : 0 ≤ (d:ℝ)+1)]

end Rising.Low
end
end


/-! ## SmallMixed -/
section
/-! # A bounded set with one spare and a mixture of singles and pairs -/

open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def Pays (ν : Mass (V → ℕ)) (q : ℕ) (f : (V → ℕ) → ℝ) (J : V → (V → ℕ) → ℝ)
    (s : Finset V) (σ : V → ℕ) (C : V → ℝ) :=
  ent ν (pin q s σ) f ≤ ∑ i ∈ s, C i * E ν (pin q s σ) (J i)

def smallPrice (q m : ℕ) := (q:ℝ)^m * atomPrice q m * 2
lemma small_nn (q m : ℕ) : 0 ≤ smallPrice q m :=
  mul_nonneg (mul_nonneg (by positivity) (atom_nn _ _)) (by norm_num)

theorem small (hB : 0 < B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hq : G.maxDegree + 1 ≤ q) (hσ : σ ∈ space V q)
    (hs : s.card ≤ m) (hf : ∀ x ∈ space V q, 0 ≤ f x) :
    Pays (law G hB) q f (charge G (law G hB) q η f) s σ (fun _ => smallPrice q m / (B+η)) := by
  let μ := law G hB
  let T := pin q s σ
  let D := combined G μ q B η f s σ
  have he : energy μ q s σ f ≤ D := energy_combined G hB h1 hη hu hf s σ
  have hf' (x) (hx : x ∈ T) : 0 ≤ f x := hf x (mem_filter.mp hx).1
  have hD := (energy_nn μ hf').trans he
  have ht := pin_ne hσ s
  have hcard := pin_card (by omega : 0 < q) le_rfl hs σ
  rw [Pays,← mul_sum]
  apply le_of_mul_le_mul_left _ (Z_pos μ T ht)
  suffices H : Z μ T * ent μ T f ≤ (q:ℝ)^m * atomPrice q m * D by
    refine H.trans_eq ?_
    unfold D combined load smallPrice
    ring
  by_cases hp : ∃ x ∈ T, 0 < f x
  · obtain ⟨z,hz,h⟩ := anchors hq hB h1 hη hu hσ hs hf
    have hh := anchor_bound hf' hcard (mul_nonneg (path_pos m).le hD) z hz h
    simp only [← mul_assoc] at hh
    rw [← E_diff μ ht,mul_assoc]
    refine sum_cap hcard (mul_nonneg (atom_nn _ _) hD) fun x hx => ?_
    exact atom hB h1 hq (by omega) hs hf' (mean_pos μ T ht hf' hp) hx hcard he hh
  · push Not at hp
    have hz (x) (hx : x ∈ T) := le_antisymm (hp x hx) (hf' x hx)
    have hzero : ent μ T f = 0 := by
      unfold ent
      rw [E_congr μ T (g := fun _ => Optimal.phi 0) (fun x hx => by rw [hz x hx]),
        E_congr μ T (g := fun _ => 0) hz,E_const μ T ht,E_const μ T ht,sub_self]
    rw [hzero,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (atom_nn _ _)) hD

end Rising.Low
end
end


/-! ## MassDelete -/
section
/-! # Weighted entropy deletion for fixed nonnegative local charges

A pair contribution can depend on a vertex outside the free set. Holding
the observable fixed makes averaging over the successive pins exact. -/

open Optimal (NoCut)
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

variable {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)} {C : Finset V → V → ℝ}
  {b : Finset V} {R D' : V → ℝ} {hB : 0 < B}

lemma average {Y : Type} [DecidableEq Y] (H : (V → ℕ) → Y)
    (h : ∀ x ∈ pin q s σ,
      let T := (pin q s σ).filter fun y => H y = H x
      ent μ T f ≤ ∑ i ∈ a, D' i * E μ T (J i)) :
    ent μ (pin q s σ) f - ent μ (pin q s σ) (given μ (pin q s σ) H f) ≤
      ∑ i ∈ a, D' i * E μ (pin q s σ) (J i) := by
  let T := pin q s σ
  rw [total_entropy]
  calc
    _ ≤ E μ T (fun x => ∑ i ∈ a, D' i * given μ T H (J i) x) := E_mono μ _ h
    _ = ∑ i ∈ a, D' i * E μ T (given μ T H (J i)) :=
      (weighted_mean μ T a D' (fun i => given μ T H (J i))).symm
    _ = _ := by simp only [T,E_given]

lemma step (hf : ∀ x ∈ pin q s σ, 0 ≤ f x) (hj' : ∀ i, ∀ x ∈ space V q, 0 ≤ J i x)
    (hEI : EI μ (pin q s σ) s R)
    (hr : ∀ i ∈ s, 0 ≤ R i) (hR : 1 < ∑ i ∈ s, R i)
    (hdrop : ∀ j ∈ s, ∑ i ∈ s.erase j, R i * C (s.erase i) j ≤
      ((∑ i ∈ s, R i) - 1) * C s j)
    (ih : ∀ i ∈ s, ∀ τ ∈ pin q s σ, Pays μ q f J (s.erase i) τ (C (s.erase i))) :
    Pays μ q f J s σ (C s) := by
  unfold Pays
  let T := pin q s σ
  let e := fun j => E μ T (J j)
  let p := fun i : V => ent μ T (given μ T (fun x => x i) f)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hR)
  calc
    _ ≤ ∑ i ∈ s, R i * (ent μ T f - p i) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
      exact sub_le_sub_left (hEI f hf) _
    _ ≤ ∑ i ∈ s, R i * ∑ j ∈ s.erase i, C (s.erase i) j * e j :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (average (fun y => y i) (fun τ hτ => by
          rw [pin_erase hτ i]; exact ih i hi τ hτ)) (hr i hi)
    _ = ∑ j ∈ s, (∑ i ∈ s.erase j, R i * C (s.erase i) j) * e j := by
      simp_rw [mul_sum, ← mul_assoc, sum_mul]
      refine sum_comm' fun i j => ?_
      simp only [mem_erase]
      tauto
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdrop j hj) (E_nonneg μ _ fun _ hx => hj' j _ (mem_filter.mp hx).1)


lemma split_pays (hs : s = a ∪ b) (hd : Disjoint a b)
    (hn : ∀ i ∈ a, ∀ j ∈ b, ¬ G.Adj i j)
    (hf : ∀ x ∈ pin q s σ, 0 ≤ f x)
    (ha : ∀ x ∈ pin q s σ, Pays (law G hB) q f J a x D')
    (hb : ∀ x ∈ pin q s σ, Pays (law G hB) q f J b x D') :
    Pays (law G hB) q f J s σ D' := by
  subst s
  rw [Pays,sum_union hd]
  have h (u : Finset V) (hs : u ⊆ a ∪ b)
      (hp : ∀ x ∈ pin q (a ∪ b) σ, Pays (law G hB) q f J u x D') :=
    average (μ := law G hB) (s := a ∪ b) (σ := σ) (q := q) (a := u) (f := f)
      (J := J) (D' := D') (outside u) (fun x hx => by rw [pin_fiber hs hx]; exact hp x hx)
  have h₃ := Thermal.Split.ent_pair hf (Thermal.Split.mean_pair (q := q) (hB := hB) (σ := σ) hn f)
  refine le_trans ?_ (add_le_add (h _ subset_union_left ha) (h _ subset_union_right hb))
  linarith only [h₃]

lemma mono (hj : ∀ i, ∀ x ∈ space V q, 0 ≤ J i x)
    (h : Pays μ q f J s σ D') (hle : ∀ i ∈ s, D' i ≤ R i) : Pays μ q f J s σ R :=
  le_trans h (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hle i hi) (E_nonneg μ _ fun _ hx => hj i _ (mem_filter.mp hx).1))

end Rising.Low
end
end


/-! ## StarPin -/
section
/-! # A lower bound on a color marginal with only one spare

Set the root to the requested color. Repair its live neighbors without
touching the root. The new configuration maximizes the weight on the
graph with the root deleted, for the prescribed star exterior. -/

open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def star (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (i : V) :=
  insert i (s.filter (G.Adj i))

omit [Fintype V] in
lemma star_sub (G : SimpleGraph V) [DecidableRel G.Adj] (hi : i ∈ s) : star G s i ⊆ s :=
  insert_subset hi (filter_subset _ _)

omit [DecidableEq V] in
lemma spare_one (hB : 0 < B) (hq : G.maxDegree + 1 ≤ q) : 1 ≤ spare G q B := by
  have h : (G.maxDegree:ℝ)+1 ≤ q := by exact_mod_cast hq
  unfold spare
  linarith only [h,mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) G.maxDegree)]

lemma star_size (hq : G.maxDegree + 1 ≤ q) (s : Finset V) (i : V) :
    (star G s i).card ≤ q :=
  (card_insert_le _ _).trans ((Nat.succ_le_succ (Projection.live_le G s i)).trans hq)

lemma extend_star (hq : G.maxDegree + 1 ≤ q) (hB : 0 < B) (h1 : B ≤ 1)
    (hi : i ∈ s) (hx : x ∈ pin q s σ) {c : ℕ} (hc : c ∈ range q) :
    ∃ z ∈ pin q (star G s i) x, z i = c ∧
      ∀ y ∈ pin q (star G s i) x,
        boundary G B s σ i c * (law G hB).w y ≤ (law G hB).w z := by
  let u := s.filter (G.Adj i)
  let A := star G s i
  let v := update x i c
  have hv : v ∈ pin q A x := change_mem (mem_insert_self ..) (own (mem_filter.mp hx).1 _) hc
  obtain ⟨z,hz,hclean,_,_⟩ := repair hq hB h1 (f := fun _ => 0) (fun _ _ => le_rfl)
    (own (mem_filter.mp hv).1 u) Subset.rfl
  have hi' : i ∉ u := by simp [u]
  have hzi : z i = c := ((mem_filter.mp hz).2 i hi').trans (update_self ..)
  have hzA : z ∈ pin q A x := by
    refine mem_filter.mpr ⟨(mem_filter.mp hz).1,fun j hj => ?_⟩
    exact ((mem_filter.mp hz).2 j (fun h => hj (mem_insert_of_mem h))).trans ((mem_filter.mp hv).2 j hj)
  have hz' : z ∈ pin q s σ := by
    rw [← pin_fiber (star_sub G hi) hx] at hzA
    exact (mem_filter.mp hzA).1
  have hmax : Clean (inside G {i}ᶜ) A z := by
    intro j hj k hk
    rcases mem_insert.mp hj with rfl | hj
    · exact False.elim ((mem_compl.mp hk.2.1) (by simp))
    · exact hclean j hj k hk.1
  have hs : score B u z c = 1 := by
    refine prod_eq_one fun j hj => ?_
    have h := hclean j hj i (mem_filter.mp hj).2.symm
    rw [hzi] at h
    exact if_neg h
  refine ⟨z,hzA,hzi,fun y hy => ?_⟩
  have hg := clean_max hB h1 hzA hmax hy
  rw [factor_single G hB (own (mem_filter.mp hy).1 {i}),
    factor_single G hB (own (mem_filter.mp hzA).1 {i}), hzi,score_split G B c hi hz',hs,mul_one,
    mul_comm (boundary ..)]
  apply mul_le_mul_of_nonneg_right _ (boundary_bound G hB h1 _ _ _ _).1.le
  exact (mul_le_of_le_one_right (by positivity) (score_le hB h1 _ _ _)).trans hg

end Rising.Low
end
end


/-! ## StarDom -/
section
/-! # Uniform domination under arbitrary exterior assignments -/

open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma star_lower (hq : G.maxDegree + 1 ≤ q) (hB : 0 < B) (h1 : B ≤ 1)
    (hi : i ∈ s) (hx : x ∈ pin q s σ) {c : ℕ} (hc : c ∈ range q)
    {g : ℕ → ℝ} (hg : ∀ a ∈ range q, 0 ≤ g a) :
    boundary G B s σ i c * g c ≤
      (q:ℝ)^q * E (law G hB) (pin q (star G s i) x) (fun y => g (y i)) := by
  let μ := law G hB
  let T := pin q (star G s i) x
  let H := fun y : V → ℕ => g (y i)
  obtain ⟨z,hz,hzi,hw⟩ := extend_star hq hB h1 hi hx hc
  have ht : T.Nonempty := ⟨z,hz⟩
  have hH (y) (hy : y ∈ T) : 0 ≤ H y := hg _ (in_space.mp (mem_filter.mp hy).1 i)
  have hpoint := atom_le μ hH hz
  have hcard := pin_card (by omega : 0 < q) le_rfl (star_size hq s i) x
  have hb := sum_cap (μ := μ) (F := fun _ => boundary G B s σ i c * g c)
    hcard (mul_nonneg (Z_nn μ T) (E_nonneg μ T hH)) (fun y hy => by
      refine le_trans ?_ hpoint
      change μ.w y * (boundary G B s σ i c * g c) ≤ μ.w z * g (z i)
      rw [hzi,mul_left_comm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw _ hy) (hg _ hc))
  rw [E_const μ _ ht,mul_left_comm ((q:ℝ)^q)] at hb
  exact le_of_mul_le_mul_left hb (Z_pos μ T ht)

lemma marginal (hq : G.maxDegree + 1 ≤ q) (hB : 0 < B) (h1 : B ≤ 1)
    (hi : i ∈ s) (hσ : σ ∈ space V q) {c : ℕ} (hc : c ∈ range q)
    {g : ℕ → ℝ} (hg : ∀ a ∈ range q, 0 ≤ g a) :
    boundary G B s σ i c * g c ≤
      (q:ℝ)^q * E (law G hB) (pin q s σ) (fun y => g (y i)) := by
  let μ := law G hB
  let T := pin q s σ
  rw [← E_given μ T (outside (star G s i)),← E_smul]
  refine le_trans (E_const μ T (pin_ne hσ s) _).symm.le ?_
  apply E_mono
  intro x hx
  rw [given,pin_fiber (star_sub G hi) hx]
  exact star_lower hq hB h1 hi hx hc hg

def size (q : ℕ) := (q:ℝ) * (q+1:ℝ)

lemma dom (hq : G.maxDegree + 1 ≤ q) (hB : 0 < B) (h1 : B ≤ 1)
    (s : Finset V) (hσ : σ ∈ space V q) :
    Dom (law G hB) (pin q s σ) s (fun _ => Real.exp (3*size q)) := by
  intro i hi g hg h hh hconst
  let μ := law G hB
  let T := pin q s σ
  let M := E μ T (fun y => g (y i))
  have hn : 0 ≤ M := E_nonneg μ _ hg
  have hg' (a) (ha : a ∈ range q) : 0 ≤ g a := by
    simpa only [update_self] using hg _ (change_mem hi (own hσ _) ha)
  rw [← E_P μ hi σ q (fun x => g (x i) * h x),← E_smul]
  refine E_mono _ _ fun x hx => ?_
  rw [avg_mul G hB hi hx hconst]
  refine mul_le_mul_of_nonneg_right ?_ (hh x hx)
  rw [avg_eq G hB (mem_filter.mp hx).1]
  simp only [update_self]
  have hz := (spare_one hB hq).trans (norm_ge hB h1 x i)
  rw [div_le_iff₀ (zero_lt_one.trans_le hz)]
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le hn) hz)
  calc
    _ ≤ ∑ _a ∈ range q, (q:ℝ)^q*M := by
      refine sum_le_sum fun a ha => ?_
      rw [score_split G B a hi hx]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
        (boundary_bound G hB h1 _ _ _ _).1.le (score_le hB h1 _ _ _)) (hg' _ ha)).trans
        (marginal hq hB h1 hi hσ ha hg')
    _ = (q:ℝ)^(q+1)*M := by rw [sum_const,nsmul_eq_mul,card_range,pow_succ',mul_assoc]
    _ ≤ Real.exp (3*size q)*M := by
      apply mul_le_mul_of_nonneg_right _ hn
      have he : (q:ℝ) ≤ Real.exp q := by linarith only [Real.add_one_le_exp (q:ℝ)]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) he (q+1)).trans ?_
      rw [← Real.exp_nat_mul,Real.exp_le_exp,size,Nat.cast_succ]
      nlinarith only [show (0:ℝ) ≤ q by positivity,sq_nonneg (q:ℝ)]

end Rising.Low
end
end


/-! ## MassProjection -/
section
/-! # Projection rates uniform down to the zero-temperature limit -/

open Endpoint.Pinning (liveDeg)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def margin (q : ℕ) := 1 / (size q + 1)
def rate (q : ℕ) := (margin q)^2 / 32
def radius (q : ℕ) := ⌈2 / rate q⌉₊ + 1

lemma rate_pos (q : ℕ) : 0 < rate q := by unfold rate margin size; positivity

lemma radius_large (q : ℕ) : 2 ≤ rate q * ((radius q:ℝ)-1) := by
  rw [radius,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_comm]
  exact (div_le_iff₀ (rate_pos q)).mp (Nat.le_ceil _)

omit [DecidableEq V] in
lemma influence (hq : G.maxDegree + 1 ≤ q) (hB : 0 < B) (h1 : B ≤ 1) (s : Finset V) (i : V) :
    (1-B) * (liveDeg G s i:ℝ) / (spare G q B + (1-B)*(liveDeg G s i:ℝ)) ≤
      size q/(1+size q) := by
  have hq' : 0 < q := by omega
  have hs := spare_one hB hq
  have hs' := zero_lt_one.trans_le hs
  have hp : 0 ≤ size q := by unfold size; positivity
  have hu : 0 ≤ (1-B)*(liveDeg G s i:ℝ) := mul_nonneg (sub_nonneg.mpr h1) (by positivity)
  have hl : (1-B)*(liveDeg G s i:ℝ) ≤ size q := by
    refine (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [hB])).trans ?_
    have h := (Projection.live_le G s i).trans ((Nat.le_succ _).trans hq)
    exact ((Nat.cast_le (α := ℝ)).mpr h).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) q]))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_left hs hp]

theorem ei (hq : G.maxDegree + 1 ≤ q) (hB : 0 < B) (h1 : B ≤ 1)
    (s : Finset V) (hσ : σ ∈ space V q) :
    ∃ r, EI (law G hB) (pin q s σ) s r ∧ ∀ i ∈ s, rate q ≤ r i := by
  have hq' : 0 < q := by omega
  have hx : 0 < size q := by unfold size; positivity
  have hk : 0 < margin q := by unfold margin; positivity
  have hk1 : margin q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hxb : size q ≤ 1 / margin q - 1 := by rw [margin,one_div_one_div,add_sub_cancel_right]
  obtain ⟨α,ρ,m,M,t,hclip,hρ,hlo,_⟩ :=
    Optimal.exists_params hk hk1 hx.le hxb hx le_rfl
  have ha : ∀ _i ∈ s, 0 < α ∧ α ≤ 1 := fun _ _ => ⟨hclip.ha,hclip.ha1⟩
  have hr : ∀ _i ∈ s, 0 < ρ ∧ ρ ≤ 1 := fun _ _ => ⟨hclip.hp,hclip.hp1⟩
  have hsi := tilt_pinned (α := fun _ => α) (ρ := fun _ => ρ) (G := G) hB h1
    (zero_lt_one.trans_le (spare_one hB hq)) hσ ha (fun i _ =>
      ⟨hclip.hp,hρ.trans (sub_le_sub_left (div_le_div_of_nonneg_right
        (influence hq hB h1 s i) hclip.ha.le) _)⟩)
  have hT := pin_ne hσ s
  have hR := restricted_of_si hT ha hr hsi
  have hP := product_of_clip (m := fun _ => m) (M := fun _ => M) (t := fun _ => t)
    hT (dom hq hB h1 s hσ) hR (fun _ _ => hclip)
  exact ⟨_, ei_of_product hT (fun _ _ => mul_pos hclip.hp hclip.ht) hP,fun _ _ => hlo⟩

end Rising.Low
end
end


/-! ## MassInduction -/
section
/-! # Uniform entropy comparison down to arbitrarily small positive temperature -/

open Optimal (NoCut ballCost)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


def globalPrice (q : ℕ) := 1 + smallPrice q (radius q) * 2^(q^(radius q))

lemma one_price (q : ℕ) : 1 ≤ globalPrice q :=
  le_add_of_nonneg_right (mul_nonneg (small_nn _ _) (by positivity))

theorem tensor (hB : 0 < B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hq : G.maxDegree + 1 ≤ q) (hf : ∀ x ∈ space V q, 0 ≤ f x) :
    ent (law G hB) (space V q) f ≤ globalPrice q / (B+η) *
      ∑ i, E (law G hB) (space V q) (charge G (law G hB) q η f i) := by
  let J := charge G (law G hB) q η f
  let m := radius q
  let K := smallPrice q m / (B+η)
  let C := ballCost G m K
  have hK : 0 ≤ K := div_nonneg (small_nn _ _) (by positivity)
  have hj' : ∀ i, ∀ x ∈ space V q, 0 ≤ J i x :=
    fun i _ hx => charge_nn G _ hη hf i hx
  have hp : ∀ s : Finset V, ∀ σ ∈ space V q, Pays (law G hB) q f J s σ (C s) := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro σ hσ
      have hf' : ∀ x ∈ pin q s σ, 0 ≤ f x := fun x hx => hf _ (mem_filter.mp hx).1
      rcases le_or_gt s.card m with hs | hs
      · exact mono hj' (small hB h1 hη hu hq hσ hs hf)
          (fun i _ => Optimal.le_ballCost G m hK s i)
      by_cases hn : NoCut G s
      · obtain ⟨r, hEI, hr⟩ := ei hq hB h1 s hσ
        obtain ⟨hR, hdrop⟩ := Optimal.ballCost_drop G (rate_pos q) (radius_large q) hK hn hs hr
        refine step (C := C) hf' hj' hEI (fun i hi => (rate_pos q).le.trans (hr i hi)) hR hdrop ?_
        exact fun i hi τ hτ => ih _ (erase_ssubset hi) τ (mem_filter.mp hτ).1
      · unfold NoCut at hn
        push Not at hn
        obtain ⟨a, ha, ⟨i, hi⟩, ⟨j, hj⟩, hsep⟩ := hn
        have hleft : a ⊂ s := ⟨ha, fun h => (mem_sdiff.mp hj).2 (h (mem_sdiff.mp hj).1)⟩
        have hright : s \ a ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (ha hi))).2 hi⟩
        have part : ∀ t : Finset V, t ⊂ s → ∀ τ ∈ pin q s σ,
            Pays (law G hB) q f J t τ (C s) := by
          intro t ht τ hτ
          exact mono hj' (ih t ht τ (mem_filter.mp hτ).1)
            (fun k _ => Optimal.ballCost_mono G m hK ht.1 k)
        exact split_pays (union_sdiff_of_subset ha).symm disjoint_sdiff hsep hf'
          (part _ hleft) (part _ hright)
  have hσ : (fun _ : V => 0) ∈ space V q := in_space.mpr fun _ => mem_range.mpr (by omega)
  have hb (j : V) : C univ j ≤ globalPrice q / (B+η) := by
    refine (Optimal.ballCost_le G m hK univ j).trans ?_
    unfold K
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.pow_le_pow_left hq m)) (small_nn q m)).trans (le_add_of_nonneg_left zero_le_one))
      (by positivity)
  have hu' := mono (R := fun _ => globalPrice q / (B+η)) hj' (hp univ _ hσ) (fun j _ => hb j)
  rw [Pays, pin_univ, ← mul_sum] at hu'
  exact hu'

end Rising.Low
end
end


/-! ## Lottery -/
section
/-! # A uniform site and an optional uniform neighbor

An isolated site gets a singleton update even when the second draw is requested. -/

open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


def choices (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :=
  if (G.neighborFinset i).Nonempty then G.neighborFinset i else {i}

omit [DecidableEq V] in
lemma choices_pos (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (0 : ℝ) < (choices G i).card := by
  apply Nat.cast_pos.mpr
  apply card_pos.mpr
  unfold choices
  split
  · assumption
  · exact singleton_nonempty _

def chance (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (i j : V) : ℝ :=
  (if j = i then 1-η else 0) +
    if j ∈ choices G i then η / (choices G i).card else 0

lemma chance_nn (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (i j : V) : 0 ≤ chance G η i j := by
  unfold chance
  exact add_nonneg (ite_nonneg (sub_nonneg.mpr hu) le_rfl) (ite_nonneg (by positivity) le_rfl)

lemma chance_sum (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (i : V) :
    ∑ j, chance G η i j = 1 := by
  unfold chance
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (choices_pos G i).ne', sub_add_cancel]

lemma chance_edge (hη : 0 ≤ η) (hq : G.maxDegree ≤ q) (hj : j ∈ G.neighborFinset i) :
    η ≤ (q:ℝ) * chance G η i j := by
  have hc : choices G i = G.neighborFinset i := if_pos ⟨j,hj⟩
  have hd : (choices G i).card ≤ q := by
    rw [hc,SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree i).trans hq
  have hne : j ≠ i := (G.mem_neighborFinset i j |>.mp hj).ne.symm
  rw [chance, if_neg hne,zero_add,if_pos (show j ∈ choices G i by rwa [hc])]
  exact (mul_div_cancel₀ η (choices_pos G i).ne').symm.le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (e : V × V) :=
  chance G η e.1 e.2 / Fintype.card V

def draw (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (F : V × V → ℝ) :=
  ∑ e, weight G η e * F e

lemma draw_rows (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (F : V × V → ℝ) :
    draw G η F = (∑ i, ∑ j, chance G η i j * F (i,j)) / Fintype.card V := by
  simp only [draw, weight, Fintype.sum_prod_type, div_mul_eq_mul_div, sum_div]

lemma draw_site (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (F : V → ℝ) :
    draw G η (fun e => F e.1) = (∑ i, F i) / Fintype.card V := by
  simp only [draw_rows, ← sum_mul, chance_sum, one_mul]

lemma weight_nn (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (e : V × V) : 0 ≤ weight G η e :=
  div_nonneg (chance_nn G hη hu _ _) (Nat.cast_nonneg _)

lemma draw_mono (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    {F H : V × V → ℝ} (h : ∀ e, F e ≤ H e) : draw G η F ≤ draw G η H :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (weight_nn G hη hu e)

lemma draw_smul (G : SimpleGraph V) [DecidableRel G.Adj] (η a : ℝ) (F : V × V → ℝ) :
    draw G η (fun e => a * F e) = a * draw G η F := by
  simp only [draw,mul_sum,mul_left_comm a]

lemma draw_sub (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (F H : V × V → ℝ) :
    draw G η (fun e => F e - H e) = draw G η F - draw G η H := by
  simp only [draw,mul_sub,sum_sub_distrib]

lemma draw_sum {α : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    (T : Finset α) (F : V × V → α → ℝ) :
    draw G η (fun e => ∑ x ∈ T, F e x) = ∑ x ∈ T, draw G η (fun e => F e x) := by
  unfold draw
  simp only [mul_sum]
  exact sum_comm

lemma draw_E {α : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (μ : Mass α)
    (T : Finset α) (F : V × V → α → ℝ) :
    E μ T (fun x => draw G η (fun e => F e x)) = draw G η (fun e => E μ T (F e)) := by
  unfold draw
  rw [E_sum μ T univ (fun e x => weight G η e * F e x)]
  simp only [E_smul]

variable [Nonempty V]
lemma draw_const (G : SimpleGraph V) [DecidableRel G.Adj] (η c : ℝ) :
    draw G η (fun _ => c) = c := by
  rw [draw_site G η (fun _ => c), sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (size_pos V).ne']

lemma weight_sum (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) :
    ∑ e, weight G η e = 1 := by simpa only [draw, mul_one] using draw_const G η 1

lemma draw_phi (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    {F : V × V → ℝ} (hf : ∀ e, 0 ≤ F e) :
    Optimal.phi (draw G η F) ≤ draw G η (fun e => Optimal.phi (F e)) :=
  Real.convexOn_mul_log.map_sum_le (p := F) (fun e _ => weight_nn G hη hu e)
    (weight_sum G η) (fun e _ => hf e)

end Rising.Low
end
end


/-! ## BlockLoss -/
section
/-! # Conditional projections on arbitrary blocks -/

open Optimal (phi)
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


lemma refresh_nn (ν : Mass (V → ℕ)) (hf : ∀ x ∈ space V q, 0 ≤ f x)
    (a : Finset V) (x : V → ℕ) : 0 ≤ refresh ν q a f x :=
  E_nonneg _ _ fun y hy => hf y (mem_filter.mp hy).1

lemma tower (ν : Mass (V → ℕ)) (ha : a ⊆ s) (q : ℕ) (f : (V → ℕ) → ℝ) :
    refresh ν q s (refresh ν q a f) = refresh ν q s f := by
  funext x
  refine Eq.trans ?_ (E_given ν (pin q s x) (outside a) f)
  refine E_congr _ _ fun y hy => ?_
  rw [given, pin_fiber ha hy]
  rfl

lemma E_refresh (ν : Mass (V → ℕ)) (q : ℕ) (a : Finset V) (f : (V → ℕ) → ℝ) :
    E ν (space V q) (refresh ν q a f) = E ν (space V q) f := by
  simpa only [refresh, pin_univ] using
    congrFun (tower ν (subset_univ a) q f) (fun _ => 0)

lemma refresh_density (hf : density ν q f) (a : Finset V) :
    density ν q (refresh ν q a f) :=
  ⟨fun x _ => refresh_nn ν hf.1 a x, (E_refresh _ _ _ _).trans hf.2⟩

lemma block_phi (ν : Mass (V → ℕ)) (q : ℕ) (a : Finset V) (f : (V → ℕ) → ℝ) :
    E ν (space V q) (gap ν q a f) =
      E ν (space V q) (fun x => phi (f x)) -
      E ν (space V q) (fun x => phi (refresh ν q a f x)) := by
  let T := space V q
  have ht (x) (hx : x ∈ T) : T.filter (fun y => outside a y = outside a x) = pin q a x := by
    have hx' : x ∈ pin q univ x := by rwa [pin_univ]
    simpa only [pin_univ] using pin_fiber (subset_univ a) hx'
  rw [← E_given ν (space V q) (outside a) (gap ν q a f),
    ← E_given ν (space V q) (outside a) (fun x => phi (f x)), ← E_sub]
  refine E_congr ν T fun x hx => ?_
  unfold given
  rw [ht x hx]
  refine Eq.trans (E_congr _ _ ?_) (E_diff ν (pin_ne hx a) f)
  intro y hy
  rw [gap,refresh,pin_swap hy]

lemma block_le (ν : Mass (V → ℕ)) (hf : ∀ x ∈ space V q, 0 ≤ f x) (ha : a ⊆ s) :
    E ν (space V q) (gap ν q a f) ≤ E ν (space V q) (gap ν q s f) := by
  have ht : 0 ≤ E ν (space V q) (gap ν q s (refresh ν q a f)) :=
    E_nonneg _ _ fun _ hx => gap_nn _ (fun x _ => refresh_nn ν hf a x) s hx
  rw [block_phi,tower ν ha] at ht
  rw [block_phi,block_phi]
  exact sub_le_sub_left (sub_nonneg.mp ht) _

lemma site_gap (ν : Mass (V → ℕ)) (q : ℕ) (i : V) (f : (V → ℕ) → ℝ) :
    site ν q (space V q) i f = E ν (space V q) (gap ν q {i} f) := by
  rw [site,E_sub,block_phi]
  rfl

end Rising.Low
end
end


/-! ## MixedStep -/
section
/-! # Optional two-site resampling and its entropy dissipation -/

open Optimal (phi)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


def block (e : V × V) : Finset V := {e.1,e.2}

def move (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (ν : Mass (V → ℕ))
    (q : ℕ) (f : (V → ℕ) → ℝ) (x : V → ℕ) :=
  draw G η (fun e => refresh ν q (block e) f x)

def evolve (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (ν : Mass (V → ℕ))
    (q t : ℕ) := (move G η ν q)^[t]

lemma evolve_succ (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (ν : Mass (V → ℕ))
    (q t : ℕ) (f : (V → ℕ) → ℝ) :
    evolve G η ν q (t+1) f = move G η ν q (evolve G η ν q t f) :=
  iterate_succ_apply' _ _ _

lemma evolve_draw (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (ν : Mass (V → ℕ))
    (q t : ℕ) (F : V × V → (V → ℕ) → ℝ) :
    evolve G η ν q t (fun x => draw G η (fun e => F e x)) =
      fun x => draw G η (fun e => evolve G η ν q t (F e) x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    simp only [evolve_succ,ih,move,refresh,draw_E G η ν _ (fun e => evolve G η ν q t (F e))]
    simp only [draw,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Nonempty V]

lemma E_move (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (ν : Mass (V → ℕ))
    (q : ℕ) (f : (V → ℕ) → ℝ) :
    E ν (space V q) (move G η ν q f) = E ν (space V q) f := by
  unfold move
  rw [draw_E G η ν _ (fun e => refresh ν q (block e) f)]
  simp only [E_refresh, draw_const]

lemma evolve_density (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (hf : density ν q f) (t : ℕ) : density ν q (evolve G η ν q t f) := by
  induction t with
  | zero => exact hf
  | succ t ih =>
    rw [evolve_succ]
    exact ⟨fun x _ => sum_nonneg fun e _ =>
      mul_nonneg (weight_nn G hη hu e) (refresh_nn ν ih.1 _ x), (E_move _ _ _ _ _).trans ih.2⟩

lemma loss_draw (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (ν : Mass (V → ℕ)) (hf : ∀ x ∈ space V q, 0 ≤ f x) :
    draw G η (fun e => E ν (space V q) (gap ν q (block e) f)) ≤
      ent ν (space V q) f - ent ν (space V q) (move G η ν q f) := by
  simp only [block_phi]
  rw [draw_sub,draw_const,ent,ent,E_move,sub_sub_sub_cancel_right,
    ← draw_E G η ν _ (fun e x => phi (refresh ν q (block e) f x))]
  exact sub_le_sub_left (E_mono _ _ fun x _ =>
    draw_phi G hη hu (fun e => refresh_nn ν hf (block e) x)) _

lemma first_cost (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (ν : Mass (V → ℕ)) (hf : ∀ x ∈ space V q, 0 ≤ f x) :
    (∑ i, site ν q (space V q) i f) / Fintype.card V ≤
      ent ν (space V q) f - ent ν (space V q) (move G η ν q f) := by
  rw [← draw_site G η (fun i => site ν q (space V q) i f)]
  refine (draw_mono G hη hu ?_).trans (loss_draw G hη hu ν hf)
  intro e
  rw [site_gap]
  exact block_le ν hf (by simp [block])

end Rising.Low
end
end


/-! ## MixedDecay -/
section
/-! # Dissipation for the low-temperature regime and for any ordinary tensorization -/

open Real
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


lemma compare_cost (hη : 0 ≤ η) (hu : η ≤ 1) (hq : G.maxDegree ≤ q)
    {L : V × V → ℝ} {F : V → ℝ} (hl : ∀ e, 0 ≤ L e) (hf : ∀ e : V × V, F e.1 ≤ L e) :
    (∑ i, (F i + η * ∑ j ∈ G.neighborFinset i, L (i,j))) / (Fintype.card V:ℝ) ≤
      ((q:ℝ)+1) * draw G η L := by
  rw [draw_rows, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  rw [add_mul,one_mul,add_comm ((q:ℝ) * _)]
  refine add_le_add ?_ ?_
  · calc
      _ = ∑ j, chance G η i j * F i := by rw [← sum_mul,chance_sum,one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf (i,j)) (chance_nn G hη hu i j)
  · rw [mul_sum,mul_sum]
    exact (sum_le_sum fun j hj =>
      (mul_le_mul_of_nonneg_right (chance_edge hη hq hj) (hl (i,j))).trans_eq
        (mul_assoc _ _ _)).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun j _ _ => mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (chance_nn G hη hu i j) (hl (i,j)))))

def Diss (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (ν : Mass (V → ℕ))
    (q : ℕ) (r : ℝ) :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ space V q, 0 ≤ f x) →
    ent ν (space V q) f ≤ r * Fintype.card V *
      (ent ν (space V q) f - ent ν (space V q) (move G η ν q f))

def price (q : ℕ) := globalPrice q * ((q:ℝ)+1)

lemma price_pos (q : ℕ) : 0 < price q :=
  mul_pos (zero_lt_one.trans_le (one_price q)) (by positivity)

variable [Nonempty V]

lemma diss_at (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (hr : 0 < r) (hat : AT ν q r) : Diss G η ν q r := by
  intro f hf
  refine (hat f hf).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (size_pos V)).mp (first_cost G hη hu ν hf)) hr.le

theorem mixed_diss (hB : 0 < B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hq : G.maxDegree + 1 ≤ q) : Diss G η (law G hB) q (price q / (B+η)) := by
  intro f hf
  let ν := law G hB
  let T := space V q
  let L (e : V × V) := E ν T (gap ν q (block e) f)
  let F (i : V) := E ν T (gap ν q {i} f)
  have hc (i : V) : E ν T (charge G ν q η f i) =
      F i + η * ∑ j ∈ G.neighborFinset i, L (i,j) := by
    unfold charge
    rw [E_add,E_smul,E_sum ν T _ (fun j => gap ν q {i,j} f)]
    rfl
  have h := compare_cost (L := L) (F := F) hη hu (Nat.le_of_succ_le hq)
    (fun e => E_nonneg ν T fun _ hx => gap_nn ν hf (block e) hx)
    (fun e => block_le ν hf (by simp [block]))
  have hd := (div_le_iff₀' (size_pos V)).mp
    (h.trans (mul_le_mul_of_nonneg_left (loss_draw G hη hu ν hf) (by positivity)))
  refine (tensor hB h1 hη hu hq hf).trans ?_
  change globalPrice q / (B+η) * ∑ i, E ν T (charge G ν q η f i) ≤ _
  simp only [hc]
  refine (mul_le_mul_of_nonneg_left hd (div_nonneg (zero_le_one.trans (one_price q))
    (by positivity : 0 ≤ B+η))).trans_eq ?_
  unfold price ν
  ring

lemma decay (hη : 0 ≤ η) (hu : η ≤ 1) (hr : 0 < r)
    (hat : Diss G η ν q r) (hf : density ν q f) (t : ℕ) :
    ent ν (space V q) (evolve G η ν q t f) ≤
      exp (-(t : ℝ) / (r * Fintype.card V)) * ent ν (space V q) f := by
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    have hd := evolve_density G hη hu hf t
    have hc := (div_le_iff₀' (mul_pos hr (size_pos V))).mpr (hat _ hd.1)
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp
      (-(1 / (r * Fintype.card V)))) (ent_nonneg ν _ hd.1)
    rw [add_comm, ← sub_eq_add_neg,sub_mul,one_mul,one_div_mul_eq_div] at hh
    rw [evolve_succ,Nat.cast_succ,neg_add,add_comm,add_div,exp_add,mul_assoc,neg_div]
    exact ((le_sub_comm.mp hc).trans hh).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

end Rising.Low
end
end


/-! ## MixedWarm -/
section
/-! # Coverage for a joint draw

The block projection absorbs either single-site projection. We may first
update both endpoints singly, use the single-site coverage invariant twice,
then project on the entire block without changing the final law. -/

open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


variable {hB : 0 < B}

lemma warm_keep (hw : Warm G hB q x s f) (ha : Disjoint s a) :
    Warm G hB q x s (refresh (law G hB) q a f) := by
  let μ := law G hB
  constructor
  · intro y hy hne j hj
    by_contra h
    apply hne
    refine Eq.trans (E_congr μ _ (g := fun _ => 0) ?_) (E_const μ _ (pin_ne hy a) 0)
    intro z hz
    by_contra hn
    exact h (((mem_filter.mp hz).2 j (disjoint_left.mp ha hj)).symm.trans
      (hw.1 _ (mem_filter.mp hz).1 hn j hj))
  · intro y hy
    unfold refresh
    rw [← E_mul,← E_mul]
    refine le_trans (E_mono μ _ (g := fun _ => Z μ (space V q))
      (fun z hz => hw.2 _ (mem_filter.mp hz).1)) ?_
    exact (E_const μ _ (pin_ne hy a) _).le

lemma warm_pair (h1 : B ≤ 1) (hs : 0 < spare G q B)
    (hx : x ∈ space V q) (hw : Warm G hB q x s f) (hf : density (law G hB) q f)
    (i j : V) :
    Warm G hB q x ((s.erase i).erase j) (refresh (law G hB) q {i,j} f) := by
  have hi := warm_update h1 hs hx hw hf i
  have hj := warm_update h1 hs hx hi (P_density hf i) j
  have he : Disjoint ((s.erase i).erase j) ({i,j} : Finset V) := by
    simp [disjoint_insert_right, mem_erase]
  have hh := warm_keep hj he
  change Warm _ _ _ _ _ (refresh (law G hB) q {i,j}
    (refresh (law G hB) q {j} (refresh (law G hB) q {i} f))) at hh
  rwa [tower _ (show ({j} : Finset V) ⊆ {i,j} by simp),
       tower _ (show ({i} : Finset V) ⊆ {i,j} by simp)] at hh

lemma draw_abs (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (F : V × V → ℝ) : |draw G η F| ≤ draw G η (fun e => |F e|) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact le_of_eq (sum_congr rfl fun e _ => by rw [abs_mul,abs_of_nonneg (weight_nn G hη hu e)])

variable [Nonempty V]

lemma first_dist (G : SimpleGraph V) [DecidableRel G.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (ν : Mass (V → ℕ)) (q t : ℕ) (f : (V → ℕ) → ℝ) :
    dist ν q (evolve G η ν q (t+1) f) ≤
      draw G η (fun e => dist ν q (evolve G η ν q t (refresh ν q (block e) f))) := by
  let F (e : V × V) := evolve G η ν q t (refresh ν q (block e) f)
  change dist ν q (evolve G η ν q t (move G η ν q f)) ≤ draw G η (fun e => dist ν q (F e))
  unfold move
  rw [evolve_draw G η ν q t (fun e => refresh ν q (block e) f)]
  unfold Thermal.dist
  rw [draw_smul,← draw_E G η ν (space V q) (fun e x => |F e x - 1|)]
  refine mul_le_mul_of_nonneg_left (E_mono _ _ fun x _ => ?_) (by norm_num)
  have hh := draw_abs G hη hu (fun e => F e x - 1)
  rw [draw_sub,draw_const] at hh
  exact hh

end Rising.Low
end
end


/-! ## MixedCoupon -/
section
/-! # Tail bounds for all starting configurations -/

open Real
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


variable [Nonempty V] {A κ δ : ℝ} {hB : 0 < B}

lemma coupon (hη : 0 ≤ η) (hu : η ≤ 1) (h1 : B ≤ 1) (hk : 0 < κ) (hs : 0 < spare G q B)
    (hg : κ*q ≤ spare G q B) (hAT : Diss G η (law G hB) q A) (hA : 0 < A)
    (hx : x ∈ space V q) {a : ℝ} (ha : 0 < a) {v : ℕ}
    (hv : exp (-(v : ℝ) / (A * Fintype.card V)) * (Fintype.card V * κ⁻¹) ≤ a^2)
    (u : ℕ) (hf : density (law G hB) q f) (hw : Warm G hB q x s f) :
    dist (law G hB) q (evolve G η (law G hB) q (v+u) f) ≤
      a + s.card * exp (-(u : ℝ) / Fintype.card V) := by
  induction u generalizing s f with
  | zero =>
    simp only [Nat.add_zero,Nat.cast_zero,neg_zero,zero_div,exp_zero,mul_one]
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · rw [card_empty,Nat.cast_zero,add_zero]
      apply dist_of_ent ⟨x,hx⟩ (evolve_density G hη hu hf _) ha
      exact (decay hη hu hA hAT hf v).trans
        ((mul_le_mul_of_nonneg_left (ent_of_bound hf (inv_pos.mpr hk)
          (covered h1 hk hs hg hw)) (exp_pos _).le).trans hv)
    · apply (dist_le_one ⟨x,hx⟩ (evolve_density G hη hu hf _)).trans
      exact le_add_of_nonneg_of_le ha.le (by exact_mod_cast card_pos.mpr hs')
  | succ u ih =>
    rw [← Nat.add_assoc]
    apply (first_dist G hη hu _ _ _ _).trans
    apply le_trans _ (coupon_succ s a u)
    rw [← draw_site G η (fun i => a + (s.erase i).card * exp (-(u : ℝ) / Fintype.card V))]
    refine draw_mono G hη hu ?_
    rintro ⟨i,j⟩
    refine (ih (refresh_density hf {i,j}) (warm_pair h1 hs hx hw hf i j)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (erase_subset j (s.erase i)))) (exp_pos _).le)

theorem from_start (hη : 0 ≤ η) (hu : η ≤ 1) (h1 : B ≤ 1)
    (hk : 0 < κ) (hs : 0 < spare G q B) (hg : κ*q ≤ spare G q B)
    (hAT : Diss G η (law G hB) q A) (hA : 0 < A)
    (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hx : x ∈ space V q) {t : ℕ}
    (ht : Thermal.threshold A κ⁻¹ * Fintype.card V * log (Fintype.card V / δ) ≤ t) :
    Thermal.dist (law G hB) q (evolve G η (law G hB) q t (initial (law G hB) q x)) ≤ δ := by
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  obtain ⟨u,v,rfl,hc,ht'⟩ := split_clock hn hd hd1 (inv_pos.mpr hk) hA ht
  refine (coupon hη hu h1 hk hs hg hAT hA hx (half_pos hd) ht' u
    (initial_density _ hx) (initial_warm _ _ _ _)).trans ?_
  rw [card_univ]
  exact (add_le_add le_rfl hc).trans_eq (add_halves _)

end Rising.Low
end
end


/-! ## MixedKernel -/
section
/-! # The transition matrix and the forward law

The definition on the support uses the same block conditional at zero and
positive temperature. -/

open ColoringFiveQuarters
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


def fiber (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ) (a : Finset V)
    (x : V → ℕ) := (states G q B).filter fun z => outside a z = outside a x

def kernel (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B η : ℝ)
    (x y : V → ℕ) :=
  draw G η fun e =>
    let T := fiber G q B (block e) x
    if y ∈ T then Thermal.weight G B y / ∑ z ∈ T, Thermal.weight G B z else 0

def distance (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B η : ℝ)
    (t : ℕ) (x : V → ℕ) :=
  (1/2 : ℝ) * ∑ y ∈ states G q B,
    |markovPow (states G q B) (kernel G q B η) t x y - gibbs G q B y|

lemma kernel_positive (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (hB : 0 < B)
    (x y : V → ℕ) :
    kernel G q B η x y = move G η (law G hB) q (fun z => if z = y then 1 else 0) x := by
  unfold kernel move draw
  refine sum_congr rfl fun e _ => congrArg _ ?_
  have he : fiber G q B (block e) x = pin q (block e) x := by
    ext z
    rw [fiber,states_positive hB,pin,mem_filter,mem_filter]
    exact and_congr_right fun _ => ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h =>
      funext fun i => h i i.2⟩
  simp only [he,refresh,E,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_div,zero_div]
  rfl

lemma refresh_pair (ν : Mass (V → ℕ)) (q : ℕ) (a : Finset V) (f g : (V → ℕ) → ℝ) :
    E ν (space V q) (fun x => refresh ν q a f x * g x) =
      E ν (space V q) (fun x => refresh ν q a f x * refresh ν q a g x) := by
  rw [← E_refresh ν q a (fun x => refresh ν q a f x * g x)]
  refine E_congr _ _ fun x _ => ?_
  change E ν (pin q a x) (fun z => refresh ν q a f z * g z) =
    refresh ν q a f x * E ν (pin q a x) g
  rw [← E_smul]
  refine E_congr _ _ fun z hz => ?_
  rw [refresh,pin_swap hz]
  rfl

lemma move_pair (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (ν : Mass (V → ℕ))
    (q : ℕ) (f g : (V → ℕ) → ℝ) :
    E ν (space V q) (fun x => move G η ν q f x * g x) =
      E ν (space V q) (fun x => f x * move G η ν q g x) := by
  simp only [move,draw,sum_mul,mul_sum, mul_assoc, mul_left_comm (f _)]
  rw [E_sum ν _ _ (fun e x => weight G η e * (refresh ν q (block e) f x * g x)),
    E_sum ν _ _ (fun e x => weight G η e * (f x * refresh ν q (block e) g x))]
  refine sum_congr rfl fun e _ => ?_
  rw [E_smul,E_smul]
  congr 1
  simp_rw [mul_comm (f _) (refresh ν q (block e) g _), refresh_pair ν q (block e) f g,
    refresh_pair ν q (block e) g f]
  exact E_congr _ _ fun x _ => mul_comm _ _

lemma forward (hB : 0 < B) (hy : y ∈ space V q) (f : (V → ℕ) → ℝ) :
    (law G hB).w y * move G η (law G hB) q f y / Z (law G hB) (space V q) =
    ∑ z ∈ space V q, ((law G hB).w z * f z / Z (law G hB) (space V q)) * kernel G q B η z y := by
  have h := move_pair G η (law G hB) q f (fun z => if z = y then 1 else 0)
  simp only [E,mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos hy] at h
  rw [h,sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [kernel_positive G η hB,div_mul_eq_mul_div,mul_assoc]

lemma density_eq (hB : 0 < B) (hx : x ∈ space V q) (hy : y ∈ space V q) (t : ℕ) :
    markovPow (space V q) (kernel G q B η) t x y =
      (law G hB).w y * evolve G η (law G hB) q t (initial (law G hB) q x) y /
        Z (law G hB) (space V q) := by
  induction t generalizing y with
  | zero =>
    have hp := Z_pos (law G hB) _ ⟨x,hx⟩
    simp only [markovPow,evolve,Function.iterate_zero_apply,initial,mul_ite,mul_zero,
      mul_div_cancel₀ _ ((law G hB).pos y).ne',ite_div,div_self hp.ne',zero_div]
  | succ t ih =>
    rw [markovPow_succ_right _ _ t x hx y hy,evolve_succ,forward hB hy]
    exact sum_congr rfl fun z hz => congrArg (· * kernel G q B η z y) (ih hz)

lemma distance_eq (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (hB : 0 < B)
    (hx : x ∈ space V q) (t : ℕ) :
    distance G q B η t x = dist (law G hB) q
      (evolve G η (law G hB) q t (initial (law G hB) q x)) := by
  have hp := Z_pos (law G hB) _ ⟨x,hx⟩
  rw [Rising.Low.distance,states_positive hB,Thermal.dist,E,sum_div]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  have hg : gibbs G q B y = (law G hB).w y / Z (law G hB) (space V q) := by
    rw [gibbs,states_positive hB]
    rfl
  rw [density_eq (η := η) hB hx hy,hg,← sub_div,abs_div,abs_of_pos hp,
    ← mul_sub_one, abs_mul, abs_of_pos ((law G hB).pos y)]

end Rising.Low
end
end


/-! ## PositiveRate -/
section
/-! # The low-temperature upper bound at every positive edge factor -/

open Real
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


def Fast (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B η r : ℝ) :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ t : ℕ,
    r * Fintype.card V * log (Fintype.card V / δ) ≤ t →
      ∀ x ∈ states G q B, distance G q B η t x ≤ δ

def hotCost (q : ℕ) := 8 + (4+2*(q:ℝ))*price q

lemma hotCost_pos (q : ℕ) : 0 < hotCost q := by
  have hp := price_pos q
  unfold hotCost
  positivity

variable [Nonempty V]

lemma fast_mono (hf : Fast G q B η r) (h : r ≤ D) : Fast G q B η D := by
  intro δ hd hd1 t ht
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  exact hf δ hd hd1 t ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (size_pos V).le)
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (log_lower hn hd hd1))).trans ht)

theorem positive_rate (hB : 0 < B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hq : G.maxDegree + 1 ≤ q) : Fast G q B η (hotCost q / (B+η)) := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < B+η := by positivity
  have ha := div_pos (price_pos q) hp
  have hs := spare_one hB hq
  refine fast_mono (r := Thermal.threshold (price q / (B+η)) ((q:ℝ)⁻¹)⁻¹) ?_ ?_
  · intro δ hd hd1 t ht x hx
    rw [states_positive hB] at hx
    rw [distance_eq G η hB hx]
    exact from_start hη hu h1 (inv_pos.mpr hq') (zero_lt_one.trans_le hs)
      ((inv_mul_cancel₀ hq'.ne').le.trans hs) (mixed_diss hB h1 hη hu hq) ha hd hd1 hx ht
  · rw [inv_inv,Thermal.threshold,hotCost,le_div_iff₀ hp,add_mul,mul_assoc,
      div_mul_cancel₀ _ hp.ne']
    linarith

theorem positive_slack (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B η : ℝ), 0 < B →
      Allowed ε G.maxDegree q B → 0 ≤ η → η ≤ 1 → Fast G q B η M := by
  obtain ⟨A,hA,hpos⟩ := positive_tensorization he
  have ha := zero_lt_one.trans_le hA
  have hk : 0 < ε/(1+ε) := by positivity
  refine ⟨Thermal.threshold A (ε/(1+ε))⁻¹, by unfold Thermal.threshold; positivity, ?_⟩
  intro V _ _ _ G _ q B η hB h hη hu δ hd hd1 t ht x hx
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.1)
  have hg := Thermal.surplus he h
  rw [states_positive hB] at hx
  rw [distance_eq G η hB hx]
  exact from_start hη hu h.2.2.1 hk ((mul_pos hk hq).trans_le hg) hg
    (diss_at G hη hu ha (hpos V G q B hB h)) ha hd hd1 hx ht

end Rising.Low
end
end


/-! ## ThermalSupport -/
section
/-! # Support and continuity of the Gibbs normalizers -/

open ColoringFiveQuarters Filter Topology
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


lemma states_subset (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ) :
    states G q 0 ⊆ states G q B := by
  by_cases h : B = 0
  · rw [h]
  rw [states_zero,states,if_neg h]
  exact filter_subset _ _

lemma illegal_zero (hx : x ∈ space V q) (h : x ∉ states G q 0) : Thermal.weight G 0 x = 0 := by
  rw [states_zero] at h
  have he : ¬∀ i j, G.Adj i j → x i ≠ x j := fun h' => h (mem_filter.mpr ⟨hx,h'⟩)
  push Not at he
  obtain ⟨i,j,hij,hx'⟩ := he
  exact zero_pow (card_pos.mpr (show (Potts.mono G x).Nonempty from
    ⟨s(i,j),Potts.Counting.mem_mono_mk.mpr ⟨hij,hx'⟩⟩)).ne'

lemma on_support (hx : x ∈ states G q 0) : Thermal.weight G 0 x = 1 := by
  rw [states_zero] at hx
  exact Thermal.weight_zero hx

omit [DecidableEq V] in
lemma mass_limit (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℕ) :
    Tendsto (fun B : ℝ => Thermal.weight G B x) (𝓝[>] 0) (𝓝 (Thermal.weight G 0 x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.pow _)

lemma submass_limit (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (p : (V → ℕ) → Prop) [DecidablePred p] :
    Tendsto (fun B : ℝ => ∑ y ∈ (states G q B).filter p, Thermal.weight G B y) (𝓝[>] 0)
      (𝓝 (∑ y ∈ (states G q 0).filter p, Thermal.weight G 0 y)) := by
  have ha : (states G q 0).filter p ⊆ (space V q).filter p := by
    rw [states_zero]
    exact filter_subset_filter _ (filter_subset _ _)
  rw [sum_subset ha (fun y hy hy' =>
    illegal_zero (mem_filter.mp hy).1 (fun h => hy' (mem_filter.mpr ⟨h,(mem_filter.mp hy).2⟩)))]
  refine (tendsto_finsetSum _ (fun y _ => mass_limit G y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  rw [states_positive (show 0 < B from hB)]

lemma partition_limit (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    Tendsto (fun B : ℝ => ∑ y ∈ states G q B, Thermal.weight G B y) (𝓝[>] 0)
      (𝓝 (∑ y ∈ states G q 0, Thermal.weight G 0 y)) := by
  simpa only [filter_true] using submass_limit G q (fun _ => True)

lemma mass_pos {T : Finset (V → ℕ)} (hB : 0 ≤ B) (ht : T ⊆ states G q B)
    (hne : T.Nonempty) : 0 < ∑ y ∈ T, Thermal.weight G B y := by
  apply sum_pos _ hne
  intro y hy
  rcases hB.eq_or_lt with rfl|hb
  · rw [on_support (ht hy)]
    norm_num
  · exact pow_pos hb _

lemma gibbs_limit (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ states G q 0) :
    Tendsto (fun B : ℝ => gibbs G q B x) (𝓝[>] 0) (𝓝 (gibbs G q 0 x)) :=
  (mass_limit G x).div (partition_limit G q)
    (mass_pos le_rfl (Subset.refl _) ⟨x,hx⟩).ne'

lemma fiber_self (hx : x ∈ states G q B) (a : Finset V) : x ∈ fiber G q B a x :=
  mem_filter.mpr ⟨hx,rfl⟩

lemma fiber_limit (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (a : Finset V)
    (x : V → ℕ) :
    Tendsto (fun B : ℝ => ∑ y ∈ fiber G q B a x, Thermal.weight G B y) (𝓝[>] 0)
      (𝓝 (∑ y ∈ fiber G q 0 a x, Thermal.weight G 0 y)) :=
  submass_limit G q (fun y => outside a y = outside a x)

end Rising.Low
end
end


/-! ## BlockLimit -/
section
/-! # Block probabilities at zero temperature -/

open ColoringFiveQuarters Filter Topology
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


def conditional (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ)
    (a : Finset V) (x y : V → ℕ) :=
  if y ∈ fiber G q B a x then
    Thermal.weight G B y / ∑ z ∈ fiber G q B a x, Thermal.weight G B z else 0

lemma cond_pos (hB : 0 ≤ B) (a : Finset V) (hx : x ∈ states G q B) :
    0 < ∑ z ∈ fiber G q B a x, Thermal.weight G B z :=
  mass_pos hB (filter_subset _ _) ⟨x,fiber_self hx a⟩

lemma conditional_nn (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 ≤ B)
    (q : ℕ) (a : Finset V) (x y : V → ℕ) : 0 ≤ conditional G q B a x y :=
  ite_nonneg (div_nonneg (pow_nonneg hB _) (sum_nonneg fun _ _ => pow_nonneg hB _)) le_rfl

lemma conditional_row (hB : 0 ≤ B) (a : Finset V) (hx : x ∈ states G q B) :
    ∑ y ∈ states G q B, conditional G q B a x y = 1 := by
  unfold conditional
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show fiber G q B a x ⊆ states G q B from filter_subset _ _),
    ← sum_div,div_self (cond_pos hB a hx).ne']

lemma cond_limit (hx : x ∈ states G q 0) (hy : y ∈ space V q) (a : Finset V) :
    Tendsto (fun B : ℝ => conditional G q B a x y) (𝓝[>] 0) (𝓝 (conditional G q 0 a x y)) := by
  by_cases h : outside a y = outside a x
  · have he : conditional G q 0 a x y =
        Thermal.weight G 0 y / ∑ z ∈ fiber G q 0 a x, Thermal.weight G 0 z := by
      unfold conditional
      split
      · rfl
      · rename_i hn
        rw [illegal_zero hy (fun hy' => hn (mem_filter.mpr ⟨hy',h⟩)),zero_div]
    rw [he]
    refine ((mass_limit G y).div (fiber_limit G q a x) (cond_pos le_rfl a hx).ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with B hB
    exact (if_pos (show y ∈ fiber G q B a x from mem_filter.mpr
      ⟨by rwa [states_positive (show 0 < B from hB)],h⟩)).symm
  · simp only [conditional,fiber,mem_filter,h,and_false,if_false]
    exact tendsto_const_nhds

lemma kernel_limit (hx : x ∈ states G q 0) (hy : y ∈ space V q) (η : ℝ) :
    Tendsto (fun B : ℝ => kernel G q B η x y) (𝓝[>] 0) (𝓝 (kernel G q 0 η x y)) :=
  tendsto_finsetSum _ fun e _ => (cond_limit hx hy (block e)).const_mul (weight G η e)

lemma kernel_support (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    (x : V → ℕ) (hy : y ∉ states G q B) : kernel G q B η x y = 0 := by
  simp [kernel,draw,fiber,hy]

lemma kernel_nn (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hu : η ≤ 1) (q : ℕ) (x y : V → ℕ) : 0 ≤ kernel G q B η x y :=
  sum_nonneg fun e _ => mul_nonneg (weight_nn G hη hu e) (conditional_nn G hB q (block e) x y)

variable [Nonempty V]

lemma kernel_row (hB : 0 ≤ B) (η : ℝ) (hx : x ∈ states G q B) :
    ∑ y ∈ states G q B, kernel G q B η x y = 1 := by
  change ∑ y ∈ states G q B, draw G η (fun e => conditional G q B (block e) x y) = 1
  rw [← draw_sum G η _ (fun e => conditional G q B (block e) x)]
  simp only [conditional_row hB _ hx,draw_const]

lemma kernel_le (hB : 0 ≤ B) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hx : x ∈ states G q B) (hy : y ∈ states G q B) : kernel G q B η x y ≤ 1 :=
  (single_le_sum (f := kernel G q B η x) (fun _ _ => kernel_nn G hB hη hu q x _) hy).trans_eq
    (kernel_row hB η hx)

end Rising.Low
end
end


/-! ## PathLimit -/
section
/-! # Fixed-time convergence of the forward law, including paths through transient defects -/

open ColoringFiveQuarters Filter Topology
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


lemma subspace (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ) :
    states G q B ⊆ space V q := by
  rw [states]
  split
  · exact filter_subset _ _
  · exact Subset.refl _

def row (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B η : ℝ) (t : ℕ)
    (x y : V → ℕ) :=
  if y ∈ states G q B then markovPow (states G q B) (kernel G q B η) t x y else 0

lemma row_zero (η : ℝ) (hx : x ∈ states G q B) (y : V → ℕ) :
    row G q B η 0 x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp [row,hx,markovPow]
  · simp [row,markovPow,h]

lemma row_next (η : ℝ) (hx : x ∈ states G q B) (t : ℕ) (y : V → ℕ) :
    row G q B η (t+1) x y =
      ∑ z ∈ space V q, row G q B η t x z * kernel G q B η z y := by
  by_cases hy : y ∈ states G q B
  · rw [← sum_subset (subspace G q B) (fun z _ hz => by rw [row,if_neg hz,zero_mul])]
    rw [row,if_pos hy, markovPow_succ_right _ _ t x hx y hy]
    exact sum_congr rfl fun z hz => by rw [row,if_pos hz]
  · simp only [row,if_neg hy,kernel_support G η _ hy,mul_zero,sum_const_zero]

variable [Nonempty V]

lemma row_limit (hη : 0 ≤ η) (hu : η ≤ 1) (hx : x ∈ states G q 0) (t : ℕ)
    (hy : y ∈ space V q) :
    Tendsto (fun B : ℝ => row G q B η t x y) (𝓝[>] 0) (𝓝 (row G q 0 η t x y)) := by
  have hxb (B : ℝ) := states_subset G q B hx
  induction t generalizing y with
  | zero =>
    simp only [row_zero η (hxb _)]
    exact tendsto_const_nhds
  | succ t ih =>
    simp only [row_next η (hxb _) t]
    refine tendsto_finsetSum _ ?_
    intro z hz
    by_cases h : z ∈ states G q 0
    · exact (ih hz).mul (kernel_limit h hy η)
    have hl : row G q 0 η t x z = 0 := if_neg h
    have ht := ih hz
    rw [hl] at ht
    rw [hl,zero_mul]
    refine ht.zero_mul_isBoundedUnder_le ?_
    refine ⟨1,?_⟩
    change ∀ᶠ B : ℝ in 𝓝[>] 0, ‖kernel G q B η z y‖ ≤ 1
    filter_upwards [self_mem_nhdsWithin] with B hB
    have hb : 0 < B := hB
    change ‖kernel G q B η z y‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nn G hb.le hη hu q z y)]
    exact kernel_le hb.le hη hu (by rwa [states_positive hb]) (by rwa [states_positive hb])

end Rising.Low
end
end


/-! ## ZeroRate -/
section
/-! # Extending the uniform rates to the hard constraint -/

open ColoringFiveQuarters Filter Topology
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


variable [Nonempty V]

lemma closed_rate (hη : 0 ≤ η) (hu : η ≤ 1)
    (h : ∀ B : ℝ, 0 < B → B ≤ 1 → Fast G q B η r) :
    Fast G q 0 η r := by
  intro δ hd hd1 t ht x hx
  let T := states G q 0
  let F (B : ℝ) (y : V → ℕ) := |row G q B η t x y - gibbs G q B y|
  have he (B : ℝ) :
      distance G q B η t x = (1/2 : ℝ) * ∑ y ∈ states G q B, F B y :=
    congrArg _ (sum_congr rfl fun y hy => by simp only [F,row,if_pos hy])
  have hl : Tendsto (fun B : ℝ => (1/2 : ℝ) * ∑ y ∈ T, F B y)
      (𝓝[>] 0) (𝓝 ((1/2 : ℝ) * ∑ y ∈ T, F 0 y)) :=
    (tendsto_finsetSum T fun y hy =>
      ((row_limit hη hu hx t (subspace G q 0 hy)).sub (gibbs_limit G hy)).abs).const_mul _
  rw [he]
  apply le_of_tendsto hl
  have he1 : ∀ᶠ B : ℝ in 𝓝[>] 0, B < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,he1] with B hB h1
  have hh := h B hB h1.le δ hd hd1 t ht x (states_subset G q B hx)
  rw [he] at hh
  exact (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (states_subset G q B) (fun _ _ _ => abs_nonneg _))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans hh

/-- Worst-start upper bound at and above one spare, including B = 0. -/
theorem upper (hB : 0 ≤ B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1) (hp : 0 < B+η)
    (hq : G.maxDegree + 1 ≤ q) : Fast G q B η (hotCost q / (B+η)) := by
  rcases hB.eq_or_lt with rfl|hb
  · rw [zero_add] at hp ⊢
    refine closed_rate hη hu (fun b hb hb1 => fast_mono (positive_rate hb hb1 hη hu hq) ?_)
    exact div_le_div_of_nonneg_left (hotCost_pos _).le hp (le_add_of_nonneg_left hb.le)
  · exact positive_rate hb h1 hη hu hq

theorem slack (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B η : ℝ),
      Allowed ε G.maxDegree q B → 0 ≤ η → η ≤ 1 → Fast G q B η M := by
  obtain ⟨M,hm,h⟩ := positive_slack ε he
  refine ⟨M,hm,?_⟩
  intro V _ _ _ G _ q B η ha hη hu
  rcases ha.2.1.eq_or_lt with rfl|hb
  · refine closed_rate hη hu (fun b hb hb1 => h V G q b η hb ?_ hη hu)
    refine ⟨ha.1,hb.le,hb1,?_,ha.2.2.2.2⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hb.le 1) (by positivity : 0 ≤ 1+ε)) (Nat.cast_nonneg _)).trans ha.2.2.2.1
  · exact h V G q B η hb ha hη hu

end Rising.Low
end
end


/-! ## NoExceptions -/
section
/-! # Any fixed positive chance of drawing a neighbor removes all exceptions -/

open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


theorem uniform (ε η : ℝ) (he : 0 < ε) (hη : 0 < η) (hu : η ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ), 2 ≤ q → 0 ≤ B → B ≤ 1 →
      (1+ε)*(1-B)*G.maxDegree ≤ q → Fast G q B η M := by
  obtain ⟨A,hA,h⟩ := slack ε he
  let T := range (⌈1/ε⌉₊ + 2)
  let C := ∑ k ∈ T, hotCost k / η
  have hc : 0 ≤ C := sum_nonneg fun k _ => (div_pos (hotCost_pos k) hη).le
  refine ⟨A + C,add_pos_of_pos_of_nonneg hA hc,?_⟩
  intro V _ _ _ G _ q B hq hB h1 hr
  by_cases hs : q = G.maxDegree + 1 ∧ ε*G.maxDegree ≤ 1
  · have hd : G.maxDegree ≤ ⌈1/ε⌉₊ :=
      Nat.cast_le (α := ℝ) |>.mp (((le_div_iff₀' he).mpr hs.2).trans (Nat.le_ceil _))
    have ht : q ∈ T := mem_range.mpr (by omega)
    have hb : hotCost q / η ≤ C := single_le_sum (f := fun k => hotCost k / η)
      (fun k _ => (div_pos (hotCost_pos k) hη).le) ht
    exact fast_mono (upper hB h1 hη.le hu (by positivity) hs.1.ge)
      ((div_le_div_of_nonneg_left (hotCost_pos q).le hη (le_add_of_nonneg_left hB)).trans
        (hb.trans (le_add_of_nonneg_left hA.le)))
  · exact fast_mono (h V G q B η ⟨hq,hB,h1,hr,hs⟩ hη.le hu) (le_add_of_nonneg_right hc)

end Rising.Low
end
end


/-! ## Weighted -/
section
/-! # Finite reversible chains with arbitrary positive masses -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

structure Law (T : Finset X) (P : X → X → ℝ) : Prop where
  nn : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ P x y
  row : ∀ x ∈ T, ∑ y ∈ T, P x y = 1

structure Balance (T : Finset X) (w : X → ℝ) (P : X → X → ℝ) : Prop extends Law T P where
  pos : ∀ x ∈ T, 0 < w x
  symm : ∀ x ∈ T, ∀ y ∈ T, w x * P x y = w y * P y x

def total (T : Finset X) (w f : X → ℝ) := ∑ x ∈ T, w x * f x

def dot (T : Finset X) (w f g : X → ℝ) := total T w fun x => f x * g x

def residual (T : Finset X) (P : X → X → ℝ) (r : ℝ) (f : X → ℝ) (x : X) :=
  markovApply T P f x - r * f x

lemma dot_swap (T : Finset X) (w f g : X → ℝ) : dot T w f g = dot T w g f :=
  sum_congr rfl fun z _ => congrArg (w z * ·) (mul_comm (f z) (g z))

lemma dot_positive (h : Balance T w P) (hn : ∃ x ∈ T, f x ≠ 0) : 0 < dot T w f f := by
  obtain ⟨x,hx,hf⟩ := hn
  exact sum_pos' (fun z hz => mul_nonneg (h.pos z hz).le (mul_self_nonneg (f z)))
    ⟨x,hx,mul_pos (h.pos x hx) (mul_self_pos.mpr hf)⟩

lemma align (h : Balance T w P) (f g : X → ℝ) :
    dot T w f (markovApply T P g) = dot T w g (markovApply T P f) := by
  simp only [dot,total,markovApply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  calc
    _ = (w y * P y x) * (f y * g x) := by ring
    _ = _ := by rw [h.symm y hy x hx]; ring

lemma remains (h : Balance T w P) (f : X → ℝ) :
    total T w (markovApply T P f) = total T w f := by
  have hh := align h (fun _ => 1) f
  simp only [dot,total,one_mul,markovApply,mul_one] at hh
  refine hh.trans (sum_congr rfl fun x hx => ?_)
  rw [h.row x hx, mul_one]

lemma total_residual (h : Balance T w P) (hf : total T w f = 0) (r : ℝ) :
    total T w (residual T P r f) = 0 := by
  calc
    _ = total T w (markovApply T P f) - r * total T w f := by
      simp only [total,residual,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm r]
    _ = 0 := by rw [remains h,hf,mul_zero,sub_zero]

lemma dot_residual (T : Finset X) (w : X → ℝ) (P : X → X → ℝ) (r : ℝ) (f g : X → ℝ) :
    dot T w f (residual T P r g) = dot T w f (markovApply T P g) - r * dot T w f g := by
  simp only [dot,total,residual,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma residual_symm (h : Balance T w P) (r : ℝ) (f g : X → ℝ) :
    dot T w f (residual T P r g) = dot T w g (residual T P r f) := by
  rw [dot_residual, dot_residual,align h,dot_swap T w f g]

lemma expand (h : Balance T w P) (hz : dot T w f (residual T P r f) = 0)
    (g : X → ℝ) (c : ℝ) :
    dot T w (fun x => g x + c*f x) (residual T P r (fun x => g x + c*f x)) =
      dot T w g (residual T P r g) + 2*c * dot T w g (residual T P r f) := by
  have hh : dot T w (fun x => g x + c*f x) (residual T P r (fun x => g x + c*f x)) =
      dot T w g (residual T P r g) + c * dot T w g (residual T P r f) +
      c * dot T w f (residual T P r g) + c^2 * dot T w f (residual T P r f) := by
    simp only [dot,total,residual,markovApply_add,markovApply_smul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh,hz,residual_symm h r f g]
  ring

end Rising.Slow
end
end


/-! ## Direction -/
section
/-! # A normalized, centered maximizer on a finite support -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

def directions (T : Finset X) (w : X → ℝ) :=
  {f : X → ℝ | (∀ x, |f x| ≤ 1) ∧ total T w f = 0 ∧ ∃ x ∈ T, |f x| = 1}

def ratio (T : Finset X) (w : X → ℝ) (P : X → X → ℝ) (f : X → ℝ) :=
  dot T w f (markovApply T P f) / dot T w f f

lemma compact_directions (T : Finset X) (w : X → ℝ) : IsCompact (directions T w) := by
  have hh : directions T w =
      Set.Icc (fun _ : X => (-1:ℝ)) (fun _ : X => (1:ℝ)) ∩
      {f | total T w f = 0} ∩ ⋃ x ∈ T, {f : X → ℝ | |f x| = 1} := by
    ext f
    simp only [directions,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,Pi.le_def,abs_le,
      Set.mem_iUnion,forall_and]
    tauto
  rw [hh]
  refine (isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)).inter_right
    (isClosed_biUnion_finset (fun x _ => isClosed_eq (continuous_apply x).abs continuous_const))
  unfold total
  fun_prop

lemma dir_positive (h : Balance T w P) (hf : f ∈ directions T w) : 0 < dot T w f f := by
  obtain ⟨x,hx,he⟩ := hf.2.2
  exact dot_positive h ⟨x,hx,abs_pos.mp (he.symm ▸ zero_lt_one : 0 < |f x|)⟩

lemma maximize (h : Balance T w P) (h0 : f ∈ directions T w) :
    ∃ g ∈ directions T w, IsMaxOn (ratio T w P) (directions T w) g := by
  apply (compact_directions T w).exists_isMaxOn ⟨f,h0⟩
  unfold ratio
  apply ContinuousOn.div _ _ (fun _ hg => (dir_positive h hg).ne')
  · unfold dot total markovApply
    fun_prop
  · unfold dot total
    fun_prop

lemma normalize (hz : total T w f = 0) (hn : ∃ x ∈ T, f x ≠ 0) :
    ∃ g ∈ directions T w, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ T, g x = c * f x := by
  classical
  obtain ⟨x,hx,hne⟩ := hn
  obtain ⟨z,hz',hm⟩ := T.exists_max_image (fun i => |f i|) ⟨x,hx⟩
  have hp := (abs_pos.mpr hne).trans_le (hm x hx)
  let g (i : X) := if i ∈ T then |f z|⁻¹ * f i else 0
  have he (i : X) (hi : i ∈ T) : g i = |f z|⁻¹ * f i := if_pos hi
  refine ⟨g,⟨?_,?_,z,hz',?_⟩,_,inv_pos.mpr hp,he⟩
  · intro i
    by_cases hi : i ∈ T
    · rw [he i hi,abs_mul,abs_of_pos (inv_pos.mpr hp)]
      exact (mul_le_mul_of_nonneg_left (hm i hi) (inv_pos.mpr hp).le).trans_eq
        (inv_mul_cancel₀ hp.ne')
    · simp [g,hi]
  · calc
      _ = |f z|⁻¹ * total T w f := by
        rw [total,total,mul_sum]
        exact sum_congr rfl fun i hi => by rw [he i hi,mul_left_comm]
      _ = 0 := by rw [hz,mul_zero]
  · rw [he z hz',abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

end Rising.Slow
end
end


/-! ## Rayleigh -/
section
/-! # Extracting a centered eigenfunction without choosing a spectral basis -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

lemma extreme (h : Balance T w P) (hm : IsMaxOn (ratio T w P) (directions T w) f)
    (hz : total T w g = 0) : dot T w g (residual T P (ratio T w P f) g) ≤ 0 := by
  let r := ratio T w P f
  by_cases hn : ∃ x ∈ T, g x ≠ 0
  · obtain ⟨k,hk,c,hc,he⟩ := normalize hz hn
    have hk' : dot T w k (residual T P r k) ≤ 0 := by
      rw [dot_residual]
      exact sub_nonpos.mpr ((div_le_iff₀ (dir_positive h hk)).mp (hm hk))
    have hh : c^2 * dot T w g (residual T P r g) = dot T w k (residual T P r k) := by
      unfold dot total
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have hp := markovApply_congr T P (g := fun y => c*g y) he x
      dsimp only [residual]
      rw [he x hx,hp,markovApply_smul]
      ring
    exact nonpos_of_mul_nonpos_right (hh.trans_le hk') (sq_pos_of_pos hc)
  · push Not at hn
    exact le_of_eq (sum_eq_zero (fun x hx => by dsimp only; rw [hn x hx,zero_mul,mul_zero]))

lemma eigeneq (h : Balance T w P) (hf : f ∈ directions T w)
    (hm : IsMaxOn (ratio T w P) (directions T w) f) (x : X) (hx : x ∈ T) :
    markovApply T P f x = ratio T w P f * f x := by
  let r := ratio T w P f
  let g := residual T P r f
  have hg := total_residual h hf.2.1 r
  have hz : dot T w f (residual T P r f) = 0 := by
    rw [dot_residual,sub_eq_zero]
    exact (div_mul_cancel₀ _ (dir_positive h hf).ne').symm
  by_contra hne
  have hp : 0 < dot T w g g := dot_positive h ⟨x,hx,sub_ne_zero.mpr hne⟩
  let a := dot T w g (residual T P r g)
  let c := (1-a)/(2 * dot T w g g)
  have hh : total T w (fun z => g z + c*f z) = 0 := by
    calc
      _ = total T w g + c * total T w f := by
        simp only [total,mul_add,sum_add_distrib,mul_sum,mul_left_comm c]
      _ = 0 := by rw [hg,hf.2.1,mul_zero,add_zero]
  have hd := extreme h hm hh
  rw [expand h hz] at hd
  change a + 2*c*dot T w g g ≤ 0 at hd
  have he : 2*c*dot T w g g = 1-a := by unfold c; field_simp
  rw [he] at hd
  linarith

lemma norm_eigen (h : Law T P) (hf : f ∈ directions T w)
    (he : ∀ x ∈ T, markovApply T P f x = r * f x) : |r| ≤ 1 := by
  obtain ⟨x,hx,hx'⟩ := hf.2.2
  rw [← mul_one |r|,← hx',← abs_mul,← he x hx,hx']
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.row x hx).le)
  exact sum_le_sum fun y hy => by
    rw [abs_mul,abs_of_nonneg (h.nn x hx y hy)]
    exact mul_le_of_le_one_right (h.nn x hx y hy) (hf.1 y)

lemma spread (h : Balance T w P) (hf : f ∈ directions T w) :
    ∃ x ∈ T, ∃ y ∈ T, 1 ≤ |f x - f y| := by
  obtain ⟨x,hx,he⟩ := hf.2.2
  have hz := hf.2.1
  unfold total at hz
  by_contra! hh
  rcases le_total 0 (f x) with hp|hp
  · rw [abs_of_nonneg hp] at he
    have hl (y : X) (hy : y ∈ T) : 0 < w y * f y := by
      have := (abs_lt.mp (hh x hx y hy)).2
      exact mul_pos (h.pos y hy) (by linarith)
    exact (sum_pos hl ⟨x,hx⟩).ne' hz
  · rw [abs_of_nonpos hp] at he
    have hl (y : X) (hy : y ∈ T) : w y * f y < 0 := by
      have := (abs_lt.mp (hh x hx y hy)).1
      exact mul_neg_of_pos_of_neg (h.pos y hy) (by linarith)
    exact (sum_neg hl ⟨x,hx⟩).ne hz

end Rising.Slow
end
end


/-! ## Trap -/
section
/-! # Two states of equal mass with a low exit probability -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

structure Mode (T : Finset X) (P : X → X → ℝ) (r : ℝ) (f : X → ℝ) : Prop where
  eigen : ∀ x ∈ T, markovApply T P f x = r * f x
  bounded : ∀ x ∈ T, |f x| ≤ 1
  apart : ∃ x ∈ T, ∃ y ∈ T, 1 ≤ |f x - f y|

lemma from_test (h : Balance T w P) (hf : f ∈ directions T w)
    (hl : a * dot T w f f ≤ dot T w f (markovApply T P f)) :
    ∃ r : ℝ, a ≤ r ∧ |r| ≤ 1 ∧ ∃ g : X → ℝ, Mode T P r g := by
  obtain ⟨g,hg,hm⟩ := maximize h hf
  have he := eigeneq h hg hm
  exact ⟨_, ((le_div_iff₀ (dir_positive h hf)).mpr hl).trans (hm hf),
    norm_eigen h.toLaw hg he, g, he, fun x _ => hg.1 x, spread h hg⟩

variable [DecidableEq X]

def contrast (x y z : X) : ℝ := (if z = x then 1 else 0) - (if z = y then 1 else 0)

lemma contrast_dot (w : X → ℝ) (hx : x ∈ T) (hy : y ∈ T) (f : X → ℝ) :
    dot T w (contrast x y) f = w x * f x - w y * f y := by
  simp only [dot,total,contrast,sub_mul,mul_sub,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    sum_sub_distrib,sum_ite_eq',if_pos hx,if_pos hy]

lemma contrast_apply (P : X → X → ℝ) (hx : x ∈ T) (hy : y ∈ T) (z : X) :
    markovApply T P (contrast x y) z = P z x - P z y := by
  simp only [markovApply,contrast,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    sum_ite_eq',if_pos hx,if_pos hy]

lemma row_pair (h : Law T P) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    P x x + P x y ≤ 1 := by
  rw [← h.row x hx]
  have hs : ({x,y} : Finset X) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
  simpa only [sum_pair hne] using
    sum_le_sum_of_subset_of_nonneg (f := P x) hs (fun z hz _ => h.nn x hx z hz)

lemma traps (h : Balance T w P) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    (he : w x = w y) (ha : 1 - a ≤ P x x) (hb : 1 - a ≤ P y y) :
    ∃ r : ℝ, 1-2*a ≤ r ∧ |r| ≤ 1 ∧ ∃ g : X → ℝ, Mode T P r g := by
  have hl : contrast x y x = 1 := by simp [contrast,hne]
  have hr : contrast x y y = -1 := by simp [contrast,hne.symm]
  refine from_test (f := contrast x y) h ⟨?_,?_,x,hx,by rw [hl,abs_one]⟩ ?_
  · intro z
    unfold contrast
    split_ifs <;> norm_num
  · simp only [total,contrast,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
      sum_ite_eq',if_pos hx,if_pos hy,he,sub_self]
  · rw [contrast_dot w hx hy,contrast_dot w hx hy,hl,hr,contrast_apply P hx hy,
      contrast_apply P hx hy,he,← mul_sub,← mul_sub,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (h.pos y hy).le
    linarith [row_pair h.toLaw hx hy hne,row_pair h.toLaw hy hx hne.symm]

end Rising.Slow
end
end


/-! ## Repetition -/
section
/-! # First and second moments of a sum of disjoint observables -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

lemma apply_sum {I : Type} (T : Finset X) (P : X → X → ℝ) (f : I → X → ℝ)
    (s : Finset I) (x : X) :
    markovApply T P (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, markovApply T P (f i) x := by
  simp only [markovApply,mul_sum]
  rw [sum_comm]

lemma apply_const (h : Law T P) (hx : x ∈ T) (c : ℝ) :
    markovApply T P (fun _ => c) x = c := by
  rw [markovApply,← sum_mul,h.row x hx,one_mul]

lemma apply_le (h : Law T P) (hx : x ∈ T) (hf : ∀ z ∈ T, f z ≤ g z) :
    markovApply T P f x ≤ markovApply T P g x :=
  sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hf y hy) (h.nn x hx y hy)

lemma centered (h : Law T P) (hx : x ∈ T) (he : markovApply T P f x = a) :
    markovApply T P (fun z => (f z - a)^2) x = markovApply T P (fun z => (f z)^2) x - a^2 := by
  have hh (z : X) : (f z - a)^2 = (f z)^2 + (-2*a * f z + a^2) := by ring
  simp only [hh, markovApply_add,markovApply_smul,he,apply_const h hx]
  ring

variable [DecidableEq X]

lemma next (T : Finset X) (P : X → X → ℝ) (t : ℕ) (f : X → ℝ) (x : X) :
    markovApply T (markovPow T P (t+1)) f x =
      markovApply T P (markovApply T (markovPow T P t) f) x := by
  simp only [markovApply,markovPow,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma Law.steps (h : Law T P) (t : ℕ) : Law T (markovPow T P t) := by
  induction t with
  | zero =>
    constructor
    · intro x _ y _
      simp only [markovPow]
      split <;> norm_num
    · intro x hx
      simp [markovPow,hx]
  | succ t ih =>
    constructor
    · intro x hx y hy
      rw [markovPow]
      exact sum_nonneg fun z hz => mul_nonneg (h.nn x hx z hz) (ih.nn z hz y hy)
    · intro x hx
      simp only [markovPow]
      rw [sum_comm]
      exact (sum_congr rfl fun z hz => by rw [← mul_sum,ih.row z hz,mul_one]).trans (h.row x hx)

lemma iterate_eigen (he : ∀ x ∈ T, markovApply T P f x = r*f x)
    (t : ℕ) (hx : x ∈ T) : markovApply T (markovPow T P t) f x = r^t * f x := by
  induction t generalizing x with
  | zero =>
    simp [markovApply,markovPow,ite_mul,hx]
  | succ t ih =>
    rw [next,markovApply_congr T P (g := fun y => r^t*f y) (fun _ hy => ih hy),
      markovApply_smul, he x hx, pow_succ,mul_assoc]

end Rising.Slow
end
end


/-! ## Moments -/
section
/-! # Variance at simultaneous starts

Two distinct copies are never updated in a single step. Their product
therefore has eigenvalue 2r-1, which is at most r². -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

structure Copies (T : Finset X) (P : X → X → ℝ) (r : ℝ) (F : Fin m → X → ℝ) : Prop where
  one : ∀ i, ∀ x ∈ T, markovApply T P (F i) x = r * F i x
  two : ∀ i j, i ≠ j → ∀ x ∈ T, markovApply T P (fun z => F i z * F j z) x =
    (2*r-1) * (F i x * F j x)
  size : ∀ i, ∀ x ∈ T, |F i x| ≤ 1

def statistic (F : Fin m → X → ℝ) (x : X) := ∑ i, F i x

variable {F : Fin m → X → ℝ}

lemma variance_bound (h : Law T P) (hx : x ∈ T) (he : ∀ i, markovApply T P (F i) x = a)
    (hp : ∀ i j, markovApply T P (fun z => F i z * F j z) x ≤
      a^2 + (if i=j then 1 else 0)) :
    markovApply T P (fun z => (statistic F z - m*a)^2) x ≤ m := by
  have hm : markovApply T P (statistic F) x = m*a := by
    unfold statistic
    rw [apply_sum T P F]
    simp [he]
  rw [centered h hx hm,sub_le_iff_le_add]
  have hh (z : X) : statistic F z ^ 2 = ∑ i, ∑ j, F i z * F j z := by
    rw [pow_two,statistic,sum_mul]
    simp only [mul_sum]
  simp only [hh]
  rw [apply_sum T P (fun i z => ∑ j, F i z * F j z)]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (a^2 + if i=j then 1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      rw [apply_sum T P (fun j z => F i z * F j z)]
      exact sum_le_sum fun j _ => hp i j
    _ = _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
                    sum_ite_eq,mem_univ,if_true]; ring

variable [DecidableEq X]

lemma Copies.variance (h : Law T P) (hc : Copies T P r F) (hr : 0 ≤ 2*r-1)
    (t : ℕ) (hx : x ∈ T) (hF : ∀ i, F i x = a) :
    markovApply T (markovPow T P t) (fun z => (statistic F z - m*(r^t*a))^2) x ≤ m := by
  refine variance_bound (h.steps t) hx (fun i => ?_) ?_
  · rw [iterate_eigen (hc.one i) t hx,hF]
  intro i j
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    refine (apply_le (f := fun z => F i z * F i z) (g := fun _ => 1)
      (h.steps t) hx ?_).trans ?_
    · intro z hz
      have := hc.size i z hz
      rw [← sq,← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) this
    · rw [apply_const (h.steps t) hx]
      exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [if_neg he,add_zero,iterate_eigen (hc.two i j he) t hx,hF,hF,mul_pow,
      ← pow_mul,mul_comm t, pow_mul,← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (by nlinarith [sq_nonneg (r-1)]) t)
      (sq_nonneg _)

end Rising.Slow
end
end


/-! ## OverlapTV -/
section
/-! # Two starts close to a common target must overlap -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

def tv (T : Finset X) (p q : X → ℝ) := (1/2 : ℝ) * ∑ z ∈ T, |p z - q z|

variable {μ : X → ℝ}

lemma triangle (hp : tv T f μ ≤ δ) (hq : tv T g μ ≤ δ) :
    ∑ z ∈ T, |f z - g z| ≤ 4*δ := by
  have hh : ∑ z ∈ T, |f z - g z| ≤ (∑ z ∈ T, |f z - μ z|) + ∑ z ∈ T, |g z - μ z| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun z _ => (abs_sub_le (f z) (μ z) (g z)).trans_eq
      (congrArg (_ + ·) (abs_sub_comm _ _))
  unfold tv at hp hq
  linarith

lemma test_close (hp : tv T (P x) μ ≤ δ) (hq : tv T (P y) μ ≤ δ)
    (hf : ∀ z ∈ T, |f z| ≤ 1) :
    |markovApply T P f x - markovApply T P f y| ≤ 4*δ := by
  rw [markovApply, markovApply,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (triangle hp hq))
  intro z hz
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf z hz)

lemma overlap (h : Law T P) (hx : x ∈ T) (hy : y ∈ T)
    (hp : tv T (P x) μ ≤ δ) (hq : tv T (P y) μ ≤ δ) (hd : δ ≤ 1/4) :
    1/2 ≤ ∑ z ∈ T, min (P x z) (P y z) := by
  have hh : 2 * (∑ z ∈ T, min (P x z) (P y z)) =
      ∑ z ∈ T, (P x z + P y z - |P x z - P y z|) := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rcases le_total (P x z) (P y z) with hz|hz
    · rw [min_eq_left hz,abs_of_nonpos (sub_nonpos.mpr hz)]
      ring
    · rw [min_eq_right hz,abs_of_nonneg (sub_nonneg.mpr hz)]
      ring
  rw [sum_sub_distrib,sum_add_distrib,h.row x hx,h.row y hy] at hh
  linarith [triangle hp hq]

lemma close_means (h : Law T P) (hx : x ∈ T) (hy : y ∈ T)
    (hp : tv T (P x) μ ≤ δ) (hq : tv T (P y) μ ≤ δ) (hd : δ ≤ 1/4)
    (hx' : markovApply T P (fun z => (f z - a)^2) x ≤ c)
    (hy' : markovApply T P (fun z => (f z - b)^2) y ≤ c) :
    (a-b)^2 ≤ 8*c := by
  have h0 := mul_le_mul_of_nonneg_right (overlap h hx hy hp hq hd) (sq_nonneg (a-b))
  have h1 : (∑ z ∈ T, min (P x z) (P y z)) * (a-b)^2 ≤
      2 * (markovApply T P (fun z => (f z - a)^2) x +
        markovApply T P (fun z => (f z - b)^2) y) := by
    rw [sum_mul,markovApply,markovApply,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun z hz => ?_
    have hh : (a-b)^2 ≤ 2*((f z - a)^2+(f z - b)^2) := by nlinarith [sq_nonneg (2*f z-a-b)]
    refine (mul_le_mul_of_nonneg_left hh (le_min (h.nn x hx z hz) (h.nn y hy z hz))).trans ?_
    rw [mul_left_comm,mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) (by norm_num)
  linarith only [h0,h1,hx',hy']

end Rising.Slow
end
end


/-! ## ManyCopies -/
section
/-! # A uniform lower clock from one mode and its copies -/

open Real
open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

variable [DecidableEq X] {F : Fin m → X → ℝ} {μ : X → ℝ}

lemma separation (h : Law T P) (hc : Copies T P r F) (hr : 1/2 ≤ r) (hm : 0 < m)
    (hx : x ∈ T) (hy : y ∈ T) (hx' : ∀ i, F i x = a) (hy' : ∀ i, F i y = b)
    (hab : 1 ≤ |a-b|) (hd : δ ≤ 1/4)
    (ha : tv T (markovPow T P t x) μ ≤ δ) (hb : tv T (markovPow T P t y) μ ≤ δ) :
    r^t ≤ 4*δ ∧ m*(r^t)^2 ≤ 8 := by
  have hp : 0 ≤ r^t := pow_nonneg (by linarith) _
  have hl : 0 ≤ 2*r-1 := by linarith
  have he : r^t ≤ |r^t*a-r^t*b| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hp]
    exact le_mul_of_one_le_right hp hab
  constructor
  · let i : Fin m := ⟨0,hm⟩
    have hh := test_close ha hb (hc.size i)
    rw [iterate_eigen (hc.one i) t hx,iterate_eigen (hc.one i) t hy,hx',hy'] at hh
    exact he.trans hh
  · have hh := close_means (h.steps t) hx hy ha hb hd (hc.variance h hl t hx hx')
      (hc.variance h hl t hy hy')
    rw [← mul_sub,mul_pow, sq (m:ℝ),mul_assoc,mul_comm 8] at hh
    have he' := pow_le_pow_left₀ hp he 2
    rw [sq_abs] at he'
    exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans
      (le_of_mul_le_mul_left hh (Nat.cast_pos.mpr hm))

lemma time_cost {u : ℝ} (hnm : 256*(n:ℝ) ≤ (m:ℝ)^2)
    (hu : 0 ≤ u) (hk : u ≤ 4*δ) (hl : m*u^2 ≤ 8) : n*u^5 ≤ δ := by
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ m*u^2) hl 2
  rw [mul_pow,← pow_mul] at hh
  have ha := (mul_le_mul_of_nonneg_right hnm (by positivity : 0 ≤ u^4)).trans hh
  have hb : n*u^4 ≤ 1/4 := by linarith
  rw [pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb hu).trans (by linarith)

lemma reverse_time (hn : 0 < n) (hr : 1/2 ≤ r) (hd : 0 < δ) (he : 0 < ε)
    (hc : 1-r ≤ ε / n) (ht : n*(r^t)^5 ≤ δ) :
    (n:ℝ) * log (n/δ) / (10*ε) ≤ t := by
  have hr' : 0 < r := by linarith
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh := log_le_log (by positivity : 0 < n*(r^t)^5) ht
  rw [log_mul hn'.ne' (by positivity),log_pow,log_pow] at hh
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hr')
  rw [log_inv] at hl
  have hb : -log r ≤ 2*ε/n := by
    refine hl.trans ?_
    have he' : r⁻¹ - 1 = (1-r)/r := by field_simp
    rw [he',div_le_iff₀ hr']
    exact hc.trans (by
      rw [mul_div_assoc]
      nlinarith [div_pos he hn'])
  rw [log_div hn'.ne' hd.ne',div_le_iff₀ (by positivity : 0 < 10*ε)]
  have hlog : log n - log δ ≤ 5*t*(-log r) := by push_cast at hh; linarith
  have hi := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 5*(t:ℝ))
  rw [← mul_div_assoc,le_div_iff₀ hn'] at hi
  linarith only [hi, mul_le_mul_of_nonneg_left hlog hn'.le]

end Rising.Slow
end
end


/-! ## Obstruction -/
section
/-! # A lower bound for a random scan over identical factors -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Slow
variable {X : Type} {T : Finset X} {w : X → ℝ} {P : X → X → ℝ}
  {f g : X → ℝ} {x y : X} {a b c r d ε δ : ℝ} {t n m q : ℕ}

lemma separate_moves (h : Law T P) (hx : x ∈ T)
    (hf : markovApply T P f x = r*f x) (hg : markovApply T P g x = r*g x)
    (hd : ∀ y ∈ T, P x y ≠ 0 → f y = f x ∨ g y = g x) :
    markovApply T P (fun z => f z * g z) x = (2*r-1) * (f x * g x) := by
  calc
    _ = g x * markovApply T P f x + f x * markovApply T P g x -
          f x * g x * ∑ y ∈ T, P x y := by
      rw [markovApply,markovApply,markovApply,mul_sum,mul_sum,mul_sum,
        ← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun y hy => ?_
      by_cases he : P x y = 0
      · simp [he]
      · rcases hd y hy he with h'|h' <;> rw [h'] <;> ring
    _ = _ := by rw [hf,hg,h.row x hx]; ring

structure Factors {Y : Type} (T : Finset X) (P : X → X → ℝ) (U : Finset Y)
    (K : Y → Y → ℝ) (p : ℝ) (v : Fin m → X → Y) : Prop where
  valid : ∀ i, ∀ x ∈ T, v i x ∈ U
  start : ∀ z ∈ U, ∃ x ∈ T, ∀ i, v i x = z
  sparse : ∀ i j, i ≠ j → ∀ x ∈ T, ∀ y ∈ T, P x y ≠ 0 → v i y = v i x ∨ v j y = v j x
  local_step : ∀ i, ∀ f : Y → ℝ, ∀ x ∈ T, markovApply T P (fun y => f (v i y)) x =
     (1-p)*f (v i x) + p * markovApply U K f (v i x)

variable {Y : Type} {U : Finset Y} {K : Y → Y → ℝ} {p : ℝ} {v : Fin m → X → Y} {φ : Y → ℝ}

lemma Factors.lift (h : Law T P) (hs : Factors T P U K p v) (hf : Mode U K r φ) :
    Copies T P (1-p*(1-r)) (fun i x => φ (v i x)) := by
  have he (i : Fin m) (x : X) (hx : x ∈ T) :
      markovApply T P (fun y => φ (v i y)) x = (1-p*(1-r)) * φ (v i x) := by
    rw [hs.local_step i φ x hx,hf.eigen _ (hs.valid i x hx)]
    ring
  refine ⟨he,?_,fun i x hx => hf.bounded _ (hs.valid i x hx)⟩
  intro i j hij x hx
  exact separate_moves h hx (he i x hx) (he j x hx) (fun y hy hne =>
    (hs.sparse i j hij x hx y hy hne).imp (congrArg φ) (congrArg φ))

theorem obstruction [DecidableEq X] (h : Law T P) (hs : Factors T P U K p v)
    (hf : Mode U K r φ) (hr : 1/2 ≤ 1 - p*(1-r)) (he : 0 < ε) (hc : p*(1-r) ≤ ε / n)
    (hn : 0 < n) (hm : 0 < m) (hnm : 256*(n:ℝ) ≤ (m:ℝ)^2) (hd : 0 < δ) (hu : δ ≤ 1/4)
    (μ : X → ℝ) (ht : ∀ x ∈ T, tv T (markovPow T P t x) μ ≤ δ) :
    n * Real.log (n/δ) / (10*ε) ≤ t := by
  obtain ⟨a,ha,b,hb,hab⟩ := hf.apart
  obtain ⟨x,hx,hx'⟩ := hs.start a ha
  obtain ⟨y,hy,hy'⟩ := hs.start b hb
  obtain ⟨h1,h2⟩ := separation h (hs.lift h hf) hr hm hx hy
    (fun i => congrArg φ (hx' i)) (fun i => congrArg φ (hy' i)) hab hu (ht x hx) (ht y hy)
  exact reverse_time hn hr hd he (by rwa [sub_sub_cancel])
    (time_cost hnm (pow_nonneg (by linarith) _) h1 h2)

end Rising.Slow
end
end


/-! ## Detailed -/
section
/-! # Detailed balance on the actual support at all temperatures -/

open Rising.Slow
open ColoringFiveQuarters Filter Topology
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


lemma good_mass (hB : 0 ≤ B) (hx : x ∈ states G q B) : 0 < Thermal.weight G B x := by
  rcases hB.eq_or_lt with rfl|hb
  · rw [on_support hx]
    exact zero_lt_one
  · exact pow_pos hb _

lemma same_fiber (hx : x ∈ states G q B) (hy : y ∈ states G q B) (a : Finset V) :
    Thermal.weight G B x * conditional G q B a x y =
      Thermal.weight G B y * conditional G q B a y x := by
  by_cases h : outside a x = outside a y
  · simp only [conditional,fiber,h,mem_filter,hx,hy,and_self,if_true]
    ring
  · simp [conditional,fiber,h,Ne.symm h]

lemma detailed (hB : 0 ≤ B) (hη : 0 ≤ η) (hu : η ≤ 1) [Nonempty V] :
    Balance (states G q B) (Thermal.weight G B) (kernel G q B η) := by
  refine ⟨⟨fun x _ y _ => kernel_nn G hB hη hu q x y,fun _ hx => kernel_row hB η hx⟩,
    fun _ hx => good_mass hB hx,?_⟩
  intro x hx y hy
  unfold kernel draw
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  change Thermal.weight G B x * (weight G η e * conditional G q B (block e) x y) =
    Thermal.weight G B y * (weight G η e * conditional G q B (block e) y x)
  rw [mul_left_comm,same_fiber hx hy,mul_left_comm]

lemma escape (hB : 0 ≤ B) (hη : 0 ≤ η) (hu : η ≤ 1) [Nonempty V]
    (hr : 0 ≤ r) (ha : ∀ i, 1-r ≤ conditional G q B {i} x x) :
    1 - (r+η) ≤ kernel G q B η x x := by
  have ht (i : V) : 1 - (r+η) ≤ ∑ j, chance G η i j * conditional G q B {i,j} x x := by
    have he : 1-η ≤ chance G η i i := by
      rw [chance,if_pos rfl]
      exact le_add_of_nonneg_right (ite_nonneg (by positivity) le_rfl)
    have hn : chance G η i i ≤ 1 := (single_le_sum (f := chance G η i)
      (fun j _ => chance_nn G hη hu i j) (mem_univ i)).trans_eq (chance_sum G η i)
    refine le_trans ?_ (single_le_sum (f := fun j => chance G η i j *
      conditional G q B {i,j} x x) (fun j _ => mul_nonneg (chance_nn G hη hu i j)
        (conditional_nn G hB _ _ _ _)) (mem_univ i))
    rw [insert_eq_of_mem (mem_singleton_self i)]
    have hp := mul_le_mul_of_nonneg_left (ha i) (chance_nn G hη hu i i)
    nlinarith only [hp,he,mul_le_mul_of_nonneg_right hn hr]
  change 1-(r+η) ≤ draw G η (fun e => conditional G q B (block e) x x)
  rw [draw_rows,le_div_iff₀' (size_pos V)]
  simpa only [sum_const,card_univ,nsmul_eq_mul,block] using sum_le_sum (s := univ) fun i _ => ht i

end Rising.Low
end
end


/-! ## PaletteTrap -/
section
/-! # A permutation on a complete graph has small escape probability -/

open Rising.Slow
open ColoringFiveQuarters Filter Topology
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


lemma singleton_count (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ) (i : V)
    (x : V → ℕ) : (fiber G q B {i} x).card ≤ q := by
  refine le_trans (b := (range q).card) ?_ (card_range q).le
  refine card_le_card_of_injOn (fun y => y i) ?_ ?_
  · intro y hy
    exact in_space.mp (subspace G q B (mem_filter.mp hy).1) i
  · intro y hy z hz he
    funext j
    by_cases hj : j=i
    · subst j
      exact he
    have hj' : j ∉ ({i} : Finset V) := by simpa using hj
    exact congrFun ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) ⟨j,hj'⟩

lemma single_stay (hB : 0 ≤ B) (hx : x ∈ states G q B) (he : Thermal.weight G B x = 1)
    (i : V) (hc : ∀ y ∈ fiber G q B {i} x, y ≠ x → Thermal.weight G B y ≤ B) :
    1 - (q:ℝ)*B ≤ conditional G q B {i} x x := by
  let T := fiber G q B {i} x
  let Z' := ∑ y ∈ T, Thermal.weight G B y
  have ht : x ∈ T := fiber_self hx _
  have hZ : 0 < Z' := cond_pos hB _ hx
  have hc' : (∑ y ∈ T.erase x, Thermal.weight G B y) ≤ (q:ℝ)*B := by
    refine (sum_le_sum (g := fun _ => B) (fun y hy =>
      hc y (mem_of_mem_erase hy) (mem_erase.mp hy).1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card (erase_subset x T)).trans (singleton_count G q B i x))) hB
  have hb : Z' ≤ 1+q*B := by
    unfold Z'
    rw [← sum_erase_add _ _ ht,he,add_comm]
    exact add_le_add le_rfl hc'
  rw [conditional,if_pos ht,he]
  refine le_trans ?_ (one_div_le_one_div_of_le hZ hb)
  rw [le_div_iff₀ (by positivity : 0 < 1+(q:ℝ)*B)]
  nlinarith [sq_nonneg ((q:ℝ)*B)]

lemma state_iff : x ∈ states G q B ↔ x ∈ space V q ∧
    (B = 0 → ∀ i j, G.Adj i j → x i ≠ x j) := by
  by_cases hb : B = 0
  · subst B
    rw [states_zero,Ω,mem_filter]
    simp only [forall_const]
    rfl
  · rw [states,if_neg hb]
    simp [hb]

abbrev complete (q : ℕ) := (⊤ : SimpleGraph (Fin q))
def paint (σ : Equiv.Perm (Fin q)) (i : Fin q) : ℕ := (σ i).val

lemma paint_legal (σ : Equiv.Perm (Fin q)) : paint σ ∈ states (complete q) q 0 := by
  refine state_iff.mpr ⟨in_space.mpr (fun i => mem_range.mpr (σ i).isLt),fun _ => ?_⟩
  intro i j hij he
  exact hij.ne (σ.injective (Fin.ext he))

lemma paint_weight (σ : Equiv.Perm (Fin q)) (B : ℝ) :
    Thermal.weight (complete q) B (paint σ) = 1 := by
  have hh := on_support (paint_legal σ)
  unfold Thermal.weight at *
  by_cases h : (Potts.mono (complete q) (paint σ)).card = 0
  · rw [h,pow_zero]
  · rw [zero_pow h] at hh
    exact (zero_ne_one hh).elim

lemma paint_single (hB : 0 ≤ B) (h1 : B ≤ 1) (σ : Equiv.Perm (Fin q)) (i : Fin q) :
    1 - (q:ℝ)*B ≤ conditional (complete q) q B {i} (paint σ) (paint σ) := by
  refine single_stay hB (states_subset _ _ B (paint_legal σ)) (paint_weight σ B) i ?_
  intro y hy hne
  have ha := in_space.mp (subspace _ _ _ (mem_filter.mp hy).1) i
  obtain ⟨j,hj⟩ := σ.surjective ⟨y i,mem_range.mp ha⟩
  have he : paint σ j = y i := congrArg Fin.val hj
  have he' (k : Fin q) (hk : k ≠ i) : y k = paint σ k :=
    congrFun (mem_filter.mp hy).2 ⟨k,by simpa using hk⟩
  have hn : j ≠ i := by
    rintro rfl
    apply hne
    exact funext fun k => if hk : k = j then by rw [hk,he] else he' k hk
  have hm : s(j,i) ∈ Potts.mono (complete q) y :=
    Potts.Counting.mem_mono_mk.mpr ⟨(SimpleGraph.top_adj _ _).mpr hn,(he' j hn).trans he⟩
  exact pow_le_of_le_one hB h1 (card_pos.mpr ⟨_,hm⟩).ne'

end Rising.Low
end
end


/-! ## CliqueMode -/
section
/-! # A slow mode supported on a clique -/

open Rising.Slow
open ColoringFiveQuarters Filter Topology
open Optimal.Split (outside)
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


lemma clique_mode (hq : 2 ≤ q) (hB : 0 ≤ B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1) :
    ∃ r : ℝ, 1 - 2*(q*B+η) ≤ r ∧ |r| ≤ 1 ∧ ∃ g,
      Mode (states (complete q) q B) (kernel (complete q) q B η) r g := by
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,hq⟩
  let e := Equiv.refl (Fin q)
  let τ := Equiv.swap i j
  let _ : Nonempty (Fin q) := ⟨i⟩
  have hx (σ : Equiv.Perm (Fin q)) := states_subset _ _ B (paint_legal σ)
  have hd (σ : Equiv.Perm (Fin q)) :
      1 - (q*B+η) ≤ kernel (complete q) q B η (paint σ) (paint σ) :=
    escape hB hη hu (by positivity) (paint_single hB h1 σ)
  have hn : paint e ≠ paint τ := by
    intro he
    have hh := congrFun he i
    change i.val = (Equiv.swap i j i).val at hh
    rw [Equiv.swap_apply_left] at hh
    exact zero_ne_one hh
  exact traps (detailed hB hη hu) (hx e) (hx τ) hn
    ((paint_weight e B).trans (paint_weight τ B).symm) (hd e) (hd τ)

end Rising.Low
end
end


/-! ## Batch -/
section
/-! # Disjoint copies and isolated remainder vertices -/

open Finset Function ColoringFiveQuarters Thermal Rising.Low
open Optimal.Split (outside)
noncomputable section
namespace Rising.Batch
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U} [DecidableRel H.Adj]
  {m l q : ℕ} {B η : ℝ} {c d : Fin m} {u v : U}

abbrev Vertex (U : Type) (m l : ℕ) := (Fin m × U) ⊕ Fin l

def node (l : ℕ) (c : Fin m) (u : U) : Vertex U m l := Sum.inl (c,u)
omit [Fintype U] [DecidableEq U] in
lemma node_inj (l : ℕ) (c : Fin m) : Injective (node (U := U) l c) := by
  intro i j he
  exact (Prod.mk.inj (Sum.inl.inj he)).2

omit [Fintype U] [DecidableEq U] in
lemma node_eq : node l c u = node l d v ↔ c = d ∧ u = v := by simp [node]

def conn (H : SimpleGraph U) : Vertex U m l → Vertex U m l → Prop
  | .inl (i,a), .inl (j,b) => i = j ∧ H.Adj a b
  | _, _ => False

def graph (H : SimpleGraph U) (m l : ℕ) : SimpleGraph (Vertex U m l) where
  Adj := conn H
  symm := by
    constructor
    rintro (⟨i,a⟩|e) (⟨j,b⟩|e') h
    · exact ⟨h.1.symm,h.2.symm⟩
    all_goals exact False.elim h
  loopless := by
    constructor
    rintro (⟨i,a⟩|e) h
    · exact h.2.ne rfl
    · exact h

instance (m l : ℕ) : DecidableRel (graph H m l).Adj := by
  rintro (⟨i,a⟩|e) (⟨j,b⟩|e')
  · exact inferInstanceAs (Decidable (i = j ∧ H.Adj a b))
  all_goals exact isFalse id

lemma count (U : Type) [Fintype U] (m l : ℕ) :
    Fintype.card (Vertex U m l) = m * Fintype.card U + l := by simp [Vertex]

lemma neighbors (H : SimpleGraph U) [DecidableRel H.Adj] (l : ℕ) (c : Fin m) (u : U) :
    (graph H m l).neighborFinset (node l c u) = (H.neighborFinset u).image (node l c) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset,mem_image]
  rcases y with ⟨d,v⟩|z
  · change c = d ∧ H.Adj u v ↔ ∃ b ∈ H.neighborFinset u, node l c b = node l d v
    simp only [node_eq,SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨v,h.2,h.1,rfl⟩,by rintro ⟨b,hb,h,rfl⟩; exact ⟨h,hb⟩⟩
  · exact iff_of_false id (by rintro ⟨b,hb,he⟩; cases he)

omit [DecidableEq U] in
lemma idle_neighbors (H : SimpleGraph U) [DecidableRel H.Adj] (m : ℕ) (z : Fin l) :
    (graph H m l).neighborFinset (Sum.inr z) = ∅ := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  exact iff_of_false id (notMem_empty _)

lemma max_degree (H : SimpleGraph U) [DecidableRel H.Adj] (hm : 0 < m) (l : ℕ) :
    (graph H m l).maxDegree = H.maxDegree := by
  have he (c : Fin m) (u : U) : (graph H m l).degree (node l c u) = H.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,neighbors,card_image_of_injective _ (node_inj _ _),
      SimpleGraph.card_neighborFinset_eq_degree]
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (⟨c,u⟩|z)
    · exact (he c u).le.trans (H.degree_le_maxDegree _)
    · rw [← SimpleGraph.card_neighborFinset_eq_degree,idle_neighbors,card_empty]
      exact Nat.zero_le _
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro u
    exact (he ⟨0,hm⟩ u).symm.le.trans ((graph H m l).degree_le_maxDegree _)

end Rising.Batch
end
end


/-! ## CopyState -/
section
/-! # Restriction, insertion and the conditional support in one copy -/

open Finset Function ColoringFiveQuarters Thermal Rising.Low
open Optimal.Split (outside)
noncomputable section
namespace Rising.Batch
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U} [DecidableRel H.Adj]
  {m l q : ℕ} {B η : ℝ} {c d : Fin m} {u v : U}
variable {x y : Vertex U m l → ℕ} {a : Finset U} {z : U → ℕ}

def view (c : Fin m) (x : Vertex U m l → ℕ) (i : U) := x (node l c i)

def put (c : Fin m) (x : Vertex U m l → ℕ) (z : U → ℕ) : Vertex U m l → ℕ
  | .inl (d,i) => if d = c then z i else x (node l d i)
  | .inr j => x (.inr j)

omit [Fintype U] [DecidableEq U] in
lemma view_put (c : Fin m) (x : Vertex U m l → ℕ) (z : U → ℕ) :
    view c (put c x z) = z := by
  funext i
  simp [view,put,node]

omit [Fintype U] [DecidableEq U] in
lemma view_other (x : Vertex U m l → ℕ) (z : U → ℕ) (h : d ≠ c) :
    view d (put c x z) = view d x := by
  funext i
  simp [view,put,node,h]

lemma legal (hx : x ∈ states (graph H m l) q B) (c : Fin m) : view c x ∈ states H q B := by
  obtain ⟨ha,hb⟩ := state_iff.mp hx
  refine state_iff.mpr ⟨in_space.mpr (fun i => in_space.mp ha (node l c i)),?_⟩
  exact fun h i j hij => hb h (node l c i) (node l c j) ⟨rfl,hij⟩

lemma assemble (ha : ∀ d, view d x ∈ states H q B)
    (hb : ∀ j, x (.inr j) ∈ range q) : x ∈ states (graph H m l) q B := by
  refine state_iff.mpr ⟨in_space.mpr ?_,?_⟩
  · rintro (⟨d,i⟩|j)
    · exact in_space.mp (subspace _ _ _ (ha d)) i
    · exact hb j
  · rintro h (⟨c,i⟩|j) (⟨d,k⟩|a) hh
    · obtain ⟨rfl,hadj⟩ := (show c = d ∧ H.Adj i k from hh)
      exact (state_iff.mp (ha c)).2 h i k hadj
    all_goals exact False.elim hh

lemma repeat_state (hq : 0 < q) (m l : ℕ) (hz : z ∈ states H q B) :
    ∃ x ∈ states (graph H m l) q B, ∀ c, view c x = z :=
  ⟨Sum.elim (fun p : Fin m × U => z p.2) (fun _ => 0),
    assemble (fun _ => hz) (fun _ => mem_range.mpr hq),fun _ => rfl⟩

lemma put_legal (hx : x ∈ states (graph H m l) q B) (c : Fin m) (hz : z ∈ states H q B) :
    put c x z ∈ states (graph H m l) q B := by
  refine assemble (fun d => ?_) (fun j => in_space.mp (subspace _ _ _ hx) (Sum.inr j))
  by_cases he : d = c
  · rwa [he,view_put]
  · rw [view_other _ _ he]
    exact legal hx d

lemma fiber_view (hy : y ∈ fiber (graph H m l) q B (a.image (node l c)) x) :
    view c y ∈ fiber H q B a (view c x) := by
  obtain ⟨hy',hh⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨legal hy' c,funext fun i => ?_⟩
  exact congrFun hh ⟨node l c i,by simpa [mem_image,node_eq] using i.2⟩

lemma fiber_put (hx : x ∈ states (graph H m l) q B)
    (hz : z ∈ fiber H q B a (view c x)) :
    put c x z ∈ fiber (graph H m l) q B (a.image (node l c)) x := by
  refine mem_filter.mpr ⟨put_legal hx c (mem_filter.mp hz).1,?_⟩
  funext i
  rcases i with ⟨⟨d,u⟩|j,hi⟩
  · change (if d = c then z u else x (node l d u)) = x (node l d u)
    split
    · rename_i he
      subst d
      exact congrFun (mem_filter.mp hz).2 ⟨u,fun h => hi (mem_image_of_mem _ h)⟩
    · rfl
  · rfl

lemma put_back (hy : y ∈ fiber (graph H m l) q B (a.image (node l c)) x) :
    put c x (view c y) = y := by
  funext i
  have h (u) (hu : u ∉ a.image (node l c)) : x u = y u :=
    (congrFun (mem_filter.mp hy).2 ⟨u,hu⟩).symm
  rcases i with ⟨d,v⟩|j
  · change (if d = c then view c y v else x (node l d v)) = y (node l d v)
    split
    · subst d
      rfl
    · rename_i hd
      exact h _ (by simp [mem_image,node_eq,Ne.symm hd])
  · exact h _ (by simp [node])

end Rising.Batch
end
end


/-! ## CopyMass -/
section
/-! # Exact cancellation of the Gibbs factors outside a selected copy -/

open Potts (mono)
open Finset Function ColoringFiveQuarters Thermal Rising.Low
open Optimal.Split (outside)
noncomputable section
namespace Rising.Batch
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U} [DecidableRel H.Adj]
  {m l q : ℕ} {B η : ℝ} {c d : Fin m} {u v : U}
variable {x y : Vertex U m l → ℕ} {a : Finset U} {z : U → ℕ}

def imageEdges (H : SimpleGraph U) [DecidableRel H.Adj] (x : Vertex U m l → ℕ) (c : Fin m) :=
  (mono H (view c x)).image (Sym2.map (node l c))

lemma separate (H : SimpleGraph U) [DecidableRel H.Adj] (x : Vertex U m l → ℕ) :
    (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (imageEdges H x) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  obtain ⟨s,_,hs⟩ := mem_image.mp hf
  induction p using Sym2.ind with
  | h a b =>
    induction s using Sym2.ind with
    | h c d =>
      simp only [Sym2.map_mk,Sym2.eq_iff,node_eq] at hs
      exact hij (hs.elim (fun h => h.1.1.symm) (fun h => h.1.1.symm))

lemma decompose (H : SimpleGraph U) [DecidableRel H.Adj] (x : Vertex U m l → ℕ) :
    mono (graph H m l) x = univ.biUnion (imageEdges H x) := by
  ext e
  rw [mem_biUnion]
  constructor
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨hadj,heq⟩ := Potts.Counting.mem_mono_mk.mp he
      rcases a with ⟨i,u⟩|p <;> rcases b with ⟨j,v⟩|t
      · obtain ⟨rfl,h⟩ := (show i = j ∧ H.Adj u v from hadj)
        exact ⟨i,mem_univ _,mem_image.mpr ⟨s(u,v),Potts.Counting.mem_mono_mk.mpr
          ⟨h,heq⟩,Sym2.map_mk _ u v⟩⟩
      all_goals exact False.elim hadj
  · rintro ⟨i,_,he⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.ind with
    | h a b =>
      obtain ⟨hadj,heq⟩ := Potts.Counting.mem_mono_mk.mp hp
      rw [Sym2.map_mk]
      exact Potts.Counting.mem_mono_mk.mpr ⟨⟨rfl,hadj⟩,heq⟩

lemma factor (H : SimpleGraph U) [DecidableRel H.Adj] (x : Vertex U m l → ℕ) (B : ℝ) :
    Thermal.weight (graph H m l) B x = ∏ i, Thermal.weight H B (view i x) := by
  unfold Thermal.weight
  rw [decompose,card_biUnion (separate H x),prod_pow_eq_pow_sum]
  exact congrArg (fun n : ℕ => B ^ n) (sum_congr rfl fun _ _ =>
    card_image_of_injective _ (Sym2.map.injective (node_inj _ _)))

def exterior (H : SimpleGraph U) [DecidableRel H.Adj] (B : ℝ) (c : Fin m)
    (x : Vertex U m l → ℕ) :=
  ∏ d ∈ univ.erase c, Thermal.weight H B (view d x)

lemma exterior_pos (hB : 0 ≤ B) (hx : x ∈ states (graph H m l) q B) (c : Fin m) :
    0 < exterior H B c x :=
  prod_pos fun d _ => good_mass hB (legal hx d)

lemma put_weight (H : SimpleGraph U) [DecidableRel H.Adj] (B : ℝ)
    (x : Vertex U m l → ℕ) (c : Fin m) (z : U → ℕ) :
    Thermal.weight (graph H m l) B (put c x z) = exterior H B c x * Thermal.weight H B z := by
  rw [factor,← Finset.prod_erase_mul _ _ (mem_univ c), view_put]
  exact congrArg (· * _) (prod_congr rfl fun d hd => by rw [view_other _ _ (mem_erase.mp hd).1])

lemma norm_put (hx : x ∈ states (graph H m l) q B) (c : Fin m) (a : Finset U) :
    (∑ y ∈ fiber (graph H m l) q B (a.image (node l c)) x, Thermal.weight (graph H m l) B y) =
      exterior H B c x * ∑ z ∈ fiber H q B a (view c x), Thermal.weight H B z := by
  rw [mul_sum]
  symm
  exact sum_nbij' (put c x) (view c) (fun _ hz => fiber_put hx hz)
    (fun _ hy => fiber_view hy) (fun z _ => view_put c x z)
    (fun _ hy => put_back hy) (fun z _ => (put_weight H B x c z).symm)

end Rising.Batch
end
end


/-! ## Scan -/
section
/-! # Conditional expectations for a fixed root of the block update -/

open Finset Function ColoringFiveQuarters Thermal Rising.Low
open Optimal.Split (outside)
noncomputable section
namespace Rising.Batch
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U} [DecidableRel H.Adj]
  {m l q : ℕ} {B η : ℝ} {c d : Fin m} {u v : U}
variable {x y : Vertex U m l → ℕ} {a : Finset U} {z : U → ℕ}

def scan (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ) (B η : ℝ) (f : (U → ℕ) → ℝ)
    (x : U → ℕ) (i : U) :=
  ∑ j, chance H η i j * markovApply (states H q B) (conditional H q B {i,j}) f x

lemma scan_eq (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ) (B η : ℝ) (f : (U → ℕ) → ℝ)
    (x : U → ℕ) :
    markovApply (states H q B) (kernel H q B η) f x =
      (∑ i, scan H q B η f x i) / Fintype.card U := by
  have hd : markovApply (states H q B) (kernel H q B η) f x =
      draw H η (fun e => markovApply (states H q B) (conditional H q B (block e)) f x) := by
    change (∑ y ∈ states H q B, draw H η (fun e => conditional H q B (block e) x y) * f y) = _
    simp only [markovApply,draw,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [hd,draw_rows]
  rfl

lemma cond_apply (H : SimpleGraph U) [DecidableRel H.Adj] (q : ℕ) (B : ℝ) (a : Finset U)
    (f : (U → ℕ) → ℝ) (z : U → ℕ) :
    markovApply (states H q B) (conditional H q B a) f z =
      ∑ y ∈ fiber H q B a z, conditional H q B a z y * f y := by
  symm
  apply sum_subset (show fiber H q B a z ⊆ states H q B from filter_subset _ _)
  intro y _ hy
  rw [conditional,if_neg hy,zero_mul]

lemma cond_lift (hB : 0 ≤ B) (hx : x ∈ states (graph H m l) q B)
    (c : Fin m) (a : Finset U) (f : (U → ℕ) → ℝ) :
    markovApply (states (graph H m l) q B) (conditional (graph H m l) q B (a.image (node l c)))
        (fun y => f (view c y)) x =
      markovApply (states H q B) (conditional H q B a) f (view c x) := by
  rw [cond_apply,cond_apply]
  symm
  refine sum_nbij' (put c x) (view c) (fun _ hz => fiber_put hx hz)
    (fun _ hy => fiber_view hy) (fun z _ => view_put c x z)
    (fun _ hy => put_back hy) ?_
  intro z hz
  rw [conditional,if_pos hz,conditional,if_pos (fiber_put hx hz),view_put,put_weight,
    norm_put hx,mul_div_mul_left _ _ (exterior_pos hB hx c).ne']

lemma chance_inside (H : SimpleGraph U) [DecidableRel H.Adj] (η : ℝ) (l : ℕ) (c : Fin m)
    (u v : U) : chance (graph H m l) η (node l c u) (node l c v) = chance H η u v := by
  have he : choices (graph H m l) (node l c u) = (choices H u).image (node l c) := by
    rw [choices,neighbors,choices]
    simp only [image_nonempty]
    split
    · rfl
    · rw [image_singleton]
  have hh : node l c v ∈ (choices H u).image (node l c) ↔ v ∈ choices H u := by
    simp [mem_image,node_eq]
  rw [chance,chance,he,card_image_of_injective _ (node_inj _ _)]
  simp only [node_eq,true_and,hh]

lemma chance_near (H : SimpleGraph U) [DecidableRel H.Adj] {i j : U}
    (h : chance H η i j ≠ 0) : j = i ∨ H.Adj i j := by
  by_contra! hn
  apply h
  simp only [chance,if_neg hn.1,zero_add,choices]
  split
  · rw [if_neg (fun hh => hn.2 ((H.mem_neighborFinset i j).mp hh))]
  · simp [hn.1]

lemma scan_lift (hB : 0 ≤ B) (hx : x ∈ states (graph H m l) q B) (c : Fin m)
    (f : (U → ℕ) → ℝ) (u : U) (η : ℝ) :
    scan (graph H m l) q B η (fun y => f (view c y)) x (node l c u) =
      scan H q B η f (view c x) u := by
  unfold scan
  rw [← sum_subset (subset_univ ((univ : Finset U).image (node l c))) ?_,
    sum_image (node_inj l c).injOn]
  · refine sum_congr rfl fun v _ => ?_
    have hh := cond_lift hB hx c {u,v} f
    rw [image_insert,image_singleton] at hh
    rw [chance_inside,hh]
  · intro j _ hj
    have he : chance (graph H m l) η (node l c u) j = 0 := by
      by_contra hn
      apply hj
      rcases chance_near _ hn with h|h
      · exact mem_image.mpr ⟨u,mem_univ _,h.symm⟩
      · have hh := ((graph H m l).mem_neighborFinset _ _).mpr h
        rw [neighbors] at hh
        exact image_mono (node l c) (subset_univ _) hh
    rw [he,zero_mul]

end Rising.Batch
end
end


/-! ## OtherRoots -/
section
/-! # Updates outside the selected copy leave its observables unchanged -/

open Finset Function ColoringFiveQuarters Thermal Rising.Low
open Optimal.Split (outside)
noncomputable section
namespace Rising.Batch
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U} [DecidableRel H.Adj]
  {m l q : ℕ} {B η : ℝ} {c d : Fin m} {u v : U}
variable {x y : Vertex U m l → ℕ} {a : Finset U} {z : U → ℕ}

def part (U : Type) [Fintype U] [DecidableEq U] (l : ℕ) (c : Fin m) : Finset (Vertex U m l) :=
  univ.image (node l c)

lemma exclusive (h : c ≠ d) (i : Vertex U m l) : i ∉ part U l c ∨ i ∉ part U l d := by
  refine or_iff_not_imp_left.mpr fun hn hh => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp (not_not.mp hn)
  obtain ⟨v,_,he⟩ := mem_image.mp hh
  exact h (node_eq.mp he).1.symm

lemma confined {i j : Vertex U m l} (hi : i ∉ part U l c)
    (hn : chance (graph H m l) η i j ≠ 0) : j ∉ part U l c := by
  rcases chance_near _ hn with rfl|he
  · exact hi
  · intro hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    have hh := ((graph H m l).mem_neighborFinset _ _).mpr he.symm
    rw [neighbors] at hh
    exact hi (image_mono (node l c) (subset_univ _) hh)

lemma unchanged {i j : Vertex U m l} (hi : i ∉ part U l c)
    (hn : chance (graph H m l) η i j ≠ 0)
    (hy : y ∈ fiber (graph H m l) q B {i,j} x) : view c y = view c x := by
  funext u
  have hu : node l c u ∈ part U l c := mem_image_of_mem _ (mem_univ _)
  refine congrFun (mem_filter.mp hy).2 ⟨node l c u,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (h|h)
  · exact hi (h ▸ hu)
  · exact confined hi hn (h ▸ hu)

lemma sparse (h : c ≠ d) (hn : kernel (graph H m l) q B η x y ≠ 0) :
    view c y = view c x ∨ view d y = view d x := by
  by_contra! he
  apply hn
  unfold kernel draw
  refine sum_eq_zero fun e _ => ?_
  by_cases hw : chance (graph H m l) η e.1 e.2 = 0
  · rw [Low.weight,hw,zero_div,zero_mul]
  have hy : y ∉ fiber (graph H m l) q B (block e) x := by
    intro hy
    rcases exclusive h e.1 with hi|hi
    · exact he.1 (unchanged hi hw hy)
    · exact he.2 (unchanged hi hw hy)
  simp only [if_neg hy,mul_zero]

lemma scan_other (hB : 0 ≤ B) (hx : x ∈ states (graph H m l) q B)
    {i : Vertex U m l} (hi : i ∉ part U l c) (f : (U → ℕ) → ℝ) (η : ℝ) :
    scan (graph H m l) q B η (fun y => f (view c y)) x i = f (view c x) := by
  calc
    _ = ∑ j, chance (graph H m l) η i j * f (view c x) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hn : chance (graph H m l) η i j = 0
      · rw [hn,zero_mul,zero_mul]
      refine congrArg (chance (graph H m l) η i j * ·) ?_
      have he := conditional_row hB {i,j} hx
      calc
        _ = ∑ z ∈ states (graph H m l) q B, conditional (graph H m l) q B {i,j} x z *
            f (view c x) := by
          refine sum_congr rfl fun z _ => ?_
          by_cases hz : z ∈ fiber (graph H m l) q B {i,j} x
          · simp only [unchanged hi hn hz]
          · rw [conditional,if_neg hz,zero_mul,zero_mul]
        _ = _ := by rw [← sum_mul,he,one_mul]
    _ = _ := by rw [← sum_mul,chance_sum,one_mul]

end Rising.Batch
end
end


/-! ## CopyKernel -/
section
/-! # The random-scan factorization of the Potts chain -/

open Rising.Slow
open Finset Function ColoringFiveQuarters Thermal Rising.Low
open Optimal.Split (outside)
noncomputable section
namespace Rising.Batch
variable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U} [DecidableRel H.Adj]
  {m l q : ℕ} {B η : ℝ} {c d : Fin m} {u v : U}
variable {x y : Vertex U m l → ℕ} {a : Finset U} {z : U → ℕ}

lemma local_step [Nonempty U] (hB : 0 ≤ B) (hx : x ∈ states (graph H m l) q B)
    (c : Fin m) (f : (U → ℕ) → ℝ) (η : ℝ) :
    let p : ℝ := Fintype.card U / (Fintype.card (Vertex U m l) : ℝ)
    markovApply (states (graph H m l) q B) (kernel (graph H m l) q B η)
        (fun y => f (view c y)) x =
      (1-p)*f (view c x) + p * markovApply (states H q B) (kernel H q B η) f (view c x) := by
  let S := scan (graph H m l) q B η (fun y => f (view c y)) x
  let T := scan H q B η f (view c x)
  let a := f (view c x)
  have he : ∑ i, (S i - a) = ∑ u, (T u - a) := by
    rw [← sum_subset (subset_univ (part U l c)) ?_]
    · rw [part,sum_image (node_inj _ _).injOn]
      exact sum_congr rfl fun u _ => congrArg (· - a) (scan_lift hB hx c f u η)
    · intro i _ hi
      exact sub_eq_zero.mpr (scan_other hB hx hi f η)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ,card_univ] at he
  let _ : Nonempty (Vertex U m l) := ⟨node l c (Classical.arbitrary U)⟩
  have hn := size_pos (Vertex U m l)
  have hu := size_pos U
  dsimp only
  rw [scan_eq,scan_eq]
  change (∑ i, S i) / Fintype.card (Vertex U m l) =
    (1-Fintype.card U/(Fintype.card (Vertex U m l):ℝ))*a +
      Fintype.card U/(Fintype.card (Vertex U m l):ℝ) * ((∑ u, T u)/Fintype.card U)
  field_simp
  linarith

theorem factors [Nonempty U] (H : SimpleGraph U) [DecidableRel H.Adj] (m l : ℕ)
    (hq : 0 < q) (hB : 0 ≤ B) (η : ℝ) :
    Factors (states (graph H m l) q B) (kernel (graph H m l) q B η)
      (states H q B) (kernel H q B η)
      ((Fintype.card U:ℝ) / Fintype.card (Vertex U m l)) view where
  valid c _ hx := legal hx c
  start _ hz := repeat_state hq m l hz
  sparse _ _ h _ _ _ _ hn := sparse h hn
  local_step c f _ hx := local_step hB hx c f η

end Rising.Batch
end
end


/-! ## CliqueClock -/
section
/-! # From clique escape to a lower bound in the total number of vertices -/

open Rising.Slow Rising.Batch
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def minimum (q : ℕ) := 1024 * q^2

lemma sizes {n : ℕ} (hq : 2 ≤ q) (hn : minimum q ≤ n) :
    0 < n ∧ 0 < n/q ∧ 4*q ≤ n ∧ 256*(n:ℝ) ≤ ((n/q:ℕ):ℝ)^2 := by
  have hp : 0 < q := by omega
  let m := n/q
  have hm : 1024*q ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by unfold minimum at hn; nlinarith)
  have he : n = m*q + n%q := by rw [Nat.mul_comm m q,add_comm]; exact (Nat.mod_add_div n q).symm
  have hb := Nat.mod_lt n hp
  have ht : q ≤ m*q := Nat.le_mul_of_pos_left q (by omega)
  have hm' : 4*q ≤ n := by unfold minimum at hn; nlinarith
  refine ⟨by omega,show 0 < m by omega,hm',?_⟩
  have hh : 256*n ≤ m^2 := calc
    _ ≤ 256*(2*(m*q)) := by omega
    _ = m*(512*q) := by ring
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left m (by omega)
  exact_mod_cast hh

lemma time_scale {n : ℕ} (hq : 2 ≤ q) (hn : 4*q ≤ n) (_hB : 0 ≤ B) (hη : 0 ≤ η)
    (hr : 1-2*(q*B+η) ≤ r) (hu : |r| ≤ 1) :
    1/2 ≤ 1 - (q:ℝ)/n*(1-r) ∧
      (q:ℝ)/n*(1-r) ≤ 2*(q:ℝ)^2*(B+η)/n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hqn : 4*(q:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  rw [div_mul_eq_mul_div]
  constructor
  · rw [le_sub_comm,div_le_iff₀ hn']
    nlinarith [(abs_le.mp hu).1]
  · refine div_le_div_of_nonneg_right ?_ hn'.le
    have ha : 1-r ≤ 2*(q:ℝ)*(B+η) := by nlinarith [le_mul_of_one_le_left hη hq']
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg q)]

abbrev cliques (q n : ℕ) := graph (complete q) (n/q) (n%q)

abbrev Nodes (q n : ℕ) := Vertex (Fin q) (n/q) (n%q)

lemma node_count (q n : ℕ) : Fintype.card (Nodes q n) = n := by
  unfold Nodes
  rw [Batch.count,Fintype.card_fin,Nat.mul_comm,add_comm,Nat.mod_add_div]

lemma degree {n : ℕ} (hq : 2 ≤ q) (hn : minimum q ≤ n) :
    (cliques q n).maxDegree = q-1 := by
  change (graph (complete q) (n/q) (n%q)).maxDegree = _
  rw [Batch.max_degree _ (sizes hq hn).2.1]
  exact (SimpleGraph.maxDegree_top (V := Fin q)).trans (by rw [Fintype.card_fin])

theorem lower {δ : ℝ} {n t : ℕ} (hq : 2 ≤ q) (hn : minimum q ≤ n)
    (hB : 0 ≤ B) (h1 : B ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1) (hp : 0 < B+η)
    (hd : 0 < δ) (hd1 : δ ≤ 1/4)
    (ht : ∀ x ∈ states (cliques q n) q B, distance (cliques q n) q B η t x ≤ δ) :
    (n:ℝ)*Real.log (n/δ)/(20*(q:ℝ)^2*(B+η)) ≤ t := by
  obtain ⟨hn',hm,h4,hs⟩ := sizes hq hn
  let _ : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  let _ : Nonempty (Vertex (Fin q) (n/q) (n%q)) :=
    Fintype.card_pos_iff.mp (by rw [node_count]; exact hn')
  obtain ⟨r,hr,hr',φ,hφ⟩ := clique_mode hq hB h1 hη hu
  have hF := factors (complete q) (n/q) (n%q) (show 0 < q by omega) hB η
  rw [Fintype.card_fin,node_count] at hF
  obtain ⟨ha,hc⟩ := time_scale hq h4 hB hη hr hr'
  have he : 0 < 2*(q:ℝ)^2*(B+η) := by
    have : 0 < q := by omega
    positivity
  have hl := obstruction (detailed hB hη hu).toLaw hF hφ ha he hc hn' hm hs hd hd1
    (gibbs (cliques q n) q B) ht
  rwa [show 20*(q:ℝ)^2*(B+η) = 10*(2*(q:ℝ)^2*(B+η)) by ring]

end Rising.Low
end
end


/-! ## TheoremJ -/
section
/-! # Theorem J. Sharp dependence on temperature and on the pair-update probability -/

open Real
open Finset Function Thermal
noncomputable section
namespace Rising.Low
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q Q m : ℕ} {s u a : Finset V} {x y z σ : V → ℕ}
  {i j : V} {B η r D : ℝ} {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}


def near (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B η δ : ℝ) (t : ℕ) :=
  ∀ x ∈ states G q B, distance G q B η t x ≤ δ

lemma least_time [Nonempty V] {δ : ℝ} (hf : Fast G q B η r)
    (hr : 0 < r) (hd : 0 < δ) (hd1 : δ ≤ 1/2) :
    ∃ t : ℕ, IsLeast {t | near G q B η δ t} t ∧
      (t:ℝ) ≤ (r+2)*Fintype.card V*log (Fintype.card V/δ) := by
  classical
  let n : ℝ := Fintype.card V
  let R := r*n*log (n/δ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hL : 0 < log (n/δ) := by linarith [log_lower hn hd hd1]
  have hn' := zero_lt_one.trans_le hn
  have ht : near G q B η δ ⌈R⌉₊ := hf _ hd hd1 _ (Nat.le_ceil R)
  have he : ∃ t, near G q B η δ t := ⟨_,ht⟩
  refine ⟨Nat.find he, ⟨Nat.find_spec he, fun _ h' => Nat.find_min' he h'⟩,
    (Nat.cast_le.mpr (Nat.find_min' he ht)).trans ?_⟩
  refine (Nat.ceil_lt_add_one (show 0 ≤ R by unfold R; positivity)).le.trans ?_
  change r*n*log (n/δ)+1 ≤ (r+2)*n*log (n/δ)
  linarith [log_scale hn hd hd1]

/-- The upper bound holds for all graphs, the matching lower bound on an explicit
family of the same order and maximum degree. Both concern the first time when
all point starts have total variation distance at most δ. -/
theorem theoremJ (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1024*q^2 ≤ n → ∀ B η δ : ℝ,
      0 ≤ B → B ≤ 1 → 0 ≤ η → η ≤ 1 → 0 < B+η → 0 < δ → δ ≤ 1/4 →
        (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n → G.maxDegree ≤ q-1 →
          ∃ t : ℕ, IsLeast {t | near G q B η δ t} t ∧
            (t:ℝ) ≤ C/(B+η) * n * log (n/δ)) ∧
        (Fintype.card (Nodes q n) = n ∧ (cliques q n).maxDegree = q-1 ∧
          ∃ t : ℕ, IsLeast {t | near (cliques q n) q B η δ t} t ∧
            n*log (n/δ)/(20*(q:ℝ)^2*(B+η)) ≤ t) := by
  have hh := hotCost_pos q
  refine ⟨hotCost q + 4,by positivity,?_⟩
  intro n hn B η δ hB h1 hη hu hp hd hd1
  have hn' := (sizes hq hn).1
  have hδ : δ ≤ 1/2 := by linarith
  have hr := div_pos hh hp
  constructor
  · intro V _ _ G _ hv hg
    let _ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    obtain ⟨t,ht,hc⟩ := least_time (upper hB h1 hη hu (G := G) (q := q) hp (by omega)) hr hd hδ
    rw [hv] at hc
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have hl : 0 < log (n/δ) := by linarith [log_lower hn1 hd hδ]
    refine ⟨t,ht,hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hl.le)⟩
    rw [add_div]
    exact add_le_add le_rfl ((le_div_iff₀ hp).mpr (by linarith))
  · have hc := node_count q n
    have hg := degree hq hn
    let _ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Nodes q n) by omega)
    obtain ⟨t,ht,_⟩ := least_time
      (upper hB h1 hη hu (G := cliques q n) (q := q) hp (by omega)) hr hd hδ
    exact ⟨hc,hg,t,ht,lower hq hn hB h1 hη hu hp hd hd1 ht.1⟩

end Rising.Low
end
end


/-! ## Dyadic -/
section
/-! # Pairwise independence under conditional sequences of fair flips -/

open Finset ColoringFiveQuarters Rising.Slow
noncomputable section
namespace Rising.Sync
variable {X Y I : Type} {T : Finset X} {P Q : X → X → ℝ} {x y : X}
  {m t u M q : ℕ} {F : Fin m → X → Y} {A C : Y → ℝ}
  {f g : X → ℝ} {L : (Y → ℝ) → ℝ} {a b d : ℝ}

def compose (T : Finset X) (P Q : X → X → ℝ) (x y : X) := ∑ z ∈ T, P x z * Q z y

lemma action (T : Finset X) (P Q : X → X → ℝ) (f : X → ℝ) (x : X) :
    markovApply T (compose T P Q) f x = markovApply T P (markovApply T Q f) x := by
  simp only [markovApply,compose,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma compose_law (h : Law T P) (h' : Law T Q) : Law T (compose T P Q) where
  nn i hi j hj := sum_nonneg fun z hz => mul_nonneg (h.nn i hi z hz) (h'.nn z hz j hj)
  row i hi := by
    unfold compose
    rw [sum_comm]
    exact (sum_congr rfl fun z hz => by rw [← mul_sum,h'.row z hz,mul_one]).trans (h.row i hi)

def coin (s : Y → Y) (A : Y → ℝ) (z : Y) := (A z + A (s z))/2
def binary (A : Y → ℝ) := ∀ y, A y = 0 ∨ A y = 1

structure ParallelStep (T : Finset X) (Q : X → X → ℝ) (F : Fin m → X → Y) (s : Y → Y)
    : Prop extends Law T Q where
  first : ∀ i A, ∀ x ∈ T,
    markovApply T Q (fun z => A (F i z)) x = coin s A (F i x)
  second : ∀ i j, i ≠ j → ∀ (A C : Y → ℝ), ∀ x ∈ T,
    markovApply T Q (fun z => A (F i z) * C (F j z)) x = coin s A (F i x) * coin s C (F j x)

structure Moments (T : Finset X) (P : X → X → ℝ) (x : X)
    (F : Fin m → X → Y) (L : (Y → ℝ) → ℝ) : Prop where
  first : ∀ i A, markovApply T P (fun z => A (F i z)) x = L A
  second : ∀ i j, i ≠ j → ∀ (A C : Y → ℝ),
    markovApply T P (fun z => A (F i z) * C (F j z)) x = L A * L C

def Grid (L : (Y → ℝ) → ℝ) (t : ℕ) :=
  ∀ A, binary A → ∃ k : ℕ, L A = k/(2:ℝ)^t

lemma propagate {s : Y → Y} (h : Moments T P x F L) (hc : ParallelStep T Q F s) :
    Moments T (compose T P Q) x F (fun A => L (coin s A)) where
  first i A := by
    rw [action,markovApply_congr _ P (hc.first i A),h.first]
  second i j he A C := by
    rw [action,markovApply_congr _ P (hc.second i j he A C),h.second _ _ he]

lemma grid_step (hm : 0 < m) (h : Moments T P x F L) (hg : Grid L t) (s : Y → Y) :
    Grid (fun A => L (coin s A)) (t+1) := by
  intro A ha
  obtain ⟨k,hk⟩ := hg A ha
  obtain ⟨l,hl⟩ := hg (fun z => A (s z)) (fun _ => ha _)
  let i : Fin m := ⟨0,hm⟩
  refine ⟨k+l,?_⟩
  have he : L (coin s A) = (L A + L (fun z => A (s z))) / 2 := by
    rw [← h.first i,← h.first i,← h.first i]
    simp only [coin,markovApply,← sum_add_distrib,sum_div,mul_add,← mul_div_assoc]
  dsimp only
  rw [he,hk,hl,pow_succ,Nat.cast_add]
  ring

end Rising.Sync
end
end


/-! ## GridGap -/
section
/-! # A binary grid cannot model a uniform law on q(q-1) ordered pairs -/

open Finset ColoringFiveQuarters Rising.Slow
noncomputable section
namespace Rising.Sync
variable {X Y I : Type} {T : Finset X} {P Q : X → X → ℝ} {x y : X}
  {m t u M q : ℕ} {F : Fin m → X → Y} {A C : Y → ℝ}
  {f g : X → ℝ} {L : (Y → ℝ) → ℝ} {a b d : ℝ}

lemma odd_obstruction (hq : 3 ≤ q) (t : ℕ) : ¬ q*(q-1) ∣ 2^t := by
  intro h
  rcases Nat.even_or_odd q with he|ho
  · have h' : q-1 ∣ 2^t := dvd_trans (dvd_mul_left _ _) h
    have ho : Odd (q-1) := by
      obtain ⟨a,ha⟩ := he
      exact ⟨a-1,by omega⟩
    have := ((Nat.coprime_two_right.mpr ho).pow_right t).eq_one_of_dvd h'
    omega
  · have h' : q ∣ 2^t := dvd_trans (dvd_mul_right _ _) h
    have := ((Nat.coprime_two_right.mpr ho).pow_right t).eq_one_of_dvd h'
    omega

lemma integer_gap {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i:ℝ)-j| := by
  rcases Nat.lt_or_gt_of_ne h with h|h
  · have hh : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    exact le_trans (by linarith : (1:ℝ) ≤ -((i:ℝ)-j)) (neg_le_abs _)
  · have hh : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    exact le_trans (by linarith : (1:ℝ) ≤ (i:ℝ)-j) (le_abs_self _)

def radius (m M t : ℕ) := (m:ℝ) / (2*M*2^t)

lemma grid_gap (hg : Grid L t) (ha : binary A) (hm : 0 < M)
    (hd : ¬ M ∣ 2^t) (m : ℕ) :
    2 * radius m M t ≤ |m * L A - m * (1/(M:ℝ))| := by
  obtain ⟨k,hk⟩ := hg A ha
  have hn : M*k ≠ 2^t := fun he => hd ⟨k,he.symm⟩
  have hu := integer_gap hn
  push_cast at hu
  have hh : 0 < (M:ℝ) := by positivity
  have he : m * L A - m * (1/(M:ℝ)) = 2*radius m M t*(M*k-2^t) := by
    rw [hk,radius]
    field_simp
  have hp : 0 ≤ 2*radius m M t := by unfold radius; positivity
  rw [he,abs_mul,abs_of_nonneg hp]
  exact le_mul_of_one_le_right hp hu

lemma radius_size (_hm : 0 < m) (hM : 0 < M) (ht : 32*M^2*4^t ≤ m) :
    8*(m:ℝ) ≤ (radius m M t)^2 := by
  have he : (32:ℝ)*M^2*4^t ≤ m := by exact_mod_cast ht
  rw [radius,div_pow,le_div_iff₀ (by positivity : 0 < ((2:ℝ)*M*2^t)^2)]
  have hh : ((2:ℝ)^t)^2 = 4^t := by rw [← pow_mul,mul_comm t,pow_mul]; norm_num
  rw [mul_pow,hh]
  nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)]

lemma count_variance (h : Law T P) (hx : x ∈ T) (hv : Moments T P x F L)
    (ha : binary A) :
    markovApply T P (fun z => (statistic (fun i z => A (F i z)) z - m*L A)^2) x ≤ m := by
  apply variance_bound (F := fun i z => A (F i z)) h hx (fun i => hv.first i A)
  intro i j
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    refine (apply_le (g := fun _ => 1) h hx (fun z _ => ?_)).trans
      ((apply_const h hx _).le.trans (le_add_of_nonneg_left (sq_nonneg _)))
    rcases ha (F i z) with hz|hz <;> simp [hz]
  · rw [if_neg he,add_zero,hv.second i j he A A,sq]

end Rising.Sync
end
end


/-! ## Frequency -/
section
/-! # The test counts occurrences of just one ordered pair -/

open Finset ColoringFiveQuarters Rising.Slow
noncomputable section
namespace Rising.Sync
variable {X Y I : Type} {T : Finset X} {P Q : X → X → ℝ} {x y : X}
  {m t u M q : ℕ} {F : Fin m → X → Y} {A C : Y → ℝ}
  {f g : X → ℝ} {L : (Y → ℝ) → ℝ} {a b d : ℝ}

def window (f : X → ℝ) (a d : ℝ) (z : X) : ℝ := if |f z-a| < d then 1 else 0

lemma rare_window (h : Law T P) (hx : x ∈ T) (hd : 0 < d) (hs : 8*(m:ℝ) ≤ d^2)
    (he : 2*d ≤ |b-a|) (hv : markovApply T P (fun z => (f z - b)^2) x ≤ m) :
    markovApply T P (window f a d) x ≤ 1/8 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  rw [← markovApply_smul]
  refine (apply_le h hx ?_).trans (hv.trans (by linarith))
  intro z _
  unfold window
  split
  · rename_i hz
    rw [mul_one]
    have hh := abs_sub_le b (f z) a
    rw [abs_sub_comm b (f z)] at hh
    rw [← sq_abs (f z - b)]
    exact pow_le_pow_left₀ hd.le (by linarith only [he,hz,hh]) _
  · rw [mul_zero]
    exact sq_nonneg _

lemma likely_window (h : Law T P) (hx : x ∈ T) (hd : 0 < d) (hs : 8*(m:ℝ) ≤ d^2)
    (hv : markovApply T P (fun z => (f z - a)^2) x ≤ m) :
    7/8 ≤ markovApply T P (window f a d) x := by
  have hh : markovApply T P (fun z => d^2 + (-d^2 * window f a d z)) x ≤ m := by
    refine (apply_le h hx ?_).trans hv
    intro z _
    unfold window
    split
    · simp only [mul_one,add_neg_cancel]
      exact sq_nonneg _
    · rename_i hz
      rw [mul_zero,add_zero,← sq_abs (f z-a)]
      exact pow_le_pow_left₀ hd.le (le_of_not_gt hz) _
  rw [markovApply_add,markovApply_smul,apply_const h hx] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  linarith

lemma frequency_test (h : Law T P) (hx : x ∈ T) (hv : Moments T P x F L)
    (hg : Grid L t) (ha : binary A) (hM : 0 < M) (hd : ¬ M ∣ 2^t)
    (hm : 0 < m) (ht : 32*M^2*4^t ≤ m) :
    markovApply T P (window (statistic (fun i z => A (F i z))) (m*(1/(M:ℝ)))
      (radius m M t)) x ≤ 1/8 :=
  rare_window h hx (by unfold radius; positivity) (radius_size hm hM ht)
    (grid_gap hg ha hM hd m) (count_variance h hx hv ha)

lemma under_uniform (h : Law T P) (hx : x ∈ T) (hv : Moments T P x F L)
    (ha : binary A) (hM : 0 < M) (he : L A = 1/(M:ℝ))
    (hm : 0 < m) (ht : 32*M^2*4^t ≤ m) :
    7/8 ≤ markovApply T P (window (statistic (fun i z => A (F i z))) (m*(1/(M:ℝ)))
      (radius m M t)) x := by
  rw [← he]
  exact likely_window h hx (by unfold radius; positivity) (radius_size hm hM ht)
    (count_variance h hx hv ha)

end Rising.Sync
end
end


/-! ## Schedule -/
section
/-! # Averaging over the successive choices of color pairs -/

open Finset ColoringFiveQuarters Rising.Slow
noncomputable section
namespace Rising.Sync
variable {X Y I : Type} {T : Finset X} {P Q : X → X → ℝ} {x y : X}
  {m t u M q : ℕ} {F : Fin m → X → Y} {A C : Y → ℝ}
  {f g : X → ℝ} {L : (Y → ℝ) → ℝ} {a b d : ℝ}

variable {S : Finset I} {K : I → X → X → ℝ} {s : I → Y → Y}

lemma interchange (T : Finset X) (P : X → X → ℝ) (S : Finset I)
    (K : I → X → X → ℝ) (f : X → ℝ) (x : X) :
    markovApply T P (markovApply T (Rev.uniform S K) f) x =
      finE S (fun i => markovApply T (compose T P (K i)) f x) := by
  simp_rw [action]
  change (∑ y ∈ T, P x y * markovApply T (Rev.uniform S K) f y) =
    finE S (fun i => ∑ y ∈ T, P x y * markovApply T (K i) f y)
  rw [finE_sum S T (fun y i => P x y * markovApply T (K i) f y)]
  exact sum_congr rfl fun y _ => by
    rw [Rev.mixture_apply,finE,finE,← mul_div_assoc,mul_sum]

variable [DecidableEq X]
lemma zero_action (T : Finset X) (P : X → X → ℝ) (hx : x ∈ T) (f : X → ℝ) :
    markovApply T (markovPow T P 0) f x = f x := by
  simp [markovApply,markovPow,ite_mul,hx]

lemma schedule (hs : S.Nonempty) (hk : ∀ i ∈ S, ParallelStep T (K i) F (s i))
    (hm : 0 < m) (_hx : x ∈ T) (h : Law T P) (hv : Moments T P x F L) (hg : Grid L u)
    (goal : ∀ (Q : X → X → ℝ) (L' : (Y → ℝ) → ℝ), Law T Q → Moments T Q x F L' →
      Grid L' (u+t) → markovApply T Q f x ≤ b) :
    markovApply T P (markovApply T (markovPow T (Rev.uniform S K) t) f) x ≤ b := by
  induction t generalizing u P L with
  | zero =>
    rw [markovApply_congr T P (fun _ hz => zero_action T (Rev.uniform S K) hz f)]
    exact goal P L h hv hg
  | succ t ih =>
    have he : markovApply T (markovPow T (Rev.uniform S K) (t+1)) f =
        markovApply T (Rev.uniform S K) (markovApply T (markovPow T (Rev.uniform S K) t) f) :=
      funext (Slow.next _ _ _ _)
    rw [he,interchange]
    refine (finE_mono S ?_).trans_eq (finE_const _ hs b)
    intro i hi
    refine ih (compose_law h (hk i hi).toLaw) (propagate hv (hk i hi))
      (grid_step hm hv hg (s i)) ?_
    rw [show u+1+t = u+(t+1) by omega]
    exact goal

lemma from_identical (hs : S.Nonempty) (hk : ∀ i ∈ S, ParallelStep T (K i) F (s i))
    (hm : 0 < m) (hx : x ∈ T) {v : Y} (hv : ∀ i, F i x = v)
    (goal : ∀ (Q : X → X → ℝ) (L' : (Y → ℝ) → ℝ), Law T Q → Moments T Q x F L' →
      Grid L' t → markovApply T Q f x ≤ b) :
    markovApply T (markovPow T (Rev.uniform S K) t) f x ≤ b := by
  obtain ⟨i,hi⟩ := hs
  let P := markovPow T (K i) 0
  let L (A : Y → ℝ) := A v
  have hP : Law T P := (hk i hi).toLaw.steps 0
  have h : Moments T P x F L := by
    constructor
    · intro j A
      exact (zero_action T _ hx _).trans (congrArg A (hv j))
    · intro j k _ A C
      unfold P
      rw [zero_action _ _ hx,hv,hv]
  have hg : Grid L 0 := by
    intro A ha
    rcases ha v with he|he
    · exact ⟨0,by simp [L,he]⟩
    · exact ⟨1,by simp [L,he]⟩
  rw [← zero_action T (K i) hx (markovApply T (markovPow T (Rev.uniform S K) t) f)]
  exact schedule (t := t) ⟨i,hi⟩ hk hm hx hP h hg (by rwa [zero_add])

end Rising.Sync
end
end


/-! ## ParallelTest -/
section
/-! # A lower bound for parallel resampling with a shared random update type -/

open Finset ColoringFiveQuarters Rising.Slow
noncomputable section
namespace Rising.Sync
variable {X Y I : Type} {T : Finset X} {P Q : X → X → ℝ} {x y : X}
  {m t u M q : ℕ} {F : Fin m → X → Y} {A C : Y → ℝ}
  {f g : X → ℝ} {L : (Y → ℝ) → ℝ} {a b d : ℝ}

def uniform (T : Finset X) (_ _ : X) := 1/(T.card:ℝ)

lemma uniform_law (h : T.Nonempty) : Law T (uniform T) where
  nn _ _ _ _ := by unfold uniform; positivity
  row x _ := by
    have hp : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    simp only [uniform,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ 1 hp.ne'

lemma uniform_mean (T : Finset X) (x : X) (f : X → ℝ) :
    markovApply T (uniform T) f x = finE T f := by
  simp only [markovApply,uniform,← mul_sum,finE]
  ring

variable [DecidableEq X] {S : Finset I} {K : I → X → X → ℝ} {s : I → Y → Y}

omit [DecidableEq X] in
lemma uniform_gap (h1 : 7/8 ≤ markovApply T (uniform T) f x)
    (h2 : markovApply T P f x ≤ 1/8) (hf : ∀ z, |f z| ≤ 1) :
    3/8 ≤ tvDist T (P x) := by
  have h3 : |markovApply T (uniform T) f x - markovApply T P f x| ≤
      ∑ z ∈ T, |P x z - 1/(T.card:ℝ)| := by
    rw [markovApply,markovApply,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [← sub_mul,abs_mul,uniform,abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf z)
  unfold tvDist
  linarith [le_abs_self (markovApply T (uniform T) f x - markovApply T P f x)]

theorem obstruction (hs : S.Nonempty) (hk : ∀ i ∈ S, ParallelStep T (K i) F (s i))
    (hm : 0 < m) (hx : x ∈ T) {v : Y} (hv : ∀ i, F i x = v)
    (ht : 32*M^2*4^t ≤ m) (ha : binary A) (hM : 0 < M) (hd : ¬ M ∣ 2^t)
    (h1 : ∀ i, finE T (fun z => A (F i z)) = 1/(M:ℝ))
    (h2 : ∀ i j, i ≠ j → finE T (fun z => A (F i z)*A (F j z)) = (1/(M:ℝ))^2) :
    3/8 ≤ tvDist T (markovPow T (Rev.uniform S K) t x) := by
  let p : ℝ := 1/M
  let R := uniform T
  let G (i : Fin m) (z : X) := A (F i z)
  let d := radius m M t
  have h0 : Law T R := uniform_law ⟨x,hx⟩
  have hV : markovApply T R (fun z => (statistic G z - m*p)^2) x ≤ m := by
    refine variance_bound h0 hx (fun i => (uniform_mean T _ _).trans (h1 i)) ?_
    intro i j
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      refine (apply_le (g := fun _ => 1) h0 hx (fun z _ => ?_)).trans
        ((apply_const h0 hx _).le.trans (le_add_of_nonneg_left (sq_nonneg _)))
      rcases ha (F i z) with hz|hz <;> simp [G,hz]
    · rw [if_neg he,add_zero]
      exact ((uniform_mean T _ _).trans (h2 i j he)).le
  have h0' : 0 < d := by unfold d radius; positivity
  refine uniform_gap (likely_window h0 hx h0' (radius_size hm hM ht) hV)
    (from_identical hs hk hm hx hv ?_) ?_
  · exact fun Q L hQ hL hg => frequency_test hQ hx hL hg ha hM hd hm ht
  · intro z
    unfold window
    split <;> norm_num

end Rising.Sync
end
end


/-! ## CoinKernel -/
section
/-! # Conditional bit symmetry implies the first two moment identities -/

open Finset ColoringFiveQuarters Rising.Slow
noncomputable section
namespace Rising.Sync
variable {X Y I : Type} {T : Finset X} {P Q : X → X → ℝ} {x y : X}
  {m t u M q : ℕ} {F : Fin m → X → Y} {A C : Y → ℝ}
  {f g : X → ℝ} {L : (Y → ℝ) → ℝ} {a b d : ℝ}

structure Coins (T : Finset X) (Q : X → X → ℝ) (F : Fin m → X → Y)
    (s : Y → Y) (flip : Fin m → X → X) : Prop extends Law T Q where
  self : Function.Involutive s
  change : ∀ i, ∀ z ∈ T, F i (flip i z) = s (F i z)
  other : ∀ i j, i ≠ j → ∀ z ∈ T, F j (flip i z) = F j z
  keep : ∀ i, ∀ z ∈ T, flip i z ∈ T
  twice : ∀ i, Function.Involutive (flip i)
  fair : ∀ i, ∀ x ∈ T, ∀ z ∈ T, Q x (flip i z) = Q x z
  support : ∀ i, ∀ x ∈ T, ∀ z ∈ T, Q x z ≠ 0 → F i z = F i x ∨ F i z = s (F i x)

variable {s : Y → Y} {flip : Fin m → X → X}

lemma Coins.test (h : Coins T Q F s flip) (i : Fin m) (A : Y → ℝ) (hx : x ∈ T)
    (hg : ∀ z ∈ T, g (flip i z) = g z) :
    markovApply T Q (fun z => A (F i z)*g z) x = coin s A (F i x) * markovApply T Q g x := by
  let R (z : X) := Q x z * (A (F i z)*g z)
  have hh : ∑ z ∈ T, R z = ∑ z ∈ T, R (flip i z) :=
    sum_nbij' (flip i) (flip i) (h.keep i) (h.keep i)
      (fun z _ => h.twice i z) (fun z _ => h.twice i z)
      (fun z _ => by rw [h.twice i z])
  change ∑ z ∈ T, R z = _
  calc
    _ = ((∑ z ∈ T, R z) + (∑ z ∈ T, R (flip i z))) / 2 := by rw [← hh]; ring
    _ = _ := by
      rw [← sum_add_distrib,sum_div,markovApply,mul_sum]
      refine sum_congr rfl fun z hz => ?_
      unfold R coin
      rw [h.fair i x hx z hz,h.change i z hz,hg z hz]
      by_cases hn : Q x z = 0
      · simp [hn]
      · rcases h.support i x hx z hz hn with he|he
        · rw [he]; ring
        · rw [he,h.self _]; ring

lemma Coins.step (h : Coins T Q F s flip) : ParallelStep T Q F s := by
  have he (i : Fin m) (A : Y → ℝ) (x : X) (hx : x ∈ T) :
      markovApply T Q (fun z => A (F i z)) x = coin s A (F i x) := by
    simpa only [apply_const h.toLaw hx,mul_one] using
      h.test (g := fun _ => 1) i A hx (fun _ _ => rfl)
  refine ⟨h.toLaw,he,?_⟩
  intro i j hij A C x hx
  rw [h.test (g := fun z => C (F j z)) i A hx (fun z hz => congrArg C (h.other i j hij z hz)),
    he j C x hx]

end Rising.Sync
end
end


/-! ## CoinSymmetry -/
section
/-! # A short bit is fair under either alternating-component rule -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Rising.Bits.Family
variable {X Y I : Type} [DecidableEq X] [DecidableEq I] {T : Finset X}
  {τ : I → X → X} {A : Finset I} {i : I} {x y : X}

lemma fair (h : Family T τ) (hi : i ∈ A) (x y : X) :
    kernel τ A x (τ i y) = kernel τ A x y := by
  rw [← h.equivariant,← insert_erase hi,h.terms (notMem_erase _ _),h.terms (notMem_erase _ _),
    (h.bit i).twice x]
  unfold half
  rw [add_comm]

lemma fixed_tag (h : Family T τ) (H : X → Y) (hf : ∀ i z, H (τ i z) = H z)
    (hn : H y ≠ H x) (A : Finset I) : kernel τ A x y = 0 := by
  induction A using Finset.induction_on generalizing x with
  | empty =>
    have he : x ≠ y := fun h => hn (congrArg H h.symm)
    simp [kernel,sweep_empty,he]
  | @insert i A hi ih =>
    rw [h.terms hi,ih hn,ih (show H y ≠ H (τ i x) by rwa [hf])]
    norm_num [half]

end Rising.Bits.Family

namespace Rising.Parallel
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ} {p : ℕ × ℕ}
  {e : V × V} {b : Bool}

lemma same_tag (hn : update G L b p x y ≠ 0) : Switch.tag p y = Switch.tag p x := by
  by_contra hh
  apply hn
  cases b
  · simp [update,Rev.project,hh]
  · exact (Switch.family G L p).fixed_tag _ (Switch.tag_unchanged G L p) hh _

lemma fair_bit (hy : y ∈ Ω G L) (he : e ∈ Charge.atoms G univ) (p : ℕ × ℕ)
    (b : Bool) (x : V → ℕ) :
    update G L b p x (Switch.step G L p e y) = update G L b p x y := by
  cases b
  · have ht := ((Switch.family G L p).bit e).into y hy
    simp [update,Rev.project,ht,hy,Switch.tag_unchanged]
  · exact (Switch.family G L p).fair he x y

end Rising.Parallel
end
end


/-! ## Matching -/
section
/-! # A matching is a product of ordered pairs of distinct colors -/

open Finset Function ColoringFiveQuarters Potts.WSK Rising.Sync
noncomputable section
namespace Rising.Matching
abbrev Site (m : ℕ) := Fin m × Bool
abbrev Pair := ℕ × ℕ
variable {m q t : ℕ} {x y : Site m → ℕ} {i j : Fin m} {p a b : Pair}

def graph (m : ℕ) : SimpleGraph (Site m) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (m : ℕ) : DecidableRel (graph m).Adj := fun u v =>
  inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

lemma degree (m : ℕ) : (graph m).maxDegree ≤ 1 := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  rintro ⟨i,b⟩
  have he : (graph m).neighborFinset (i,b) = {(i,!b)} := by
    ext ⟨j,c⟩
    rw [SimpleGraph.mem_neighborFinset,mem_singleton]
    change (i=j ∧ b ≠ c) ↔ (j,c) = (i,!b)
    cases b <;> cases c <;> simp [eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,card_singleton]

abbrev space (m q : ℕ) := Ω (graph m) (unifList q)
def pairs (q : ℕ) := (range q).offDiag
def edge (i : Fin m) (x : Site m → ℕ) : Pair := (x (i,false), x (i,true))
def pull (a : Pair) (c : Bool) := if c then a.2 else a.1

lemma number (q : ℕ) : (pairs q).card = q*(q-1) := by
  rw [pairs,offDiag_card,card_range,Nat.mul_sub,Nat.mul_one]

lemma legal : x ∈ space m q ↔ ∀ i, edge i x ∈ pairs q := by
  rw [space,mem_Ω_iff]
  constructor
  · intro h i
    exact mem_offDiag.mpr ⟨h.1 (i,false),h.1 (i,true),h.2 (i,false) (i,true) ⟨rfl,Bool.false_ne_true⟩⟩
  · intro h
    constructor
    · rintro ⟨i,b⟩
      have ht := mem_offDiag.mp (h i)
      cases b
      · exact ht.1
      · exact ht.2.1
    · rintro ⟨i,b⟩ ⟨j,c⟩ h'
      obtain ⟨rfl,hn⟩ := (show i = j ∧ b ≠ c from h')
      have he := (mem_offDiag.mp (h i)).2.2
      cases b <;> cases c <;> first | exact he | exact he.symm | exact False.elim (hn rfl)

def relabel (i : Fin m) (s : Pair → Pair) (x : Site m → ℕ) (v : Site m) :=
  if v.1 = i then pull (s (edge i x)) v.2 else x v

lemma at_edge (i : Fin m) (s : Pair → Pair) (x : Site m → ℕ) :
    edge i (relabel i s x) = s (edge i x) := by simp [edge,relabel,pull]

lemma off_edge (h : i ≠ j) (s : Pair → Pair) (x : Site m → ℕ) :
    edge j (relabel i s x) = edge j x := by simp [edge,relabel,h.symm]

lemma keep (i : Fin m) {s : Pair → Pair} (h : ∀ a ∈ pairs q, s a ∈ pairs q)
    (hx : x ∈ space m q) : relabel i s x ∈ space m q := by
  refine legal.mpr fun j => ?_
  by_cases he : i = j
  · rw [← he,at_edge]
    exact h _ (legal.mp hx i)
  · rw [off_edge he]
    exact legal.mp hx j

lemma twice (i : Fin m) {s : Pair → Pair} (h : Involutive s) : Involutive (relabel i s) := by
  intro x
  funext v
  rw [relabel,at_edge,h _]
  split
  · rename_i he
    rcases v with ⟨j,c⟩
    change j = i at he
    subst j
    cases c <;> rfl
  · rename_i he
    rw [relabel,if_neg he]

def start (m : ℕ) (p : Pair) (z : Site m) := pull p z.2

lemma at_start (p : Pair) (i : Fin m) : edge i (start m p) = p := rfl

lemma start_legal (m : ℕ) (h : p ∈ pairs q) : start m p ∈ space m q :=
  legal.mpr (fun _ => h)

end Rising.Matching
end
end


/-! ## MatchingStationary -/
section
/-! # Stationary frequencies by relabeling just one edge -/

open Finset Function ColoringFiveQuarters Potts.WSK Rising.Sync
noncomputable section
namespace Rising.Matching
variable {m q t : ℕ} {x y : Site m → ℕ} {i j : Fin m} {p a b : Pair}

def hit (a z : Pair) : ℝ := if z = a then 1 else 0
lemma binary_hit (a : Pair) : binary (hit a) := by
  intro z
  unfold hit
  split <;> simp

lemma swap_mem (ha : a ∈ pairs q) (hb : b ∈ pairs q) (z : Pair) (hz : z ∈ pairs q) :
    Equiv.swap a b z ∈ pairs q := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

lemma equal_sum (ha : a ∈ pairs q) (hb : b ∈ pairs q) (i : Fin m) (g : (Site m → ℕ) → ℝ)
    (hg : ∀ z, g (relabel i (Equiv.swap a b) z) = g z) :
    (∑ z ∈ space m q, hit a (edge i z)*g z) =
      ∑ z ∈ space m q, hit b (edge i z)*g z := by
  let s := Equiv.swap a b
  have he : Involutive s := Equiv.swap_apply_self _ _
  refine sum_nbij' (relabel i s) (relabel i s) (fun _ hz => keep i (swap_mem ha hb) hz)
    (fun _ hz => keep i (swap_mem ha hb) hz)
    (fun z _ => twice i he z) (fun z _ => twice i he z) ?_
  intro z _
  have hh : s (edge i z) = b ↔ edge i z = a := by
    conv_lhs => rhs; rw [← Equiv.swap_apply_left a b]
    exact s.injective.eq_iff
  rw [at_edge,hg,hit,hit,if_congr hh rfl rfl]

lemma mean_hit (ha : a ∈ pairs q) (i : Fin m) (g : (Site m → ℕ) → ℝ)
    (hg : ∀ b ∈ pairs q, ∀ z, g (relabel i (Equiv.swap a b) z) = g z) :
    finE (space m q) (fun z => hit a (edge i z)*g z) =
      1/((q*(q-1):ℕ):ℝ) * finE (space m q) g := by
  have he : (∑ z ∈ space m q, g z) =
      (pairs q).card * (∑ z ∈ space m q, hit a (edge i z)*g z) := by
    calc
      _ = ∑ z ∈ space m q, ∑ b ∈ pairs q, hit b (edge i z)*g z := by
        refine sum_congr rfl fun z hz => ?_
        rw [← sum_mul]
        simp [hit,legal.mp hz i]
      _ = _ := by
        rw [sum_comm]
        exact (sum_congr rfl fun b hb => (equal_sum ha hb i g (hg b hb)).symm).trans
          (by rw [sum_const,nsmul_eq_mul])
  have hp : 0 < ((pairs q).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,ha⟩)
  rw [finE,finE,he,← number,← mul_div_assoc,← mul_assoc,one_div,inv_mul_cancel₀ hp.ne',one_mul]

lemma mean_one (ha : a ∈ pairs q) (i : Fin m) :
    finE (space m q) (fun z => hit a (edge i z)) = 1/((q*(q-1):ℕ):ℝ) := by
  have ht : (space m q).Nonempty := ⟨_,start_legal m ha⟩
  simpa only [mul_one,finE_const _ ht] using
    mean_hit ha i (fun _ => 1) (fun _ _ _ => rfl)

lemma mean_two (ha : a ∈ pairs q) (i j : Fin m) (hij : i ≠ j) :
    finE (space m q) (fun z => hit a (edge i z)*hit a (edge j z)) = (1/((q*(q-1):ℕ):ℝ))^2 := by
  rw [mean_hit ha i (fun z => hit a (edge j z))
    (fun _ _ _ => congrArg _ (off_edge hij _ _)),mean_one ha,sq]

end Rising.Matching
end
end


/-! ## MatchingTones -/
section
/-! # On a matching every selected component contributes at most one fair coin -/

open Rising.Switch
open Finset Function ColoringFiveQuarters Potts.WSK Rising.Sync
noncomputable section
namespace Rising.Matching
variable {m q t : ℕ} {x y : Site m → ℕ} {i j : Fin m} {p a b : Pair}

def turn (p a : Pair) : Pair := (Equiv.swap p.1 p.2 a.1,Equiv.swap p.1 p.2 a.2)
lemma twice_turn (p : Pair) : Involutive (turn p) := by
  intro a
  simp [turn]

lemma permutes (hp : p ∈ wskPairs q) (a : Pair) (ha : a ∈ pairs q) : turn p a ∈ pairs q := by
  obtain ⟨h₁,h₂,_⟩ := mem_wskPairs.mp hp
  have hf (z : ℕ) (hz : z ∈ range q) : Equiv.swap p.1 p.2 z ∈ range q := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> first | exact mem_range.mpr h₁ | exact mem_range.mpr h₂ | exact hz
  obtain ⟨h,h',hne⟩ := mem_offDiag.mp ha
  exact mem_offDiag.mpr ⟨hf _ h,hf _ h',fun he => hne ((Equiv.swap p.1 p.2).injective he)⟩

lemma unchanged {z : ℕ} (h : ¬ tone p z) : Equiv.swap p.1 p.2 z = z :=
  Equiv.swap_apply_of_ne_of_ne (fun he => h (Or.inl he)) (fun he => h (Or.inr he))

lemma selected (hx : x ∈ space m q) (hy : y ∈ space m q) (i : Fin m)
    (he : Switch.tag p y = Switch.tag p x) :
    edge i y = edge i x ∨ edge i y = turn p (edge i x) := by
  have h₁ := (Parallel.tag_spec p x y).mp he (i,false)
  have h₂ := (Parallel.tag_spec p x y).mp he (i,true)
  have h₃ := (mem_offDiag.mp (legal.mp hx i)).2.2
  have h₄ := (mem_offDiag.mp (legal.mp hy i)).2.2
  simp only [edge,turn,Prod.mk.injEq,Equiv.swap_apply_def] at h₃ h₄ ⊢
  grind

lemma relabel_at (i : Fin m) (p : Pair) (x : Site m → ℕ) (c : Bool) :
    relabel i (turn p) x (i,c) = Equiv.swap p.1 p.2 (x (i,c)) := by
  cases c <;> simp [relabel,pull,turn,edge]

lemma atom_of_support (hp : p ∈ wskPairs q) (hx : x ∈ space m q)
    (i : Fin m) (a b : Bool)
    (hs : ∀ d : Bool, d=a ∨ d=b ↔ tone p (x (i,d))) :
    Switch.step (graph m) (unifList q) p ((i,a),(i,b)) x = relabel i (turn p) x := by
  have hy := keep i (permutes hp) hx
  apply recovers hx hy
  · rintro ⟨j,d⟩ hj
    simp only [Charge.support,mem_insert,mem_singleton,Prod.mk.injEq] at hj
    have hh : j=i := hj.elim And.left And.left
    subst j
    exact (hs d).mp (hj.imp And.right And.right)
  · funext v
    rcases v with ⟨j,d⟩
    by_cases he : j = i
    · subst j
      rw [relabel_at,change]
      by_cases hc : (i,d) ∈ Charge.support ((i,a),(i,b))
      · exact if_pos hc
      · refine (if_neg hc).trans (unchanged ?_).symm
        exact fun h => hc (by simpa [Charge.support] using (hs d).mpr h)
    · simp [change,Charge.support,he,relabel]

end Rising.Matching
end
end


/-! ## MatchingRound -/
section
/-! # The conditional laws for full and truncated parallel exchanges -/

open Rising.Switch
open Finset Function ColoringFiveQuarters Potts.WSK Rising.Sync
noncomputable section
namespace Rising.Matching
variable {m q t : ℕ} {x y : Site m → ℕ} {i j : Fin m} {p a b : Pair}

lemma atom_pair (i : Fin m) (a b : Bool) :
    ((i,a),(i,b)) ∈ Charge.atoms (graph m) univ := by
  refine Charge.mem.mpr ⟨mem_univ _,mem_univ _,?_⟩
  exact if he : a=b then Or.inl (by rw [he]) else Or.inr ⟨rfl,he⟩

lemma fair (hp : p ∈ wskPairs q) (i : Fin m) (x : Site m → ℕ) (hy : y ∈ space m q)
    (b : Bool) :
    Parallel.update (graph m) (unifList q) b p x (relabel i (turn p) y) =
      Parallel.update (graph m) (unifList q) b p x y := by
  have ha (a c : Bool) (hs : ∀ d : Bool, d=a ∨ d=c ↔ tone p (y (i,d))) :
      Parallel.update (graph m) (unifList q) b p x (relabel i (turn p) y) =
        Parallel.update (graph m) (unifList q) b p x y := by
    rw [← atom_of_support hp hy i a c hs]
    exact Parallel.fair_bit hy (atom_pair i a c) p b x
  by_cases hf : tone p (y (i,false)) <;> by_cases ht : tone p (y (i,true))
  · exact ha false true (by rintro (_|_) <;> simp [ht,hf])
  · exact ha false false (by rintro (_|_) <;> simp [ht,hf])
  · exact ha true true (by rintro (_|_) <;> simp [ht,hf])
  · have he : relabel i (turn p) y = y := by
      funext v
      rcases v with ⟨j,d⟩
      by_cases h : j=i
      · subst j
        rw [relabel_at]
        cases d
        · exact unchanged hf
        · exact unchanged ht
      · simp [relabel,h]
    rw [he]

lemma round (m : ℕ) (hp : p ∈ wskPairs q) (b : Bool) :
    ParallelStep (space m q) (Parallel.update (graph m) (unifList q) b p) edge (turn p) := by
  have hv := Parallel.update_rev (graph m) (unifList q) b p
  apply Coins.step (flip := fun i => relabel i (turn p))
  exact ⟨⟨hv.nonneg,hv.row⟩,twice_turn p,fun i z _ => at_edge i _ z,
    fun _ _ hij z _ => off_edge hij _ z,fun i _ hz => keep i (permutes hp) hz,
    fun i => twice i (twice_turn p),fun i x _ _ hy => fair hp i x hy b,
    fun i _ hx _ hy hn => selected hx hy i (Parallel.same_tag hn)⟩

end Rising.Matching
end
end


/-! ## MatchingLower -/
section
/-! # The logarithmic number of parallel rounds is necessary on matchings -/

open Finset Function ColoringFiveQuarters Potts.WSK Rising.Sync
noncomputable section
namespace Rising.Matching
variable {m q t : ℕ} {x y : Site m → ℕ} {i j : Fin m} {p a b : Pair}

lemma ordered (hq : 3 ≤ q) : (0,1) ∈ pairs q :=
  mem_offDiag.mpr ⟨mem_range.mpr (show 0 < q by omega),mem_range.mpr (show 1 < q by omega),
    Nat.zero_ne_one⟩

theorem lower (hq : 3 ≤ q) (ht : 32*(q*(q-1))^2*4^t ≤ m) (short : Bool) :
    start m (0,1) ∈ space m q ∧
    3/8 ≤ tvDist (space m q) (markovPow (space m q)
      (Parallel.kernel (graph m) (unifList q) q short) t (start m (0,1))) := by
  have hM : 0 < q*(q-1) := Nat.mul_pos (by omega) (by omega)
  have hm := lt_of_lt_of_le (by positivity) ht
  have hx := start_legal m (ordered hq)
  exact ⟨hx, Sync.obstruction (Parallel.pairs (show 2 ≤ q by omega))
    (fun _ hp => round m hp short) hm hx (at_start _) ht (binary_hit (0,1)) hM
    (odd_obstruction hq t) (mean_one (ordered hq)) (mean_two (ordered hq))⟩

theorem wsk_lower (hq : 3 ≤ q) (ht : 32*(q*(q-1))^2*4^t ≤ m) :
    3/8 ≤ tvDist (space m q) (markovPow (space m q)
      (wskKernel (graph m) q) t (start m (0,1))) := by
  obtain ⟨hx,h⟩ := lower hq ht false
  exact h.trans_eq (tv_congr (fun _ hx y _ => Parallel.full_eq hx y) t hx)

theorem clock (hq : 3 ≤ q) (hm : 0 < m) (short : Bool)
    (ht : ∀ x ∈ space m q, tvDist (space m q) (markovPow (space m q)
      (Parallel.kernel (graph m) (unifList q) q short) t x) ≤ 1/4) :
    Real.log ((m:ℝ) / (32*((q*(q-1):ℕ):ℝ)^2)) < t*Real.log 4 := by
  have hM : 0 < q*(q-1) := Nat.mul_pos (by omega) (by omega)
  have hl : m < 32*(q*(q-1))^2*4^t := by
    by_contra! hh
    obtain ⟨hx,h⟩ := lower hq hh short
    exact (by norm_num : ¬ (3:ℝ)/8 ≤ 1/4) (h.trans (ht _ hx))
  rw [← Real.log_pow]
  apply Real.log_lt_log (by positivity)
  rw [div_lt_iff₀' (by positivity : (0:ℝ) < 32*((q*(q-1):ℕ):ℝ)^2)]
  exact_mod_cast hl

end Rising.Matching
end
end


/-! ## OneRound -/
section
/-! # Two colors require at most a single parallel round

The only pair is selected every time. Each row is invariant under all
the moves in the one-spare path theorem, so the row is constant. -/

open Finset ColoringFiveQuarters Endpoint.Pinning Potts.WSK
noncomputable section
namespace Rising.Parallel
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {x y z : V → ℕ}

lemma only_pair : wskPairs 2 = {(0,1)} := by
  ext ⟨a,b⟩
  rw [mem_wskPairs,mem_singleton,Prod.mk.injEq]
  dsimp only
  omega

lemma move_pair (hq : ∀ i, L i ⊆ range 2) (hy : y ∈ Ω G L) (hz : z ∈ Ω G L)
    (hne : y ≠ z) (hm : Root.Move G univ (fun _ _ => True) y z) :
    ∃ e ∈ Charge.atoms G univ, Switch.step G L (0,1) e y = z := by
  rcases hm with ⟨i,_,he⟩|⟨i,_,j,_,_,he⟩
  · obtain ⟨p,hp,h⟩ := Switch.site hq hy hz (single_view he) hne
    rw [only_pair,mem_singleton] at hp
    subst p
    exact ⟨(i,i),Charge.mem.mpr ⟨mem_univ _,mem_univ _,Or.inl rfl⟩,h⟩
  · obtain ⟨p,hp,h⟩ := Switch.pair hq hy hz he.2.2.1 (swap_view he) hne
    rw [only_pair,mem_singleton] at hp
    subst p
    exact ⟨(i,j),Charge.mem.mpr ⟨mem_univ _,mem_univ _,Or.inr he.2.2.1⟩,h⟩

lemma one_row (hq : ∀ i, L i ⊆ range 2) (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hy : y ∈ Ω G L) (hz : z ∈ Ω G L) (b : Bool) (x : V → ℕ) :
    update G L b (0,1) x y = update G L b (0,1) x z := by
  have hp : pinned G L univ x = Ω G L := by simp [pinned]
  have hr := Root.paths (f := update G L b (0,1) x) (s := univ) (σ := x)
    (x := y) (y := z) (R := fun _ _ => True) hL (fun _ _ _ _ _ _ _ => trivial)
    (le_refl (0:ℝ))
  rw [hp] at hr
  have hh := hr (fun u hu v hv huv => by
    by_cases he : u=v
    · simp [he]
    obtain ⟨e,he,hev⟩ := move_pair hq hu hv he huv
    rw [← hev,fair_bit hu he,sub_self,abs_zero]) hy hz
  exact sub_eq_zero.mp (by simpa using hh)

theorem one_round (hq : ∀ i, L i ⊆ range 2) (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (short : Bool) :
    kernel G L 2 short x y = 1 / ((Ω G L).card:ℝ) := by
  have hh := (update_rev G L short (0,1)).row x hx
  rw [sum_congr rfl (fun z hz => one_row hq hL hz hy short x),
    sum_const,nsmul_eq_mul] at hh
  have hp : 0 < ((Ω G L).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  simp only [kernel,Rev.uniform,only_pair,finE,sum_singleton,card_singleton,Nat.cast_one,div_one]
  exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hh)

end Rising.Parallel
end
end


/-! ## SoftLeaves -/
section
/-! Site fields represented by fixed leaves, with arbitrary positive edge factors. -/
open Finset Potts
open Optimal.Field (LV leafGraph leafList leafList_range leafGraph_lr leafGraph_rl leafGraph_rr)
noncomputable section
namespace Rising.Soft
variable {V : Type} {A : V → Finset ℕ} {h : V → ℕ → ℝ} {q : ℕ}

section
variable (B : Sym2 V → ℝ) (h : V → ℕ → ℝ) (q : ℕ)
def leafFactor : LV V q → LV V q → ℝ
  | .inl _, .inr z => h z.1 z.2.val
  | .inr z, .inl _ => h z.1 z.2.val
  | .inl i, .inl j => B s(i,j)
  | .inr _, .inr _ => 1

def leafBeta : Sym2 (LV V q) → ℝ :=
  Sym2.lift ⟨leafFactor B h q, by
    intro i j
    cases i <;> cases j <;> first | rfl | exact congrArg B Sym2.eq_swap⟩

@[simp] theorem leafBeta_ll (i j : V) :
    leafBeta B h q s(.inl i, .inl j) = B s(i,j) := rfl

@[simp] theorem leafBeta_lr (i : V) (z : V × Fin q) :
    leafBeta B h q s(.inl i, .inr z) = h z.1 z.2.val := rfl

@[simp] theorem leafBeta_rl (z : V × Fin q) (i : V) :
    leafBeta B h q s(.inr z, .inl i) = h z.1 z.2.val := rfl

end

theorem leaf_exists (B : Sym2 V → ℝ) (G : SimpleGraph V) (h : V → ℕ → ℝ) (hA : ∀ i, A i ⊆ range q)
    (i : V) (a : ℕ) (ha : a ∈ A i) :
    ∃ v, (leafGraph G A q).Adj (.inl i) v ∧ leafList A q v = {a} ∧
      leafBeta B h q s(.inl i, v) = h i a :=
  ⟨.inr (i, ⟨a, mem_range.mp (hA i ha)⟩), ⟨rfl, ha⟩, rfl, rfl⟩

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem leafBeta_bounds {B : Sym2 V → ℝ} (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1) (q : ℕ) (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1)
    (e : Sym2 (LV V q)) (he : e ∈ (leafGraph G A q).edgeFinset) :
    0 ≤ leafBeta B h q e ∧ leafBeta B h q e ≤ 1 := by
  induction e using Sym2.ind with
  | h u v =>
    have huv : (leafGraph G A q).Adj u v := by simpa only [SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] using he
    cases u with
    | inl i =>
      cases v with
      | inl j => exact ⟨(hB _).le,h1 _⟩
      | inr z =>
        obtain ⟨rfl, ha⟩ := (leafGraph_lr G A q i z).mp huv
        exact ⟨(hh _ _ ha).1.le, (hh _ _ ha).2⟩
    | inr z =>
      cases v with
      | inl i =>
        obtain ⟨rfl, ha⟩ := (leafGraph_rl G A q z i).mp huv
        exact ⟨(hh _ _ ha).1.le, (hh _ _ ha).2⟩
      | inr z' => exact (leafGraph_rr G A q z z' huv).elim

/-- Each original vertex loses factor 1 − B per original neighbor and
`1 - h i a` per color in its list. -/
theorem leafSpare_inl (B : Sym2 V → ℝ) (h : V → ℕ → ℝ) (hA : ∀ i, A i ⊆ range q) (i : V) :
    effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) (.inl i) =
      (∑ a ∈ A i, h i a) - (∑ j ∈ G.neighborFinset i, (1 - B s(i,j))) := by
  let L : Finset (V × Fin q) := univ.filter (fun z => i = z.1 ∧ z.2.val ∈ A i)
  have hn : (leafGraph G A q).neighborFinset (.inl i) =
      (G.neighborFinset i).disjSum L := by
    ext z
    cases z <;> simp [L]
  have hs : ∑ z ∈ L, (1 - h z.1 z.2.val) = ∑ a ∈ A i, (1 - h i a) := by
    refine sum_bij (fun z _ => z.2.val) (fun z hz => (mem_filter.mp hz).2.2) ?_ ?_ ?_
    · intro a ha b hb hab
      exact Prod.ext ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1)
        (Fin.ext hab)
    · intro a ha
      exact ⟨(i, ⟨a, mem_range.mp (hA i ha)⟩),
        mem_filter.mpr ⟨mem_univ _, rfl, ha⟩, rfl⟩
    · intro z hz
      rw [← (mem_filter.mp hz).2.1]
  unfold effSpare
  rw [Counting.sum_incidenceFinset (fun e => 1 - leafBeta B h q e), hn, sum_disjSum]
  simp only [leafList, leafBeta_ll, leafBeta_lr, hs, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  ring

/-- A fixed vertex has at most one neighbor and its incident factor is positive. -/
theorem leafSpare_inr_pos (B : Sym2 V → ℝ) (q : ℕ) (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1)
    (z : V × Fin q) :
    0 < effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) (.inr z) := by
  unfold effSpare
  rw [Counting.sum_incidenceFinset (fun e => 1 - leafBeta B h q e)]
  by_cases ha : z.2.val ∈ A z.1
  · have hn : (leafGraph G A q).neighborFinset (.inr z) = {.inl z.1} := by
      ext y
      cases y with
      | inl i =>
        simp only [SimpleGraph.mem_neighborFinset, leafGraph_rl, mem_singleton, Sum.inl.injEq]
        exact ⟨And.left, fun he => ⟨he, he.symm ▸ ha⟩⟩
      | inr => simp
    rw [hn, sum_singleton, leafBeta_rl]
    simp only [leafList, card_singleton, Nat.cast_one]
    linarith [(hh _ _ ha).1]
  · have hn : (leafGraph G A q).neighborFinset (.inr z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | inl i =>
        obtain ⟨rfl, hmem⟩ := (leafGraph_rl G A q z i).mp hy
        exact ha hmem
      | inr => exact hy
    simp [hn, leafList]

end Rising.Soft
end
end


/-! ## SoftSupport -/
section
/-! # The spin marginal on the graph with fixed leaves

Projection onto the original sites is a bijection from the support to list
assignments. Each original site has exactly one monochromatic leaf edge, which
contributes the activity of the color chosen there.
-/

open Finset ColoringFiveQuarters Potts Potts.Sampling
open Optimal (wt)
open Optimal.Field (LV leafGraph leafList)

noncomputable section
namespace Rising.Soft

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B : Sym2 V → ℝ} {A : V → Finset ℕ} {h : V → ℕ → ℝ} {q : ℕ}

private def extendLeaf (q : ℕ) (x : V → ℕ) : LV V q → ℕ
  | .inl i => x i
  | .inr z => z.2.val

omit [DecidableEq V] in
private lemma mono_iff {u v : V} {x : V → ℕ} :
    s(u,v) ∈ mono G x ↔ G.Adj u v ∧ x u = x v := by
  simp only [mono, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, decide_eq_true_eq]

/-- A monochromatic edge is either an original edge or the unique
matching pendant edge of an original vertex. -/
private lemma leaf_prod (hA : ∀ i, A i ⊆ range q) {x : V → ℕ} (hx : x ∈ Fintype.piFinset A) :
    (∏ e ∈ mono (leafGraph G A q) (extendLeaf q x), leafBeta B h q e) =
      (∏ e ∈ mono G x, B e) * wt univ h x := by
  have hl := Fintype.mem_piFinset.mp hx
  let color (i : V) : Fin q := ⟨x i, mem_range.mp (hA i (hl i))⟩
  let a : V → LV V q := Sum.inl
  let edge (i : V) : Sym2 (LV V q) := s(.inl i, .inr (i, color i))
  let orig (e : Sym2 V) := Sym2.map a e
  let F : Sym2 V ⊕ V → Sym2 (LV V q) := Sum.elim orig edge
  let src := (mono G x).disjSum (univ : Finset V)
  have hsource : (∏ k ∈ src, leafBeta B h q (F k)) = (∏ e ∈ mono G x, B e) * wt univ h x := by
    rw [prod_disjSum]
    congr 1
    · refine prod_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | h i j => rfl
  rw [← hsource]
  symm
  refine prod_bij (fun k _ => F k) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro (e|i) he
    · induction e using Sym2.ind with
      | h i j =>
        have hc := mono_iff.mp (inl_mem_disjSum.mp he)
        exact mono_iff.mpr ⟨hc.1,hc.2⟩
    · exact mono_iff.mpr ⟨⟨rfl,hl i⟩,rfl⟩
  · rintro (e|i) _ (f|j) _ hEq
    · induction e using Sym2.ind with
      | h u v =>
        induction f using Sym2.ind with
        | h y z =>
          change s(a u,a v) = s(a y,a z) at hEq
          simpa [Sym2.eq_iff, a] using hEq
    · induction e using Sym2.ind with
      | h u v =>
        change s(a u,a v) = edge j at hEq
        simp [a, edge] at hEq
    · induction f using Sym2.ind with
      | h u v =>
        change edge i = s(a u,a v) at hEq
        simp [a, edge] at hEq
    · change edge i = edge j at hEq
      exact congrArg Sum.inr (Sum.inl.inj ((Sym2.eq_iff.mp hEq).resolve_right (by simp)).1)
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨hadj,hcol⟩ := mono_iff.mp he
      cases u with
      | inl i =>
        cases v with
        | inl j => exact ⟨.inl s(i,j), inl_mem_disjSum.mpr (mono_iff.mpr ⟨hadj,hcol⟩), rfl⟩
        | inr z =>
          have hz : (i,color i) = z := Prod.ext hadj.1 (Fin.ext hcol)
          exact ⟨.inr i, inr_mem_disjSum.mpr (mem_univ i), by rw [← hz]; rfl⟩
      | inr z =>
        cases v with
        | inl i =>
          have hz : (i,color i) = z := Prod.ext hadj.1 (Fin.ext hcol.symm)
          exact ⟨.inr i, inr_mem_disjSum.mpr (mem_univ i), by rw [← hz, Sym2.eq_swap]; rfl⟩
        | inr z' => exact False.elim hadj

private lemma leaf_closed_form (hA : ∀ i, A i ⊆ range q)
    {x : LV V q → ℕ} (hx : x ∈ states (leafList A q) q) :
    weight (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q x =
      (∏ i ∈ blanks q x, (0 : LV V q → ℝ) i) *
        ∏ e ∈ mono (leafGraph G A q) x, leafBeta B h q e := by
  have hl : ∀ i, leafList A q i ⊆ range q := by
    rintro (i | z)
    · exact hA i
    · exact singleton_subset_iff.mpr (mem_range.mpr z.2.isLt)
  rw [weight_eq_potts _ _ _ _ _ hl, FlagAvg.potts_of_mem _ _ _ _ _ hx]

private lemma leaf_state_weight (hA : ∀ i, A i ⊆ range q) {x : V → ℕ} (hx : x ∈ Fintype.piFinset A) :
    extendLeaf q x ∈ states (leafList A q) q ∧
    weight (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q (extendLeaf q x) =
      (∏ e ∈ mono G x, B e) * wt univ h x := by
  have hl := Fintype.mem_piFinset.mp hx
  have hs : extendLeaf q x ∈ states (leafList A q) q := by
    refine Fintype.mem_piFinset.mpr (fun v => mem_insert_of_mem ?_)
    cases v with
    | inl i => exact hl i
    | inr z => exact mem_singleton_self _
  have hb : blanks q (extendLeaf q x) = ∅ := by
    rw [blanks, filter_eq_empty_iff]
    intro i _
    have hlt : extendLeaf q x i < q := by
      cases i with
      | inl j => exact mem_range.mp (hA j (hl j))
      | inr z => exact z.2.isLt
    exact ne_of_lt (lt_of_lt_of_le hlt (Nat.le_add_right _ _))
  refine ⟨hs, ?_⟩
  rw [leaf_closed_form hA hs, hb, prod_empty, one_mul, leaf_prod hA hx]

private lemma leaf_projection (hA : ∀ i, A i ⊆ range q)
    {x : LV V q → ℕ} (hx : x ∈ supp (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q) :
    (fun i => x (.inl i)) ∈ Fintype.piFinset A ∧ extendLeaf q (fun i => x (.inl i)) = x := by
  obtain ⟨hs, hw⟩ := mem_filter.mp hx
  rw [leaf_closed_form hA hs] at hw
  have hl : ∀ i, x i ∈ leafList A q i := by
    intro i
    rcases mem_insert.mp (Fintype.mem_piFinset.mp hs i) with hbl | hmem
    · have hb : i ∈ blanks q x := mem_filter.mpr ⟨mem_univ _, hbl⟩
      have hz : (∏ v ∈ blanks q x, (0 : LV V q → ℝ) v) = 0 := prod_eq_zero hb rfl
      rw [hz, zero_mul] at hw
      exact (lt_irrefl _ hw).elim
    · exact hmem
  constructor
  · exact Fintype.mem_piFinset.mpr (fun i => hl (.inl i))
  · funext v
    cases v with
    | inl i => rfl
    | inr z => exact (mem_singleton.mp (hl (.inr z))).symm

/-- Summing an observable of the original sites against the spin marginal is
equivalent to summing it over list assignments with external fields. -/
theorem sum_support (hB : ∀ e, 0 < B e) (hA : ∀ i, A i ⊆ range q)
    (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1) (f : (V → ℕ) → ℝ) :
    (∑ x ∈ supp (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q,
        weight (leafGraph G A q) (leafBeta B h q) 0 (leafList A q) q x * f (fun i => x (.inl i))) =
      ∑ x ∈ Fintype.piFinset A, ((∏ e ∈ mono G x, B e) * wt univ h x) * f x := by
  symm
  refine sum_bij (fun x _ => extendLeaf q x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hs, hw⟩ := leaf_state_weight (G := G) (h := h) (B := B) hA hx
    refine mem_filter.mpr ⟨hs, ?_⟩
    rw [hw]
    exact mul_pos (prod_pos fun e _ => hB e) (prod_pos fun i _ => (hh i _ (Fintype.mem_piFinset.mp hx i)).1)
  · intro x _ y _ heq
    exact funext fun i => congrFun heq (.inl i)
  · intro x hx
    obtain ⟨hproj, heq⟩ := leaf_projection hA hx
    exact ⟨_, hproj, heq⟩
  · intro x hx
    rw [(leaf_state_weight (G := G) (B := B) (h := h) hA hx).2]
    rfl

end Rising.Soft
end
end


/-! ## SoftField -/
section
open Finset ColoringFiveQuarters Potts Potts.Sampling
open Optimal (wt)
open Optimal.Field (LV leafList leafGraph leafList_range HasLeaves projected)
noncomputable section
namespace Rising.Soft

private lemma remove_denominator {a b c z : ℝ} (hz : 0 < z)
    (hle : a - b / z ≤ c) : a * z - b ≤ c * z := by
  simpa only [sub_mul, div_mul_cancel₀ _ hz.ne'] using mul_le_mul_of_nonneg_right hle hz.le

theorem softSI {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (A : V → Finset ℕ)
    {B : Sym2 V → ℝ} (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1) (h u : V → ℕ → ℝ) (ρ : V → ℝ)
    (hA : ∀ i, A i ⊆ range q) (hne : (Fintype.piFinset A).Nonempty)
    (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1)
    (hr : ∀ i, 0 < ρ i ∧ ρ i * (∑ a ∈ A i, h i a) ≤
      (∑ a ∈ A i, h i a) - (∑ j ∈ G.neighborFinset i, (1 - B s(i,j)))) :
    let T := Fintype.piFinset A
    let W := fun x => (∏ e ∈ mono G x, B e) * wt univ h x
    let g := fun x : V → ℕ => ∑ i, u i (x i)
    (∑ x ∈ T, W x * g x ^ 2) * (∑ x ∈ T, W x) - (∑ x ∈ T, W x * g x)^2 ≤
      (∑ x ∈ T, W x * ∑ i, (u i (x i)) ^ 2 / ρ i) * (∑ x ∈ T, W x) := by
  let w : LV V q → ℝ := Sum.elim (fun i => ρ i * ∑ a ∈ A i, h i a)
    (fun z => effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) (.inr z))
  let r : LV V q → ℝ := Sum.elim ρ (fun _ => 1)
  let v : LV V q → ℕ → ℝ := Sum.elim u (fun _ => 0)
  have hw : ∀ i, 0 < w i := by
    rintro (i | z)
    · obtain ⟨x, hx⟩ := hne
      exact mul_pos (hr i).1 (sum_pos (fun a ha => (hh i a ha).1)
        ⟨x i, Fintype.mem_piFinset.mp hx i⟩)
    · exact leafSpare_inr_pos G B q hh z
  have hs : ∀ i, w i ≤ effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) i := by
    rintro (i | z)
    · rw [leafSpare_inl G B h hA]
      exact (hr i).2
    · exact le_rfl
  have hl : HasLeaves (leafGraph G A q) (leafBeta B h q) (leafList A q) w r v := by
    rintro (i | z)
    · exact Or.inr ⟨h i, (hr i).1, rfl, fun a ha => (hh i a ha).1, leaf_exists B G h hA i⟩
    · exact Or.inl rfl
  have hg (x : LV V q → ℕ) : (∑ i, v i (x i)) = ∑ i, u i (x (.inl i)) := by
    rw [Fintype.sum_sum_type]
    simp [v]
  have hu (x : LV V q → ℕ) : (∑ i, v i (x i) ^ 2 / r i) =
      ∑ i, u i (x (.inl i)) ^ 2 / ρ i := by
    rw [Fintype.sum_sum_type]
    simp [v, r]
  have hc := projected (leafList_range hA) (leafBeta_bounds G hB h1 q hh) hw hs hl
  dsimp only at hc ⊢
  simp_rw [hg, hu] at hc
  have hmass := sum_support (G := G) hB hA hh (fun _ => 1)
  simp only [mul_one] at hmass
  rw [hmass, sum_support hB hA hh (fun x => (∑ i, u i (x i)) ^ 2),
    sum_support hB hA hh (fun x => ∑ i, u i (x i)),
    sum_support hB hA hh (fun x => ∑ i, u i (x i) ^ 2 / ρ i)] at hc
  exact remove_denominator (sum_pos (fun x hx =>
    mul_pos (prod_pos fun e _ => hB e) (prod_pos fun i _ => (hh i _ (Fintype.mem_piFinset.mp hx i)).1)) hne) hc


end Rising.Soft
end
end


/-! ## SoftModel -/
section
/-! # Positive, edge-dependent interactions and arbitrary lists -/

open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def law (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e) : Mass (V → ℕ) where
  w x := ∏ e ∈ mono G x, B e
  pos _ := prod_pos fun e _ => hB e

def degree (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (s : Finset V) (i : V) :=
  ∑ j ∈ s.filter (G.Adj i), (1-B s(i,j))

def totalDeg (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (i : V) :=
  ∑ j ∈ G.neighborFinset i, (1-B s(i,j))

structure Slack (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (S : ℝ) : Prop where
  pos : 0 < S
  low : ∀ e, 0 < B e
  high : ∀ e, B e ≤ 1
  bound : ∀ i, S ≤ (L i).card - totalDeg G B i

omit [DecidableEq V] in
lemma Slack.nonneg (h : Slack G L B S) (s : Finset V) (i : V) : 0 ≤ degree G B s i :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (h.high _)

omit [DecidableEq V] in
lemma Slack.mono (h : Slack G L B S) (s : Finset V) (i : V) :
    degree G B s i ≤ totalDeg G B i :=
  sum_le_sum_of_subset_of_nonneg (fun _ hj => (G.mem_neighborFinset i _).mpr (mem_filter.mp hj).2)
    (fun _ _ _ => sub_nonneg.mpr (h.high _))

lemma interior (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (s : Finset V) (i : V) :
    totalDeg (inside G s) B i = if i ∈ s then degree G B s i else 0 := by
  have he : (inside G s).neighborFinset i = if i ∈ s then s.filter (G.Adj i) else ∅ := by
    ext j
    rw [SimpleGraph.mem_neighborFinset]
    by_cases hi : i ∈ s <;> simp [inside,hi,and_comm]
  rw [totalDeg,he]
  split
  · rfl
  · exact sum_empty

def space (L : V → Finset ℕ) := Fintype.piFinset L

def pin (L : V → Finset ℕ) (s : Finset V) (σ : V → ℕ) :=
  (space L).filter (fun x => ∀ i, i ∉ s → x i = σ i)

def pinList (L : V → Finset ℕ) (s : Finset V) (σ : V → ℕ) (i : V) :=
  if i ∈ s then L i else {σ i}

lemma in_space : x ∈ space L ↔ ∀ i, x i ∈ L i := Fintype.mem_piFinset

lemma pin_ne (hσ : σ ∈ space L) (s : Finset V) : (pin L s σ).Nonempty :=
  ⟨σ, mem_filter.mpr ⟨hσ,fun _ _ => rfl⟩⟩

lemma pinList_subset (hσ : σ ∈ space L) (s : Finset V) (i : V) :
    pinList L s σ i ⊆ L i := by
  by_cases h : i ∈ s
  · simp [pinList,h]
  · simpa [pinList,h] using in_space.mp hσ i

lemma pinList_eq (hσ : σ ∈ space L) (s : Finset V) :
    Fintype.piFinset (pinList L s σ) = pin L s σ := by
  ext x
  rw [Fintype.mem_piFinset,pin,mem_filter,in_space]
  constructor
  · intro hx
    exact ⟨fun i => pinList_subset hσ s i (hx i), fun i hi => by
      simpa [pinList,hi] using hx i⟩
  · rintro ⟨hx,he⟩ i
    by_cases hi : i ∈ s
    · simpa [pinList,hi] using hx i
    · simp [pinList,hi,he i hi]

lemma pin_fiber (ha : a ⊆ s) (hx : x ∈ pin L s σ) :
    (pin L s σ).filter (fun y => outside a y = outside a x) = pin L a x := by
  ext y
  simp only [pin,mem_filter]
  constructor
  · rintro ⟨⟨hy,-⟩,h⟩
    exact ⟨hy,fun i hi => congrFun h ⟨i,hi⟩⟩
  · rintro ⟨hy,h⟩
    refine ⟨⟨hy,fun i hi => ?_⟩,funext fun i => h i i.2⟩
    exact (h i (fun hia => hi (ha hia))).trans ((mem_filter.mp hx).2 i hi)

lemma pin_erase (hx : x ∈ pin L s σ) (i : V) :
    (pin L s σ).filter (fun y => y i = x i) = pin L (s.erase i) x := by
  ext y
  simp only [pin,mem_filter]
  constructor
  · rintro ⟨⟨hy,hy'⟩,he⟩
    refine ⟨hy,fun j hj => ?_⟩
    by_cases h : j = i
    · rwa [h]
    · have hj' : j ∉ s := fun hj' => hj (mem_erase.mpr ⟨h,hj'⟩)
      exact (hy' j hj').trans ((mem_filter.mp hx).2 j hj').symm
  · rintro ⟨hy,h⟩
    refine ⟨⟨hy,fun j hj => ?_⟩,h i (notMem_erase _ _)⟩
    exact (h j (fun hjs => hj (mem_of_mem_erase hjs))).trans ((mem_filter.mp hx).2 j hj)

lemma pin_univ (σ : V → ℕ) (L : V → Finset ℕ) : pin L univ σ = space L := by simp [pin]

lemma pin_self (hx : x ∈ space L) : pin L ∅ x = {x} := by
  ext y
  simp only [pin,mem_filter,mem_singleton]
  exact ⟨fun h => funext fun i => h.2 i (notMem_empty i), by
    rintro rfl
    exact ⟨hx,fun _ _ => rfl⟩⟩

lemma pin_swap (hy : y ∈ pin L s x) : pin L s y = pin L s x := by
  ext z
  simp only [pin,mem_filter]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    by rw [(mem_filter.mp hy).2 i hi]


end Rising.Soft
end
end


/-! ## SoftScore -/
section
/-! # The available mass with unequal edge factors -/

open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def score (B : Sym2 V → ℝ) (i : V) (u : Finset V) (x : V → ℕ) (c : ℕ) :=
  ∏ j ∈ u, edgeAt (B s(i,j)) c (x j)

def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s : Finset V) (σ : V → ℕ) (i : V) (c : ℕ) :=
  if i ∈ s then score B i (G.neighborFinset i \ s) σ c else 1

omit [Fintype V] [DecidableEq V] in
lemma score_pos (hB : ∀ e, 0 < B e) (i : V) (u : Finset V) (x : V → ℕ) (c : ℕ) :
    0 < score B i u x c := by
  refine prod_pos fun j _ => ?_
  unfold edgeAt
  split
  · exact hB _
  · exact zero_lt_one

omit [Fintype V] [DecidableEq V] in
lemma score_le (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1)
    (i : V) (u : Finset V) (x : V → ℕ) (c : ℕ) : score B i u x c ≤ 1 :=
  prod_le_one (fun j _ => (edgeAt_bound (hB _) (h1 _) c (x j)).1.le)
    (fun j _ => (edgeAt_bound (hB _) (h1 _) c (x j)).2)

omit [Fintype V] [DecidableEq V] in
lemma score_sum (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1)
    (i : V) (u : Finset V) (x : V → ℕ) (A : Finset ℕ) :
    (A.card : ℝ) - ∑ j ∈ u, (1-B s(i,j)) ≤ ∑ c ∈ A, score B i u x c := by
  refine le_trans ?_ (sum_le_sum fun c (_ : c ∈ A) =>
    Potts.Counting.one_sub_sum_le_prod u (fun j => edgeAt (B s(i,j)) c (x j))
      fun j _ => ⟨(edgeAt_bound (hB _) (h1 _) _ _).1.le,(edgeAt_bound (hB _) (h1 _) _ _).2⟩)
  conv_rhs => rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm]
  apply sub_le_sub_left
  apply sum_le_sum
  intro j _
  simp only [edgeAt, apply_ite (fun x : ℝ => 1 - x), sub_self, ← sum_filter]
  have h : A.filter (fun c => c = x j) ⊆ {x j} :=
    fun c hc => mem_singleton.mpr (mem_filter.mp hc).2
  simpa using sum_le_sum_of_subset_of_nonneg (f := fun _ => 1-B s(i,j)) h
    (fun _ _ _ => sub_nonneg.mpr (h1 _))

lemma cut_sum (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s : Finset V) (i : V) :
    (∑ j ∈ G.neighborFinset i \ s, (1-B s(i,j))) + degree G B s i = totalDeg G B i := by
  have hn : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by ext; simp [and_comm]
  rw [degree,← hn,totalDeg]
  simpa only [show G.neighborFinset i \ (G.neighborFinset i ∩ s) =
    G.neighborFinset i \ s by ext; simp] using
    sum_sdiff (f := fun j => 1-B s(i,j)) (inter_subset_left (s₁ := G.neighborFinset i) (s₂ := s))

lemma boundary_sum (h : Slack G L B S) (σ : V → ℕ) (hi : i ∈ s) :
    S + degree G B s i ≤ ∑ c ∈ L i, boundary G B s σ i c := by
  simp only [boundary,if_pos hi]
  exact le_trans (by linarith [h.bound i,cut_sum G B s i]) (score_sum h.low h.high i _ _ _)

lemma boundary_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e)
    (h1 : ∀ e, B e ≤ 1) (s : Finset V) (σ : V → ℕ) (i : V) (a : ℕ) :
    0 < boundary G B s σ i a ∧ boundary G B s σ i a ≤ 1 := by
  unfold boundary
  split
  · exact ⟨score_pos hB _ _ _ _,score_le hB h1 _ _ _ _⟩
  · exact ⟨one_pos,le_rfl⟩

lemma score_split (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (a : ℕ)
    (hi : i ∈ s) (hx : x ∈ pin L s σ) :
    score B i (G.neighborFinset i) x a =
      boundary G B s σ i a * score B i (s.filter (G.Adj i)) x a := by
  have h : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by ext; simp [and_comm]
  unfold boundary score
  rw [if_pos hi, ← h, ← prod_sdiff (inter_subset_left (s₁ := G.neighborFinset i) (s₂ := s)),
    show G.neighborFinset i \ (G.neighborFinset i ∩ s) = G.neighborFinset i \ s by ext; simp]
  congr 1
  exact prod_congr rfl fun j hj => by rw [(mem_filter.mp hx).2 j (mem_sdiff.mp hj).2]

end Rising.Soft
end
end


/-! ## SoftFactor -/
section
/-! # Factoring over a pin with one factor for each crossing edge -/

open Potts
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma product_split (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s : Finset V) (x : V → ℕ) :
    (∏ e ∈ mono G x, B e) =
      (∏ e ∈ mono (inside G s) x, B e) * (∏ e ∈ mono (inside G sᶜ) x, B e) *
      ∏ i ∈ s, ∏ j ∈ crosses G s x i, B s(i,j) := by
  let M := mono (inside G s) x
  let N := mono (inside G sᶜ) x
  let E := mono G x
  have hM : M ⊆ E := by
    intro e he
    induction e using Sym2.ind with
    | h i j =>
      obtain ⟨h,g⟩ := Counting.mem_mono_mk.mp he
      exact Counting.mem_mono_mk.mpr ⟨h.1,g⟩
  have hN : N ⊆ E := by
    intro e he
    induction e using Sym2.ind with
    | h i j =>
      obtain ⟨h,g⟩ := Counting.mem_mono_mk.mp he
      exact Counting.mem_mono_mk.mpr ⟨h.1,g⟩
  have hd : Disjoint M N := by
    refine disjoint_left.mpr fun e he hf => ?_
    induction e using Sym2.ind with
    | h i j => exact mem_compl.mp (Counting.mem_mono_mk.mp hf).1.2.1 (Counting.mem_mono_mk.mp he).1.2.1
  have hc : (∏ z ∈ s.sigma (crosses G s x), B s(z.1,z.2)) = ∏ e ∈ E \ (M ∪ N), B e := by
    refine prod_bij (fun z _ => s(z.1,z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i,j⟩ hz
      obtain ⟨hi,hj⟩ := mem_sigma.mp hz
      obtain ⟨hkj,hcol⟩ := mem_filter.mp hj
      obtain ⟨hadj,hout⟩ := mem_sdiff.mp hkj
      refine mem_sdiff.mpr ⟨Counting.mem_mono_mk.mpr
        ⟨(G.mem_neighborFinset _ _).mp hadj,hcol⟩, ?_⟩
      intro he
      rcases mem_union.mp he with h|h
      · exact hout (Counting.mem_mono_mk.mp h).1.2.2
      · exact mem_compl.mp (Counting.mem_mono_mk.mp h).1.2.1 hi
    · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
      change s(i,j) = s(k,l) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact False.elim ((mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hij).2).1).2
          (mem_sigma.mp hkl).1)
    · intro e he
      induction e using Sym2.ind with
      | h i j =>
        obtain ⟨hh,hn⟩ := mem_sdiff.mp he
        obtain ⟨hadj,hcol⟩ := Counting.mem_mono_mk.mp hh
        by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
        · exact False.elim (hn (mem_union_left _ (Counting.mem_mono_mk.mpr ⟨⟨hadj,hi,hj⟩,hcol⟩)))
        · exact ⟨⟨i,j⟩,mem_sigma.mpr ⟨hi,mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj,hj⟩,hcol⟩⟩,rfl⟩
        · exact ⟨⟨j,i⟩,mem_sigma.mpr ⟨hj,mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,hi⟩,hcol.symm⟩⟩,Sym2.eq_swap⟩
        · exact False.elim (hn (mem_union_right _ (Counting.mem_mono_mk.mpr
            ⟨⟨hadj,mem_compl.mpr hi,mem_compl.mpr hj⟩,hcol⟩)))
  rw [prod_sigma] at hc
  change (∏ e ∈ E, B e) = (∏ e ∈ M, B e) * (∏ e ∈ N, B e) * _
  rw [hc,← prod_union hd,mul_comm,prod_sdiff (union_subset hM hN)]

lemma external_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ pin L s σ) :
    mono (inside G sᶜ) x = mono (inside G sᶜ) σ := by
  ext e
  induction e using Sym2.ind with
  | h i j =>
    rw [Counting.mem_mono_mk, Counting.mem_mono_mk]
    exact and_congr_right fun h => by
      rw [(mem_filter.mp hx).2 i (mem_compl.mp h.2.1),
        (mem_filter.mp hx).2 j (mem_compl.mp h.2.2)]

lemma factor (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e)
    (hx : x ∈ pin L s σ) :
    (law G hB).w x = (∏ e ∈ mono (inside G sᶜ) σ, B e) *
      ((∏ e ∈ mono (inside G s) x, B e) * ∏ i ∈ s, boundary G B s σ i (x i)) := by
  change (∏ e ∈ mono G x, B e) = _
  rw [product_split G B s,external_eq G hx]
  have he : (∏ i ∈ s, boundary G B s σ i (x i)) = ∏ i ∈ s, ∏ j ∈ crosses G s x i, B s(i,j) := by
    refine prod_congr rfl fun i hi => ?_
    rw [boundary,if_pos hi,score,crosses,prod_filter]
    refine prod_congr rfl fun j hj => ?_
    rw [edgeAt,(mem_filter.mp hx).2 j (mem_sdiff.mp hj).2]
  rw [he]
  ring

end Rising.Soft
end
end


/-! ## SoftPinned -/
section
/-! # The forest projection after pinning and a bounded tilt of the colors -/

open Optimal (wt)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
private lemma rate_mass_le {d b a r m : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (ha : 0 < a)
    (hr : r ≤ 1 - (d / b) / a) (hm : b * a ≤ m) : r * m ≤ m - d := by
  rw [div_div] at hr
  have hr' : d / (b * a) ≤ 1 - r := by linarith
  have hr0 : 0 ≤ 1 - r := (div_nonneg hd (mul_pos hb ha).le).trans hr'
  have hd' : d ≤ (1 - r) * m :=
    ((div_le_iff₀ (mul_pos hb ha)).mp hr').trans (mul_le_mul_of_nonneg_left hm hr0)
  linarith


theorem tilt_pinned {α ρ : V → ℝ} (hs : Slack G L B S)
    (hq : ∀ i, L i ⊆ range q) (hσ : σ ∈ space L)
    (ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1)
    (hr : ∀ i ∈ s, 0 < ρ i ∧
      ρ i ≤ 1 - (degree G B s i / (S + degree G B s i)) / α i) :
    TiltSI (law G hs.low) (pin L s σ) s α ρ := by
  intro w hw u
  let t := fun i a => if i ∈ s then max (α i) (min (w i a) 1) else 1
  let h := fun i a => boundary G B s σ i a * t i a
  let v := fun i a => if i ∈ s then u i a else 0
  let r := fun i => if i ∈ s then ρ i else 1
  have ht (i) (a) : 0 < t i a ∧ t i a ≤ 1 := by
    unfold t
    split_ifs with hi
    · exact ⟨(ha i hi).1.trans_le (le_max_left _ _),
        max_le (ha i hi).2 (min_le_right _ _)⟩
    · exact ⟨one_pos, le_rfl⟩
  have hh (i) (a) : 0 < h i a ∧ h i a ≤ 1 := by
    have hb := boundary_bound G hs.low hs.high s σ i a
    exact ⟨mul_pos hb.1 (ht i a).1,mul_le_one₀ hb.2 (ht i a).1.le (ht i a).2⟩
  have hr' (i : V) : 0 < r i ∧ r i * (∑ a ∈ pinList L s σ i, h i a) ≤
      (∑ a ∈ pinList L s σ i, h i a) - totalDeg (inside G s) B i := by
    rw [interior]
    by_cases hi : i ∈ s
    · rw [if_pos hi, show r i = ρ i by simp [r, hi]]
      refine ⟨(hr i hi).1, rate_mass_le (hs.nonneg s i) (add_pos_of_pos_of_nonneg hs.pos (hs.nonneg s i))
        (ha i hi).1 (hr i hi).2 ?_⟩
      rw [pinList,if_pos hi]
      refine (mul_le_mul_of_nonneg_right (boundary_sum hs σ hi)
        (ha i hi).1.le).trans ?_
      rw [sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (show α i ≤ t i a by simp only [t,if_pos hi]; exact le_max_left _ _)
        (boundary_bound G hs.low hs.high s σ i a).1.le
    · simp [r,hi]
  have hne : (Fintype.piFinset (pinList L s σ)).Nonempty := by
    rw [pinList_eq hσ s]
    exact pin_ne hσ s
  have hsi := softSI (inside G s) q (pinList L s σ) hs.low hs.high h v r
    (fun i => (pinList_subset hσ s i).trans (hq i)) hne (fun i a _ => hh i a) hr'
  have hg (x : V → ℕ) : (∑ i, v i (x i)) = ∑ i ∈ s, u i (x i) := by
    simp only [v, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hu (x : V → ℕ) : (∑ i, (v i (x i)) ^ 2 / r i) =
      ∑ i ∈ s, (u i (x i)) ^ 2 / ρ i := by
    rw [← sum_subset (subset_univ s) (f := fun i => (v i (x i)) ^ 2 / r i)
      (fun i _ hi => by simp [v, hi])]
    exact sum_congr rfl fun i hi => by simp [v, r, hi]

  let C := (∏ e ∈ mono (inside G sᶜ) σ, B e)
  have hC : 0 < C := prod_pos (fun e _ => hs.low e)
  let W := fun x => (∏ e ∈ mono (inside G s) x, B e) * wt univ h x
  have hW (x) (hx : x ∈ pin L s σ) : (law G hs.low).w x * wt s w x = C * W x := by
    have eq : wt univ h x =
        (∏ i ∈ s, boundary G B s σ i (x i)) * wt s w x := by
      unfold wt
      rw [← prod_subset (subset_univ s) (f := fun i => h i (x i))
        (fun i _ hi => by simp [h,t,boundary,hi]), ← prod_mul_distrib]
      exact prod_congr rfl fun i hi => by
        simp only [h,t, if_pos hi, min_eq_left (hw i hi x hx).2, max_eq_right (hw i hi x hx).1]
    rw [factor G hs.low hx]
    unfold W C
    rw [eq]
    ring
  dsimp only at hsi ⊢
  rw [pinList_eq hσ s] at hsi
  simp_rw [hg, hu] at hsi
  have hsum (F : (V → ℕ) → ℝ) :
      ∑ x ∈ pin L s σ, (law G hs.low).w x * wt s w x * F x =
      C * ∑ x ∈ pin L s σ, W x * F x := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [hW x hx, mul_assoc]
  rw [hsum, hsum, hsum, sum_congr rfl hW, ← mul_sum]
  unfold W
  convert mul_le_mul_of_nonneg_left hsi (sq_nonneg C) using 1 <;> first | rfl | ring

end Rising.Soft
end
end


/-! ## SoftFiber -/
section
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma change_mem (hi : i ∈ s) (hx : x ∈ pin L s σ) {a : ℕ} (ha : a ∈ L i) :
    update x i a ∈ pin L s σ := by
  refine mem_filter.mpr ⟨in_space.mpr fun j => ?_,fun j hj => ?_⟩
  · by_cases h : j = i
    · simpa [h] using ha
    · rw [update_of_ne h]
      exact in_space.mp (mem_filter.mp hx).1 j
  · have h : j ≠ i := fun he => hj (he.symm ▸ hi)
    rw [update_of_ne h]
    exact (mem_filter.mp hx).2 j hj

lemma own (hx : x ∈ space L) (s : Finset V) : x ∈ pin L s x :=
  mem_filter.mpr ⟨hx,fun _ _ => rfl⟩

lemma on_pin (hy : y ∈ pin L {i} x) : update x i (y i) = y := by
  ext j
  by_cases h : j = i
  · simp [h]
  · rw [update_of_ne h, (mem_filter.mp hy).2 j (by simpa using h)]

lemma change_sum (hx : x ∈ space L) (i : V) (f : (V → ℕ) → ℝ) :
    (∑ y ∈ pin L {i} x, f y) = ∑ a ∈ L i, f (update x i a) := by
  symm
  apply sum_bij (fun a _ => update x i a)
  · exact fun a ha => change_mem (mem_singleton_self i) (own hx _) ha
  · intro a _ b _ h
    simpa only [update_self] using congrFun h i
  · exact fun y hy => ⟨y i,in_space.mp (mem_filter.mp hy).1 i,on_pin hy⟩
  · exact fun _ _ => rfl


def P (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (i : V) (f : (V → ℕ) → ℝ) (x : V → ℕ) :=
  E μ (pin L {i} x) f

def norm (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (B : Sym2 V → ℝ)
    (x : V → ℕ) (i : V) := ∑ a ∈ L i, score B i (G.neighborFinset i) x a

omit [DecidableEq V] in
lemma norm_ge (hs : Slack G L B S) (x : V → ℕ) (i : V) :
    S ≤ norm G L B x i := (hs.bound i).trans (score_sum hs.low hs.high i _ _ _)

lemma factor_single (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e)
    (hy : y ∈ pin L {i} x) :
    (law G hB).w y = (law (inside G {i}ᶜ) hB).w x * score B i (G.neighborFinset i) x (y i) := by
  have hh : G.neighborFinset i \ {i} = G.neighborFinset i := by
    ext j
    exact ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,fun hji =>
      ((G.mem_neighborFinset _ _).mp h).ne (mem_singleton.mp hji).symm⟩⟩
  rw [factor G hB hy, single_mono, prod_empty, one_mul, prod_singleton, boundary,
    if_pos (mem_singleton_self i), hh]
  rfl

lemma avg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e) (hx : x ∈ space L)
    (i : V) (f : (V → ℕ) → ℝ) :
    P (law G hB) L i f x =
      (∑ a ∈ L i, score B i (G.neighborFinset i) x a * f (update x i a)) /
        norm G L B x i := by
  unfold P E Z norm
  have hc : 0 < (law (inside G {i}ᶜ) hB).w x := (law (inside G {i}ᶜ) hB).pos x
  rw [change_sum hx,change_sum hx]
  have h (a : ℕ) (ha : a ∈ L i) :
      (law G hB).w (update x i a) = (law (inside G {i}ᶜ) hB).w x *
        score B i (G.neighborFinset i) x a := by
    rw [factor_single G hB (change_mem (mem_singleton_self i) (own hx _) ha),update_self]
  rw [sum_congr rfl (fun a ha => congrArg (· * f (update x i a)) (h a ha)), sum_congr rfl h]
  simp only [mul_assoc, ← mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

lemma E_P (μ : Mass (V → ℕ)) (hi : i ∈ s) (σ : V → ℕ) (L : V → Finset ℕ)
    (f : (V → ℕ) → ℝ) : E μ (pin L s σ) (P μ L i f) = E μ (pin L s σ) f := by
  rw [← E_given μ (pin L s σ) (outside {i}) f]
  refine E_congr _ _ fun x hx => ?_
  rw [given,pin_fiber (singleton_subset_iff.mpr hi) hx]
  rfl

lemma avg_mul (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e) (hi : i ∈ s)
    (hx : x ∈ pin L s σ) {h : (V → ℕ) → ℝ}
    (hc : ∀ x ∈ pin L s σ, ∀ y ∈ pin L s σ, (∀ j, j ≠ i → x j = y j) → h x = h y)
    (g : ℕ → ℝ) :
    P (law G hB) L i (fun y => g (y i) * h y) x =
      P (law G hB) L i (fun y => g (y i)) x * h x := by
  rw [P, P, ← E_mul]
  refine E_congr _ _ fun y hy => ?_
  have hys : y ∈ pin L s σ := by
    rw [← pin_fiber (singleton_subset_iff.mpr hi) hx] at hy
    exact (mem_filter.mp hy).1
  rw [hc y hys x hx (fun j hj => (mem_filter.mp hy).2 j (by simpa using hj))]

end Rising.Soft
end
end


/-! ## SoftAvoid -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma norm_deleted (hs : Slack G L B S) (x : V → ℕ) (ha : G.Adj i j) :
    S + (1-B s(i,j)) ≤ norm (inside G {i}ᶜ) L B x j := by
  have hi : i ∈ G.neighborFinset j := (G.mem_neighborFinset j i).mpr ha.symm
  have he : (inside G {i}ᶜ).neighborFinset j = (G.neighborFinset j).erase i := by
    ext k
    rw [SimpleGraph.mem_neighborFinset]
    simp [inside,ha.ne', and_comm]
  refine le_trans ?_ (score_sum hs.low hs.high j _ _ _)
  rw [he,show s(i,j) = s(j,i) from Sym2.eq_swap]
  have hb := hs.bound j
  unfold totalDeg at hb
  linarith [sum_erase_add (f := fun k => 1 - B s(j,k)) _ hi]

lemma one_edge (hs : Slack G L B S) (hx : x ∈ space L) (ha : G.Adj i j) (a : ℕ) :
    1 ≤ Real.exp ((1-B s(i,j))/S) *
      P (law (inside G {i}ᶜ) hs.low) L j (fun y => edgeAt (B s(i,j)) a (y j)) x := by
  rw [avg_eq _ _ hx]
  simp only [update_self]
  let H := inside G {i}ᶜ
  let u := fun c => score B j (H.neighborFinset j) x c
  let w := ∑ c ∈ L j, u c * edgeAt (B s(i,j)) a c
  have hn : S + (1 - B s(i,j)) ≤ norm H L B x j := norm_deleted hs x ha
  have hl : norm H L B x j - (1-B s(i,j)) ≤ w := by
    rw [sub_le_comm]
    unfold w norm
    rw [← sum_sub_distrib]
    have he (c : ℕ) :
        u c - u c * edgeAt (B s(i,j)) a c = if c = a then u c * (1-B s(i,j)) else 0 := by
      by_cases h : c = a
      · simp [edgeAt,h,mul_sub]
      · simp [edgeAt,h,Ne.symm h]
    change ∑ c ∈ L j, (u c - u c * edgeAt (B s(i,j)) a c) ≤ 1-B s(i,j)
    simp_rw [he]
    rw [← sum_filter]
    have hsub : (L j).filter (fun c => c = a) ⊆ {a} :=
      fun c hc => mem_singleton.mpr (mem_filter.mp hc).2
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun c _ _ => mul_nonneg (score_pos hs.low _ _ _ _).le (sub_nonneg.mpr (hs.high _)))).trans ?_
    rw [sum_singleton]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (hs.high _)) (score_le hs.low hs.high _ _ _ _)

  have hb := sub_nonneg.mpr (hs.high s(i,j))
  have hp := hs.pos
  have hw : S ≤ w := by linarith
  change 1 ≤ _ * (w / norm H L B x j)
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < norm H L B x j),one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hp.le.trans hw))
  have hd := mul_le_mul_of_nonneg_left hw (div_nonneg hb hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at hd
  linarith

lemma avoid (hs : Slack G L B S) (hσ : σ ∈ space L)
    (u : Finset V) (hu : u ⊆ s.filter (G.Adj i)) (a : ℕ) :
    1 ≤ Real.exp ((∑ j ∈ u, (1-B s(i,j)))/S) *
      E (law (inside G {i}ᶜ) hs.low) (pin L s σ) (fun x => score B i u x a) := by
  induction u using Finset.induction_on with
  | empty =>
    simp [score,E_const _ _ (pin_ne hσ s)]
  | @insert j u hi ih =>
    obtain ⟨hin,hus⟩ := insert_subset_iff.mp hu
    obtain ⟨his,had⟩ := mem_filter.mp hin
    let H := fun x => score B i u x a
    let T := pin L s σ
    let μ := law (inside G {i}ᶜ) hs.low
    have hc : ∀ x ∈ T, ∀ y ∈ T, (∀ k, k ≠ j → x k = y k) → H x = H y := by
      intro x _ y _ he
      exact prod_congr rfl fun k hj => congrArg (edgeAt (B s(i,k)) a) (he k (by rintro rfl; contradiction))
    have h : E μ T H ≤ Real.exp ((1-B s(i,j))/S) * E μ T (fun y => edgeAt (B s(i,j)) a (y j) * H y) := by
      rw [← E_P μ his σ L (fun y => edgeAt (B s(i,j)) a (y j) * H y), ← E_smul]
      refine E_mono _ _ fun x hx => ?_
      rw [avg_mul (inside G {i}ᶜ) hs.low his hx hc (edgeAt (B s(i,j)) a), ← mul_assoc]
      exact le_mul_of_one_le_left (score_pos hs.low _ _ _ _).le
        (one_edge hs (mem_filter.mp hx).1 had a)
    rw [sum_insert hi,add_div,add_comm,Real.exp_add,mul_assoc]
    simp only [score, prod_insert hi]
    exact (ih hus).trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
end Rising.Soft
end
end


/-! ## SoftDelete -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma scatter (hs : Slack G L B S) (hi : i ∈ s)
    (g : ℕ → ℝ) :
    let μ := law (inside G {i}ᶜ) hs.low
    let T := pin L s σ
    E μ T (fun x => ∑ a ∈ L i, score B i (G.neighborFinset i) x a * g a) =
      (L i).card * E μ T (fun x => score B i (G.neighborFinset i) x (x i) * g (x i)) := by
  intro μ T
  rw [← E_P μ hi σ L (fun x => score B i (G.neighborFinset i) x (x i) * g (x i)),← E_smul]
  refine E_congr _ _ fun x hx => ?_
  have hc : 0 < ((L i).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    ⟨_,in_space.mp (mem_filter.mp hx).1 i⟩)
  have he : (inside G {i}ᶜ).neighborFinset i = ∅ := by
    ext j
    rw [SimpleGraph.mem_neighborFinset]
    simp [inside]
  rw [avg_eq _ _ (mem_filter.mp hx).1,norm,he]
  simp only [score,prod_empty,update_self,one_mul,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_div_cancel₀ _ hc.ne']
  refine sum_congr rfl fun c _ => congrArg (· * g c) (prod_congr rfl fun j hj => ?_)
  rw [update_of_ne ((G.mem_neighborFinset i j).mp hj).ne']

lemma reweight (hs : Slack G L B S) (hi : i ∈ s) (hσ : σ ∈ space L) (g : ℕ → ℝ) :
    let μ := law (inside G {i}ᶜ) hs.low
    let T := pin L s σ
    E μ T (fun x => ∑ a ∈ L i, score B i (G.neighborFinset i) x a * g a) =
      E μ T (fun x => norm G L B x i) * E (law G hs.low) T (fun x => g (x i)) := by
  intro μ T
  have he := scatter (σ := σ) hs hi (fun _ => 1)
  simp only [mul_one] at he
  rw [scatter hs hi,show E μ T (fun x => norm G L B x i) = _ from he,mul_assoc]
  congr 1
  have hp := Z_pos (law G hs.low) T (pin_ne hσ _)
  have hw (x) (hx : x ∈ T) :
      μ.w x * score B i (G.neighborFinset i) x (x i) = (law G hs.low).w x :=
    (factor_single G hs.low (own (mem_filter.mp hx).1 {i})).symm
  unfold E
  simp only [← mul_assoc]
  rw [sum_congr rfl hw,sum_congr rfl (fun x hx => congrArg (· * g (x i)) (hw x hx))]
  unfold Z at *
  field_simp
end Rising.Soft
end
end


/-! ## SoftDom -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

private lemma normalization_ratio (hs : Slack G L B S) (hi : i ∈ s)
    (hx : x ∈ pin L s σ) :
    (∑ a ∈ L i, boundary G B s σ i a) ≤
      norm G L B x i * Real.exp (degree G B s i/S) := by
  let U := s.filter (G.Adj i)
  let A := ∑ a ∈ L i, boundary G B s σ i a
  let N := norm G L B x i
  have hn : S ≤ N := norm_ge hs x i
  have hh : 0 < N := hs.pos.trans_le hn
  have hA : A - N ≤ degree G B s i := by
    unfold A N norm
    rw [← sum_sub_distrib]
    refine le_trans (b := ∑ a ∈ L i, (1 - score B i U x a)) ?_ ?_
    · apply sum_le_sum
      intro a _
      rw [score_split G B a hi hx]
      change boundary G B s σ i a - boundary G B s σ i a * score B i U x a ≤ _
      rw [show boundary G B s σ i a - boundary G B s σ i a * score B i U x a =
          boundary G B s σ i a * (1-score B i U x a) by ring]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (score_le hs.low hs.high _ _ _ _))
        (boundary_bound G hs.low hs.high _ _ _ _).2
    · rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      exact sub_le_comm.mp (score_sum hs.low hs.high i U x (L i))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hh.le)
  have hd := mul_le_mul_of_nonneg_right hn (div_nonneg (hs.nonneg s i) hs.pos.le)
  rw [mul_div_cancel₀ _ hs.pos.ne'] at hd
  change A ≤ N * _
  linarith

lemma mean_lower (hs : Slack G L B S) (hi : i ∈ s) (hσ : σ ∈ space L)
    (g : ℕ → ℝ) (hg : ∀ a ∈ L i, 0 ≤ g a) :
    (∑ a ∈ L i, boundary G B s σ i a * g a) ≤
      Real.exp (degree G B s i/S) *
        ((∑ a ∈ L i, boundary G B s σ i a) *
          E (law G hs.low) (pin L s σ) (fun x => g (x i))) := by
  let μ := law (inside G {i}ᶜ) hs.low
  let T := pin L s σ
  let U := s.filter (G.Adj i)
  let d := degree G B s i / S
  let F := fun a => boundary G B s σ i a * g a
  calc
    _ ≤ Real.exp (d) * ∑ a ∈ L i, F a * E μ T (fun x => score B i U x a) := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [mul_left_comm]
      exact le_mul_of_one_le_right
        (mul_nonneg (boundary_bound G hs.low hs.high _ _ _ _).1.le (hg a ha))
        (avoid hs hσ U (Subset.refl _) a)
    _ = Real.exp (d) * E μ T (fun x => ∑ a ∈ L i, F a * score B i U x a) := by
      rw [weighted_mean μ T (L i) F (fun a x => score B i U x a)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have he : E μ T (fun x => ∑ a ∈ L i, F a * score B i U x a) =
          E μ T (fun x => ∑ a ∈ L i, score B i (G.neighborFinset i) x a * g a) := by
        refine E_congr _ _ fun x hx => sum_congr rfl fun a _ => ?_
        rw [score_split G B a hi hx]
        unfold F U
        ring
      rw [he,reweight hs hi hσ]
      refine mul_le_mul_of_nonneg_right ?_ (E_nonneg _ _ fun x hx =>
        hg _ (in_space.mp (mem_filter.mp hx).1 _))
      conv_rhs => rw [← E_const μ T (pin_ne hσ _) (∑ a ∈ L i, boundary G B s σ i a)]
      refine E_mono _ _ fun x hx => sum_le_sum fun a _ => ?_
      rw [score_split G B a hi hx]
      exact mul_le_of_le_one_right (boundary_bound G hs.low hs.high _ _ _ _).1.le
        (score_le hs.low hs.high _ _ _ _)

lemma dom_pinned (hs : Slack G L B S) (s : Finset V) (hσ : σ ∈ space L) :
    Dom (law G hs.low) (pin L s σ) s
      (fun i => Real.exp (2 * (degree G B s i / S))) := by
  intro i hi g hg h hh hconst
  let μ := law G hs.low
  let T := pin L s σ
  let d := degree G B s i / S
  have hg' (a) (ha : a ∈ L i) : 0 ≤ g a := by
    simpa only [update_self] using hg _ (change_mem hi (own hσ _) ha)
  have hmean := mean_lower hs hi hσ g hg'
  rw [← E_P μ hi σ L (fun x => g (x i) * h x), ← E_smul]
  refine E_mono _ _ fun x hx => ?_
  rw [avg_mul G hs.low hi hx hconst]
  refine mul_le_mul_of_nonneg_right ?_ (hh x hx)
  rw [avg_eq G hs.low (mem_filter.mp hx).1, div_le_iff₀ (hs.pos.trans_le (norm_ge hs x i))]
  simp only [update_self]
  calc
    _ ≤ ∑ a ∈ L i, boundary G B s σ i a * g a := by
      refine sum_le_sum fun a ha => ?_
      rw [score_split G B a hi hx]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
        (boundary_bound G hs.low hs.high _ _ _ _).1.le (score_le hs.low hs.high _ _ _ _)) (hg' _ ha)
    _ ≤ _ := by
      refine hmean.trans ?_
      have he := mul_le_mul_of_nonneg_right (normalization_ratio hs hi hx) (E_nonneg μ T hg)
      refine (mul_le_mul_of_nonneg_left he (Real.exp_pos (d)).le).trans_eq ?_
      change _ = Real.exp (2*d) * E μ T _ * _
      rw [show (2:ℝ)*d = d + d by ring,Real.exp_add]
      ring

end Rising.Soft
end
end


/-! ## SoftEI -/
section
/-! # The projection-to-entropy step, including zero effective degree -/
open Optimal (exists_params)
open Filter Topology
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def rate (κ d : ℝ) := max (κ^2/32) (1-8*Real.sqrt d)

omit [Fintype V] [DecidableEq V] in
lemma rates {κ : ℝ} {d : V → ℝ} {T : Finset (V → ℕ)}
    (hk : 0 < κ) (hk1 : κ < 1) (hT : T.Nonempty)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hmax : ∀ i ∈ s, d i ≤ 1/κ-1)
    (hdom : Dom ν T s (fun i => Real.exp (3*d i)))
    (hsi : ∀ {α ρ : V → ℝ}, (∀ i ∈ s, 0 < α i ∧ α i ≤ 1) →
      (∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1 - (d i / (1+d i)) / α i) →
      TiltSI ν T s α ρ) :
    EI ν T s (fun i => rate κ (d i)) := by
  intro f hf
  let F := fun t : ℝ => ∑ i ∈ s, rate κ (d i + t) * ent ν T (given ν T (fun x => x i) f)
  have hc : Continuous F := by unfold F rate; fun_prop
  suffices F 0 ≤ ent ν T f by simpa [F] using this
  apply le_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  choose! α ρ m M t hclip hρ hlo hhi using fun i (hi : i ∈ s) =>
    exists_params hk hk1 (hd i hi) (hmax i hi) (add_pos_of_nonneg_of_pos (hd i hi) hz)
      (le_add_of_nonneg_right hz.le)
  have ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1 := fun i hi =>
    ⟨(hclip i hi).ha, (hclip i hi).ha1⟩
  have hr : ∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1 := fun i hi =>
    ⟨(hclip i hi).hp, (hclip i hi).hp1⟩
  have hs := hsi ha (ρ := ρ) (fun i hi => ⟨(hr i hi).1,hρ i hi⟩)
  have hR := restricted_of_si hT ha hr hs
  have hP := product_of_clip (m := m) (M := M) (t := t) hT hdom hR hclip
  have h := ei_of_product hT (fun i hi => mul_pos (hr i hi).1 (hclip i hi).ht) hP
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (max_le (hlo i hi) (by linarith only [hhi i hi] : 1-8*Real.sqrt (d i+z) ≤ ρ i*t i)) ?_) (h f hf)
  exact ent_nonneg ν _ fun x _ => E_nonneg ν _ fun y hy => hf y (mem_filter.mp hy).1

lemma local_ei {κ : ℝ} (hk : 0 < κ) (hk1 : κ < 1) (hs : Slack G L B S)
    (hq : ∀ i, L i ⊆ range q) (hmax : ∀ i, totalDeg G B i/S ≤ 1/κ-1)
    (s : Finset V) (hσ : σ ∈ space L) :
    EI (law G hs.low) (pin L s σ) s (fun i => rate κ (degree G B s i / S)) := by
  refine rates hk hk1 (pin_ne hσ s) (fun i _ => div_nonneg (hs.nonneg s i) hs.pos.le)
    (fun i _ => (div_le_div_of_nonneg_right (hs.mono s i) hs.pos.le).trans (hmax i)) ?_ ?_
  · intro i hi g hg h hh he
    refine (dom_pinned hs s hσ i hi g hg h hh he).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith [div_nonneg (hs.nonneg s i) hs.pos.le])) (E_nonneg _ _ hg)) (E_nonneg _ _ hh)
  · intro α ρ ha hr
    refine tilt_pinned hs hq hσ ha fun i hi => ?_
    have hp := hs.pos
    rw [show degree G B s i / (S+degree G B s i) =
      degree G B s i / S / (1+degree G B s i/S) by field_simp]
    exact hr i hi
end Rising.Soft
end
end


/-! ## ShiftVariance -/
section
/-! # Testing a variance inequality on one summand -/
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}

def V (μ : Mass X) (T : Finset X) (F : X → ℝ) :=
  E μ T (fun x => F x ^ 2) - E μ T F ^ 2

lemma shift (hT : T.Nonempty) (μ : Mass X) (F : X → ℝ) (c : ℝ) :
    V μ T (fun x => F x - c) = V μ T F := by
  have h (x) : (F x - c)^2 = F x ^ 2 - (2*c) * F x + c ^ 2 := by ring
  unfold V
  simp_rw [h]
  rw [E_add,E_sub,E_smul,E_const _ _ hT,E_sub,E_const _ _ hT]
  ring

lemma split_test (μ : Mass X) (ht : T.Nonempty) (F D : X → ℝ) (v k : ℝ) :
    E μ T (fun x => (F x + v) ^ 2 - (D x + k * v ^ 2)) =
      V μ T F - E μ T D + (E μ T F + v) ^ 2 - k * v ^ 2 := by
  have h (x) : (F x + v)^2 = F x^2 + (2*v) * F x + v ^ 2 := by ring
  simp_rw [h]
  rw [E_sub,E_add,E_add,E_smul,E_add,E_const _ _ ht,E_const _ _ ht]
  unfold V
  ring

lemma scalar {k a r w h v q : ℝ} (hk : 1 < k) (ha : 0 < a)
    (hr : 0 < r) (hb : r ≤ 1 - ((k-1)/k)/a) (hw : a ≤ w) (hw1 : w ≤ 1) (hq : q ≤ 0) :
    w * (q + (h+v)^2 - (1/r)*v^2) ≤
      a * (q + (h+h/(k-1))^2 - k*(h/(k-1))^2) := by
  have hp : 0 < k := by linarith
  have hx := sub_pos.mpr hk
  have hs : 0 < 1-r := lt_of_lt_of_le (by positivity : 0 < ((k-1)/k)/a) (by linarith)
  have h1 : (h+v)^2 - (1/r)*v^2 ≤ (1/(1-r))*h^2 := by
    have he : (1/(1-r))*h^2 - ((h+v)^2 - (1/r)*v^2) =
        (r*h - (1-r)*v)^2/(r*(1-r)) := by field_simp; ring
    exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ (r*h - (1-r)*v)^2/(r*(1-r))))
  have h2 : 1/(1-r) ≤ a*k/(k-1) := by
    have h := (div_le_iff₀ ha).mp (show (k-1)/k/a ≤ 1-r by linarith)
    rw [div_le_iff₀ hp] at h
    rw [div_le_div_iff₀ hs hx]
    linarith only [h]
  have h3 := (mul_le_mul_of_nonneg_left h1 (ha.le.trans hw)).trans
    ((mul_le_of_le_one_left (by positivity) hw1).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg h)))
  have he : a*k/(k-1) * h^2 = a*((h+h/(k-1))^2 - k*(h/(k-1))^2) := by field_simp; ring
  rw [he] at h3
  linarith only [h3,mul_le_mul_of_nonpos_right hw hq]
end Rising.Shift
end
end


/-! ## ShiftMean -/
section
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}

def change (μ : Mass X) (W : X → ℝ) (hw : ∀ x, 0 < W x) : Mass X :=
  ⟨fun x => μ.w x * W x,fun x => mul_pos (μ.pos x) (hw x)⟩

lemma change_le (μ : Mass X) (T : Finset X) (hw : ∀ x, 0 < W x)
    (h : E μ T (fun x => W x * (F x - G x)) ≤ 0) :
    E (change μ W hw) T F ≤ E (change μ W hw) T G := by
  change (∑ x ∈ T, μ.w x * (W x * (F x - G x))) / Z μ T ≤ 0 at h
  rcases T.eq_empty_or_nonempty with ht|ht
  · simp [ht,E]
  rw [div_le_iff₀ (Z_pos _ _ ht),zero_mul] at h
  simp only [← mul_assoc,mul_sub,sum_sub_distrib,sub_nonpos] at h
  exact div_le_div_of_nonneg_right h (Z_nn _ _)

variable [DecidableEq Y]

lemma shift_aux (μ : Mass X) (T : Finset X) (A : X → Y) (F D : X → ℝ)
    (u : Y → ℝ) {k a r : ℝ} (hk : 1 < k) (ha : 0 < a) (hr : 0 < r)
    (hb : r ≤ 1 - ((k-1)/k)/a) (hw : ∀ x ∈ T, a ≤ W x ∧ W x ≤ 1)
    (hfix : ∀ x y, A x = A y → W x = W y)
    (hvar : ∀ x ∈ T, let U := T.filter (fun y => A y = A x); V μ U F ≤ E μ U D) :
    let v := fun x => given μ T A F x / (k-1)
    E μ T (fun x => W x * ((F x + u (A x))^2 - (D x + (1/r) * u (A x)^2))) ≤
      a * E μ T (fun x => (F x + v x)^2 - (D x + k * v x^2)) := by
  intro v
  let b := fun y => E μ (T.filter (fun z => A z = y)) F / (k-1)
  change _ ≤ a * E μ T (fun x => (F x + b (A x))^2 - (D x + k * b (A x)^2))
  rw [← E_given μ T A, ← E_given μ T A (fun x => (F x + b (A x))^2 - (D x + k * b (A x)^2)),
    ← E_smul]
  refine E_mono _ _ fun x hx => ?_
  let U := T.filter (fun y => A y = A x)
  have hU : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  unfold given
  calc
    _ = W x * E μ U (fun y => (F y + u (A x))^2 - (D y + (1/r) * u (A x)^2)) := by
      rw [← E_smul]
      refine E_congr _ _ fun y hy => ?_
      rw [hfix y x (mem_filter.mp hy).2, (mem_filter.mp hy).2]
    _ ≤ a * E μ U (fun y => (F y + b (A x))^2 - (D y + k * b (A x)^2)) := by
      rw [split_test _ hU,split_test _ hU]
      exact scalar hk ha hr hb (hw x hx).1 (hw x hx).2 (sub_nonpos.mpr (hvar x hx))
    _ = _ := by
      refine congrArg (a * ·) (E_congr _ _ fun y hy => ?_)
      rw [(mem_filter.mp hy).2]

end Rising.Shift
end
end


/-! ## ChangeOne -/
section
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}

variable [DecidableEq Y]

theorem one (μ : Mass X) (hT : T.Nonempty) (A : X → Y) (G D : X → ℝ)
    (u : Y → ℝ) {k a r : ℝ} (hk : 1 < k) (ha : 0 < a) (hr : 0 < r)
    (hb : r ≤ 1 - ((k-1)/k)/a) (hp : ∀ x, 0 < W x) (hw : ∀ x ∈ T, a ≤ W x ∧ W x ≤ 1)
    (hfix : ∀ x y, A x = A y → W x = W y)
    (hvar : ∀ x ∈ T, let U := T.filter (fun y => A y = A x); V μ U G ≤ E μ U D)
    (hdiag : ∀ v : Y → ℝ, V μ T (fun x => G x + v (A x)) ≤
       E μ T (fun x => D x + k * v (A x)^2)) :
    V (change μ W hp) T (fun x => G x + u (A x)) ≤
       E (change μ W hp) T (fun x => D x + (1/r) * u (A x)^2) := by
  let F := fun x => G x - E μ T G
  have hf : E μ T F = 0 := by unfold F; rw [E_sub,E_const _ _ hT,sub_self]
  have hx (x : X) (hx : x ∈ T) :
      let U := T.filter (fun y => A y = A x); V μ U F ≤ E μ U D := by
    dsimp only
    rw [show V μ (T.filter (fun y => A y = A x)) F = _ from
      shift (T := T.filter (fun y => A y = A x)) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ μ G (E μ T G)]
    exact hvar x hx
  let b := fun y => E μ (T.filter (fun z => A z = y)) F / (k-1)
  have hb0 : E μ T (fun x => b (A x)) = 0 := by
    change E μ T (fun x => given μ T A F x * (k-1)⁻¹) = 0
    rw [E_mul,E_given,hf,zero_mul]
  have hs (v : Y → ℝ) (ν : Mass X) :
      V ν T (fun x => F x + v (A x)) = V ν T (fun x => G x + v (A x)) := by
    unfold F
    simp_rw [show ∀ x, G x - E μ T G + v (A x) = G x + v (A x) - E μ T G from
      fun x => by ring]
    exact shift hT _ _ _
  have hm := hdiag b
  rw [← hs,V,E_add,hf,hb0,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hm
  rw [← hs,V]
  refine (sub_le_self _ (sq_nonneg _)).trans (change_le μ T hp ?_)
  refine (shift_aux μ T A F D u hk ha hr hb hw hfix hx).trans (mul_nonpos_of_nonneg_of_nonpos ha.le ?_)
  rw [E_sub]
  exact sub_nonpos.mpr hm

end Rising.Shift
end
end


/-! ## Diagonal -/
section
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}
variable {I : Type} [DecidableEq I] {A : I → X → ℕ} {s b : Finset I}
  {k α ρ : I → ℝ} {i : I}

def Diag (μ : Mass X) (T : Finset X) (A : I → X → ℕ) (s : Finset I) (k : I → ℝ) :=
  ∀ u : I → ℕ → ℝ, V μ T (fun x => ∑ j ∈ s, u j (A j x)) ≤
    E μ T (fun x => ∑ j ∈ s, k j * (u j (A j x))^2)

def restrict (T : Finset X) (A : I → X → ℕ) (b : Finset I) (x : X) :=
  T.filter fun y => ∀ j ∈ b, A j y = A j x

def Hereditary (μ : Mass X) (T : Finset X) (A : I → X → ℕ) (s : Finset I) (k : I → ℝ) :=
  ∀ b ⊆ s, ∀ x ∈ T, Diag μ (restrict T A b x) A s k

lemma insert_restriction {y x : X} (hy : y ∈ restrict T A b x) :
    (restrict T A b x).filter (fun z => A i z = A i y) = restrict T A (insert i b) y := by
  ext z
  simp only [restrict,mem_filter,forall_mem_insert]
  obtain ⟨_,he⟩ := mem_filter.mp hy
  exact ⟨fun h => ⟨h.1.1,h.2,fun j hj => (h.1.2 j hj).trans (he j hj).symm⟩,
    fun h => ⟨⟨h.1,fun j hj => (h.2.2 j hj).trans (he j hj)⟩,h.2.1⟩⟩

lemma Diag.single (h : Diag μ T A s k) (hi : i ∈ s) (u : I → ℕ → ℝ) (v : ℕ → ℝ) :
    V μ T (fun x => (∑ j ∈ s.erase i, u j (A j x)) + v (A i x)) ≤
      E μ T (fun x => (∑ j ∈ s.erase i, k j * (u j (A j x))^2) + k i * (v (A i x))^2) := by
  have hsum (x) : (∑ j ∈ s, update u i v j (A j x)) =
      (∑ j ∈ s.erase i, u j (A j x)) + v (A i x) := by
    rw [← sum_erase_add _ _ hi,update_self]
    exact congrArg (· + v (A i x)) (sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  have hsq (x) : (∑ j ∈ s, k j * (update u i v j (A j x))^2) =
      (∑ j ∈ s.erase i, k j * (u j (A j x))^2) + k i * (v (A i x))^2 := by
    rw [← sum_erase_add _ _ hi,update_self]
    exact congrArg (· + k i * (v (A i x))^2) (sum_congr rfl
      fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  simpa only [hsum,hsq] using h (update u i v)

end Rising.Shift
end
end


/-! ## ShiftStep -/
section
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}
variable {I : Type} [DecidableEq I] {A : I → X → ℕ} {s b : Finset I}
  {k α ρ : I → ℝ} {i : I}

lemma Hereditary.step (h : Hereditary μ T A s k) (hi : i ∈ s)
    {a r : ℝ} (hk : 1 < k i) (ha : 0 < a) (hr : 0 < r)
    (hb : r ≤ 1 - ((k i-1)/k i)/a) (hp : ∀ x, 0 < W x) (hw : ∀ x ∈ T, a ≤ W x ∧ W x ≤ 1)
    (hfix : ∀ x y, A i x = A i y → W x = W y) :
    Hereditary (change μ W hp) T A s (update k i (1/r)) := by
  intro b hb' x hx u
  let U := restrict T A b x
  have hn : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩
  let G := fun y => ∑ j ∈ s.erase i, u j (A j y)
  let D := fun y => ∑ j ∈ s.erase i, k j * (u j (A j y))^2
  have hd (y : X) (hy : y ∈ U) : V μ (U.filter (fun z => A i z = A i y)) G ≤
      E μ (U.filter (fun z => A i z = A i y)) D := by
    rw [insert_restriction hy]
    have h₀ := (h _ (insert_subset_iff.mpr ⟨hi,hb'⟩) y (mem_filter.mp hy).1).single hi u (fun _ => 0)
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using h₀
  have hsum (y) : (∑ j ∈ s, update k i (1/r) j * (u j (A j y))^2) =
      D y + (1/r) * (u i (A i y))^2 := by
    rw [← sum_erase_add _ _ hi,update_self]
    exact congrArg (· + (1/r) * (u i (A i y))^2) (sum_congr rfl
      fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  simp_rw [hsum,← sum_erase_add s (fun j => u j (A j _)) hi]
  exact one μ hn (A i) G D (u i) hk ha hr hb hp
    (fun y hy => hw y (mem_filter.mp hy).1) hfix hd ((h _ hb' x hx).single hi u)

def tilted (μ : Mass X) (A : I → X → ℕ) (b : Finset I) (w : I → ℕ → ℝ)
    (hp : ∀ i j, 0 < w i j) : Mass X :=
  ⟨fun x => μ.w x * ∏ i ∈ b, w i (A i x),
    fun x => mul_pos (μ.pos x) (prod_pos fun i _ => hp i _)⟩

lemma mass_ext {μ ν : Mass X} (he : ∀ x, μ.w x = ν.w x) : μ = ν := by
  cases μ; cases ν
  simp only [Mass.mk.injEq]
  exact funext he


theorem Hereditary.tilt (h : Hereditary μ T A s k)
    (hk : ∀ i ∈ s, 1 < k i) (ha : ∀ i ∈ s, 0 < α i)
    (hr : ∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1 - ((k i-1)/k i)/α i)
    {w : I → ℕ → ℝ} (hp : ∀ i j, 0 < w i j)
    (hw : ∀ i ∈ s, ∀ x ∈ T, α i ≤ w i (A i x) ∧ w i (A i x) ≤ 1)
    (b : Finset I) (hb : b ⊆ s) :
    Hereditary (tilted μ A b w hp) T A s (fun i => if i ∈ b then 1/ρ i else k i) := by
  induction b using Finset.induction_on with
  | empty =>
    have he : tilted μ A ∅ w hp = μ := mass_ext fun x => by simp [tilted]
    simpa only [he,notMem_empty,if_false] using h
  | @insert i b hi ih =>
    obtain ⟨his,hbs⟩ := insert_subset_iff.mp hb
    let v := fun j => if j ∈ b then 1/ρ j else k j
    have hvi : v i = k i := if_neg hi
    have h' : Hereditary (tilted μ A b w hp) T A s v := ih hbs
    have hu : update v i (1/ρ i) = (fun j => if j ∈ insert i b then 1/ρ j else k j) := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [v,hj,update_of_ne]
    have he : tilted μ A (insert i b) w hp =
        change (tilted μ A b w hp) (fun x => w i (A i x)) (fun _ => hp _ _) :=
      mass_ext fun x => by simp only [tilted,change,prod_insert hi]; ring
    rw [he,← hu]
    exact h'.step his (hvi.symm ▸ hk i his) (ha i his) (hr i his).1
      (by rw [hvi]; exact (hr i his).2) _ (hw i his) (fun _ _ e => congrArg _ e)
end Rising.Shift
end
end


/-! ## TiltProduct -/
section
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}
variable {I : Type} [DecidableEq I] {A : I → X → ℕ} {s b : Finset I}
  {k α ρ : I → ℝ} {i : I}

lemma as_sums (hT : T.Nonempty) (h : V μ T F ≤ E μ T D) :
    (∑ x ∈ T, μ.w x * F x ^ 2) * (∑ x ∈ T, μ.w x) -
    (∑ x ∈ T, μ.w x * F x) ^ 2 ≤ (∑ x ∈ T, μ.w x * D x) * (∑ x ∈ T, μ.w x) := by
  have hz := Z_pos μ T hT
  unfold V E at h
  field_simp at h
  rw [mul_comm (Z μ T)] at h
  exact h

lemma tilt_product (hT : T.Nonempty) (h : Hereditary μ T A s k)
    (hk : ∀ i ∈ s, 1 < k i) (ha : ∀ i ∈ s, 0 < α i)
    (hr : ∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1 - ((k i-1)/k i)/α i)
    {w : I → ℕ → ℝ} (hw : ∀ i ∈ s, ∀ x ∈ T, α i ≤ w i (A i x) ∧ w i (A i x) ≤ 1)
    (u : I → ℕ → ℝ) :
    let g := fun x => ∑ i ∈ s, u i (A i x)
    let W := fun x => μ.w x * ∏ i ∈ s, w i (A i x)
    (∑ x ∈ T, W x * g x ^ 2) * (∑ x ∈ T, W x) - (∑ x ∈ T, W x * g x)^2 ≤
      (∑ x ∈ T, W x * ∑ i ∈ s, u i (A i x)^2 / ρ i) * (∑ x ∈ T, W x) := by
  intro g W
  let v := fun i c => if 0 < w i c then w i c else 1
  have hp (i c) : 0 < v i c := by unfold v; split <;> first | assumption | exact zero_lt_one
  have he (i) (hi : i ∈ s) (x) (hx : x ∈ T) : v i (A i x) = w i (A i x) :=
    if_pos ((ha i hi).trans_le (hw i hi x hx).1)
  have hv := h.tilt hk ha hr hp (fun i hi x hx => he i hi x hx ▸ hw i hi x hx) s Subset.rfl
  let ν := tilted μ A s v hp
  have hdiag : Diag ν T A s (fun i => if i ∈ s then 1/ρ i else k i) := by
    obtain ⟨x,hx⟩ := hT
    simpa [restrict] using hv ∅ (empty_subset _) x hx
  have hd (x : X) : (∑ i ∈ s, (if i ∈ s then 1/ρ i else k i) * u i (A i x)^2) =
      ∑ i ∈ s, u i (A i x)^2 / ρ i :=
    sum_congr rfl fun i hi => by rw [if_pos hi]; ring
  have hw' (x) (hx : x ∈ T) : ν.w x = W x :=
    congrArg (μ.w x * ·) (prod_congr rfl fun i hi => he i hi x hx)
  have hh := as_sums hT (hdiag u)
  simp_rw [hd] at hh
  have heq (f : X → ℝ) : (∑ x ∈ T, ν.w x * f x) = ∑ x ∈ T, W x * f x :=
    sum_congr rfl fun x hx => by rw [hw' x hx]
  rw [heq,heq,heq,sum_congr rfl hw'] at hh
  exact hh
end Rising.Shift
end
end


/-! ## PushMeasure -/
section
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}
variable {I : Type} [DecidableEq I] {A : I → X → ℕ} {s b : Finset I}
  {k α ρ : I → ℝ} {i : I}
variable [DecidableEq (I → ℕ)] {φ : X → I → ℕ} {ν : Mass (I → ℕ)}

structure Transport (μ : Mass X) (T : Finset X) (φ : X → I → ℕ) (ν : Mass (I → ℕ)) : Prop where
  inj : Set.InjOn φ (T : Set X)
  wt : ∀ x ∈ T, ν.w (φ x) = μ.w x

omit [DecidableEq I] [DecidableEq (I → ℕ)] in
lemma transport_exists (μ : Mass X) (hT : T.Nonempty) (hin : Set.InjOn φ (T : Set X)) :
    ∃ ν, Transport μ T φ ν := by
  let _ : Nonempty X := ⟨hT.choose⟩
  let ψ := invFunOn φ (T : Set X)
  refine ⟨⟨fun x => μ.w (ψ x),fun _ => μ.pos _⟩,hin,fun x hx => ?_⟩
  exact congrArg μ.w (hin.leftInvOn_invFunOn hx)

variable {U : Finset X}

omit [DecidableEq I] [DecidableEq (I → ℕ)] in
lemma Transport.sub (h : Transport μ T φ ν) (hu : U ⊆ T) : Transport μ U φ ν :=
  ⟨h.inj.mono hu,fun _ hx => h.wt _ (hu hx)⟩

omit [DecidableEq I] in
lemma Transport.mean (h : Transport μ T φ ν) {g : (I → ℕ) → ℝ}
    (hg : ∀ x ∈ T, g (φ x) = F x) :
    E ν (T.image φ) g = E μ T F := by
  unfold E Z
  rw [sum_image h.inj, sum_image h.inj, sum_congr rfl h.wt]
  exact congrArg (· / ∑ x ∈ T, μ.w x) (sum_congr rfl fun x hx => by rw [h.wt x hx,hg x hx])

omit [DecidableEq I] in
lemma Transport.entropy (h : Transport μ T φ ν) {g : (I → ℕ) → ℝ}
    (hg : ∀ x ∈ T, g (φ x) = F x) :
    ent ν (T.image φ) g = ent μ T F := by
  rw [ent,ent,h.mean hg,h.mean (g := fun x => Optimal.phi (g x))
    (F := fun x => Optimal.phi (F x)) (fun x hx => by rw [hg x hx])]

omit [DecidableEq I] in
lemma Transport.cond (h : Transport μ T φ ν) {g : (I → ℕ) → ℝ}
    (hg : ∀ x ∈ T, g (φ x) = F x) (i : I) (x : X) :
    given ν (T.image φ) (fun z => z i) g (φ x) = given μ T (fun z => φ z i) F x := by
  unfold given
  have he : (T.image φ).filter (fun y => y i = φ x i) =
      (T.filter (fun z => φ z i = φ x i)).image φ := by
    ext y
    simp only [mem_filter,mem_image]
    exact ⟨fun ⟨⟨z,hz,e⟩,hh⟩ => ⟨z,⟨hz,e.symm ▸ hh⟩,e⟩,fun ⟨z,⟨hz,hh⟩,e⟩ =>
      ⟨⟨z,hz,e⟩,e ▸ hh⟩⟩
  rw [he]
  exact (h.sub (filter_subset _ _)).mean fun z hz => hg z (mem_filter.mp hz).1

end Rising.Shift
end
end


/-! ## PushTilt -/
section
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}
variable {I : Type} [DecidableEq I] {A : I → X → ℕ} {s b : Finset I}
  {k α ρ : I → ℝ} {i : I}
variable [DecidableEq (I → ℕ)] {φ : X → I → ℕ} {ν : Mass (I → ℕ)}

def Control (μ : Mass X) (T : Finset X) (A : I → X → ℕ) (s : Finset I) (d : I → ℝ) :=
  ∀ i ∈ s, ∀ g : ℕ → ℝ, (∀ x ∈ T, 0 ≤ g (A i x)) →
    ∀ h : X → ℝ, (∀ x ∈ T, 0 ≤ h x) →
      (∀ x ∈ T, ∀ y ∈ T, (∀ j, j ≠ i → A j x = A j y) → h x = h y) →
      E μ T (fun x => g (A i x) * h x) ≤ Real.exp (3*d i) * E μ T (fun x => g (A i x)) * E μ T h

def Fractional (μ : Mass X) (T : Finset X) (A : I → X → ℕ) (s : Finset I) (r : I → ℝ) :=
  ∀ f, (∀ x ∈ T, 0 ≤ f x) →
    ∑ i ∈ s, r i * ent μ T (given μ T (A i) f) ≤ ent μ T f

omit [DecidableEq I] in
lemma Transport.control (h : Transport μ T φ ν) {d : I → ℝ}
    (hc : Control μ T (fun i x => φ x i) s d) :
    Dom ν (T.image φ) s (fun i => Real.exp (3*d i)) := by
  intro i hi g hg f hf hh
  rw [h.mean (F := fun x => g (φ x i) * f (φ x)) (fun _ _ => rfl),
    h.mean (F := fun x => g (φ x i)) (fun _ _ => rfl),
    h.mean (F := fun x => f (φ x)) (fun _ _ => rfl)]
  exact hc i hi g (fun _ hx => hg _ (mem_image_of_mem φ hx)) (fun x => f (φ x))
    (fun _ hx => hf _ (mem_image_of_mem φ hx))
    (fun _ hx _ hy => hh _ (mem_image_of_mem φ hx) _ (mem_image_of_mem φ hy))

omit [DecidableEq I] in
lemma Transport.back (h : Transport μ T φ ν) (hT : T.Nonempty)
    (he : EI ν (T.image φ) s ρ) :
    Fractional μ T (fun i x => φ x i) s ρ := by
  intro f hf
  let _ : Nonempty X := ⟨hT.choose⟩
  let g := fun y => f (invFunOn φ (T : Set X) y)
  have hg (x) (hx : x ∈ T) : g (φ x) = f x := congrArg f (h.inj.leftInvOn_invFunOn hx)
  have hp (y) (hy : y ∈ T.image φ) : 0 ≤ g y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hf x hx).trans_eq (hg x hx).symm
  have hp' := he g hp
  rw [h.entropy hg] at hp'
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => congrArg (ρ i * ·) ?_)) hp'
  exact (h.entropy (fun x _ => h.cond hg i x)).symm

lemma Transport.tilt (h : Transport μ T φ ν) (hT : T.Nonempty)
    (hd : Hereditary μ T (fun i x => φ x i) s k)
    (hk : ∀ i ∈ s, 1 < k i) (ha : ∀ i ∈ s, 0 < α i)
    (hr : ∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1 - ((k i-1)/k i)/α i) :
    TiltSI ν (T.image φ) s α ρ := by
  intro w hw u
  have hm := tilt_product hT hd hk ha hr
    (w := w) (fun i hi x hx => hw i hi _ (mem_image_of_mem φ hx)) u
  have hs (f : (I → ℕ) → ℝ) :
      (∑ x ∈ T.image φ, ν.w x * f x) = ∑ x ∈ T, μ.w x * f (φ x) := by
    rw [sum_image h.inj]
    exact sum_congr rfl fun x hx => by rw [h.wt x hx]
  simp only [mul_assoc,hs]
  simpa only [mul_assoc,Optimal.wt] using hm
end Rising.Shift
end
end


/-! ## ShiftTheorem -/
section
/-! # Weighted variance and conditional domination imply entropy projection -/
open Topology Filter
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}
variable {I : Type} [DecidableEq I] {A : I → X → ℕ} {s b : Finset I}
  {k α ρ : I → ℝ} {i : I}

theorem projection {κ : ℝ} {d : I → ℝ}
    (hT : T.Nonempty) (hin : Set.InjOn (fun x i => A i x) (T : Set X))
    (hk : 0 < κ) (hk1 : κ < 1)
    (hx : ∀ i ∈ s, 0 ≤ d i) (hb : ∀ i ∈ s, d i ≤ 1/κ-2)
    (hc : Control μ T A s d) (hd : Hereditary μ T A s (fun i => 1+d i)) :
    Fractional μ T A s (fun i => Soft.rate κ (d i)) := by
  classical
  intro f hf
  let F := fun t : ℝ => ∑ i ∈ s, Soft.rate κ (d i + t) * ent μ T (given μ T (A i) f)
  have hcont : Continuous F := by unfold F Soft.rate; fun_prop
  suffices F 0 ≤ ent μ T f by simpa [F] using this
  apply le_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with z hz hz'
  change 0 < z at hz
  change z < 1 at hz'
  let k := fun i => 1+(d i+z)
  have h₀ (i) (hi : i ∈ s) : 1 < k i := by unfold k; linarith [hx i hi]
  have hm : Hereditary μ T A s k := by
    intro b hb' x hxx u
    refine (hd b hb' x hxx u).trans (E_mono _ _ fun y _ => sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold k
    linarith
  have hp : Control μ T A s (fun i => d i + z) := by
    intro i hi g hg b hb' hfix
    refine (hc i hi g hg b hb' hfix).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) (E_nonneg _ _ hg)) (E_nonneg _ _ hb')
  obtain ⟨ν,h⟩ := transport_exists μ hT hin
  refine h.back hT (Soft.rates hk hk1 (hT.image _) (fun i hi => (hx i hi).trans
    (le_add_of_nonneg_right hz.le)) (fun i hi => by linarith [hb i hi]) (h.control hp) ?_) f hf
  intro α ρ ha hr
  refine h.tilt hT hm h₀ (fun i hi => (ha i hi).1) (fun i hi => ?_)
  simpa [k] using hr i hi
end Rising.Shift
end
end


/-! ## Oscillation -/
section
/-! # Oscillations on the cubes of active trees -/
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Optimal.Field
noncomputable section
namespace Rising.Lip
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {A : V → Finset ℕ} {w l : V → ℝ}
  {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)} {D : Finset V}
  {f : (V → ℕ) → ℝ}

def Bounded (A : V → Finset ℕ) (f : (V → ℕ) → ℝ) (l : V → ℝ) :=
  ∀ x ∈ Fintype.piFinset A, ∀ y ∈ Fintype.piFinset A,
    ∀ D : Finset V, (∀ i, i ∉ D → x i = y i) → |f x - f y| ≤ ∑ i ∈ D, l i

lemma diff_hat (f : (V → ℕ) → ℝ) (hD : D ∈ trees G A x a b) (hS : S ⊆ trees G A x a b)
    (hi : D ∈ S) :
    hat G A (fun y => f y - f (flip y a b {D})) x a b S = 2 * hat G A f x a b S := by
  have hd : ({D} : Finset _) ⊆ trees G A x a b := singleton_subset_iff.mpr hD
  have hc : chi S {D} = -1 := by
    rw [chi,inter_eq_right.mpr (singleton_subset_iff.mpr hi)]
    simp
  have he :
      hat G A (fun y => f (flip y a b {D})) x a b S = hat G A f (flip x a b {D}) a b S := by
    rw [hat,hat,trees_flip hd]
    congr 1
    refine sum_congr rfl fun T hT => ?_
    rw [flip_flip (mem_powerset.mp hT) hd,flip_flip hd (mem_powerset.mp hT),symmDiff_comm]
  rw [hat_flip f hd hS,hc] at he
  have hsub : hat G A (fun y => f y - f (flip y a b {D})) x a b S =
      hat G A f x a b S - hat G A (fun y => f (flip y a b {D})) x a b S := by
    simp only [hat,mul_sub,sum_sub_distrib,sub_div]
  rw [hsub,he]
  ring

lemma diff_bound (hf : Bounded A f l) (hx : x ∈ Ω G A) (hD : D ∈ trees G A x a b) :
    4 * (∑ S ∈ (trees G A x a b).powerset, if D ∈ S then
      hat G A f x a b S * hat G A f x a b S else 0) ≤ (∑ i ∈ D, l i)^2 := by
  let K := trees G A x a b
  let g := fun y => f y - f (flip y a b {D})
  have h (T) (hT : T ∈ K.powerset) :
      g (flip x a b T) * g (flip x a b T) ≤ (∑ i ∈ D, l i)^2 := by
    have hy := flip_mem hx (mem_powerset.mp hT)
    have hd : ({D} : Finset _) ⊆ trees G A (flip x a b T) a b := by
      rw [trees_flip (mem_powerset.mp hT)]
      exact singleton_subset_iff.mpr hD
    have hz := flip_mem hy hd
    have hle := hf _ (Fintype.mem_piFinset.mpr (mem_Ω_iff'.mp hy).1)
      _ (Fintype.mem_piFinset.mpr (mem_Ω_iff'.mp hz).1) D (fun i hi =>
        (flip_apply_of_forall (by simpa using hi) _).symm)
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hm := sum_le_sum h
  rw [cube_parseval,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hm
  refine le_trans ?_ (le_of_mul_le_mul_left hm (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  split_ifs with hi
  · unfold g
    rw [diff_hat f hD (mem_powerset.mp hS) hi]
    exact le_of_eq (by ring)
  · rw [mul_zero]
    exact mul_self_nonneg _
end Rising.Lip
end
end


/-! ## CubeOscillation -/
section
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Optimal.Field
noncomputable section
namespace Rising.Lip
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {A : V → Finset ℕ} {w l : V → ℝ}
  {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)} {D : Finset V}
  {f : (V → ℕ) → ℝ}

lemma cube (hw : ∀ i, 0 < w i) (hf : Bounded A f l) (hx : x ∈ Ω G A) (a b : ℕ) :
    4 * (∑ S ∈ (trees G A x a b).powerset,
        hat G A f x a b S * hat G A f x a b S / mmin w S) ≤
      ∑ i, if ∃ D ∈ trees G A x a b, i ∈ D then l i ^ 2 / w i else 0 := by
  let K := trees G A x a b
  let F := fun S => hat G A f x a b S * hat G A f x a b S
  let c (i : V) := l i ^ 2 / w i
  have hle (S) (hS : S ∈ K.powerset) : F S / mmin w S ≤
      ∑ D ∈ K, (if D ∈ S then F S else 0) / mass w D := by
    have hn (D : Finset V) (hD : D ∈ K) :
        0 ≤ (if D ∈ S then F S else 0) / mass w D := by
      apply div_nonneg _ (mass_pos hw (active_of_mem hD).ne).le
      split
      · exact mul_self_nonneg _
      · exact le_rfl
    rcases S.eq_empty_or_nonempty with rfl | hs
    · rw [mmin_empty,div_zero]
      exact sum_nonneg hn
    obtain ⟨D,hD⟩ := exists_wins w hs
    rw [mmin_eq_of_wins hD]
    exact le_trans (le_of_eq (by rw [if_pos hD.1]))
      (single_le_sum hn (mem_powerset.mp hS hD.1))
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hle) (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [sum_comm,mul_sum]
  have ht (D) (hD : D ∈ K) :
      4 * (∑ S ∈ K.powerset, (if D ∈ S then F S else 0) / mass w D) ≤
      ∑ i ∈ D, c i := by
    rw [← sum_div,← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (diff_bound hf hx hD) (mass_pos hw (active_of_mem hD).ne).le).trans ?_
    exact sq_sum_div_le_sum_sq_div D l (g := w) (fun i _ => hw i)
  refine (sum_le_sum ht).trans_eq ?_
  have hd : Set.PairwiseDisjoint (K : Set (Finset V)) id :=
    fun _ hD _ hE hne => trees_disjoint hD hE hne
  calc
    _ = ∑ i ∈ K.biUnion id, c i := (sum_biUnion hd).symm
    _ = _ := by
      have he : K.biUnion id = univ.filter (fun i => ∃ D ∈ K, i ∈ D) := by ext; simp
      rw [he, sum_filter]

/-- A site's contribution is supported on its own list. -/
theorem sum_pairs_active (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (i : V) (d : ℕ → ℕ → ℝ) :
    (∑ p ∈ pairs A, ((active G A i p.1 p.2).card : ℝ) * d p.1 p.2) =
      ∑ a ∈ A i, ∑ b ∈ A i, if a < b then ((active G A i a b).card : ℝ) * d a b else 0 := by
  let S := (A i ×ˢ A i).filter (fun p => p.1 < p.2)
  have hs : S ⊆ pairs A := by
    intro p hp
    obtain ⟨hp', hlt⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, ha⟩,
      mem_biUnion.mpr ⟨i, mem_univ _, hb⟩⟩, hlt⟩
  have hz (p : ℕ × ℕ) (hp : p ∈ pairs A) (hn : p ∉ S) :
      ((active G A i p.1 p.2).card : ℝ) * d p.1 p.2 = 0 := by
    have he : active G A i p.1 p.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hn ?_
      obtain ⟨D, hD, hi⟩ := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_product.mpr (((mem_trees_spec hD).2 i hi).2),
        (mem_filter.mp hp).2⟩
    simp [he]
  rw [← sum_subset hs hz]
  unfold S
  rw [sum_filter, sum_product]


end Rising.Lip
end
end


/-! ## LipEnergy -/
section
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Optimal.Field
noncomputable section
namespace Rising.Lip
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {A : V → Finset ℕ} {w l : V → ℝ}
  {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)} {D : Finset V}
  {f : (V → ℕ) → ℝ}

theorem gen_lip (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (hw : ∀ i, 0 < w i) (hf : Bounded A f l) :
    4 * (∑ x ∈ Ω G A, f x * gen G A w f x) ≤
      ∑ i, ∑ a ∈ A i, ∑ b ∈ A i, if a < b then
        ((active G A i a b).card : ℝ) * l i ^ 2 / w i else 0 := by
  have hp (p : ℕ × ℕ) :
      4 * (∑ x ∈ Ω G A, ∑ S ∈ (trees G A x p.1 p.2).powerset,
        hat G A f x p.1 p.2 S * hat G A f x p.1 p.2 S / mmin w S) ≤
        ∑ i, ((active G A i p.1 p.2).card : ℝ) * (l i ^ 2 / w i) := by
    rw [mul_sum]
    refine (sum_le_sum (fun x (hx : x ∈ Ω G A) =>
      cube hw hf hx p.1 p.2)).trans_eq ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [sum_mul_gen_eq w f f, mul_sum]
  refine (sum_le_sum fun p (_ : p ∈ pairs A) => hp p).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_pairs_active G A i (fun _ _ => l i ^ 2 / w i)]
  simp [mul_div_assoc]

theorem dirichlet_lip (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ)
    (A : V → Finset ℕ) (p : ℕ) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (hf : Bounded A f l) :
    4 * dirichlet G β 0 A p w f ≤
      ∑ i, ∑ a ∈ A i, ∑ b ∈ A i, if a < b then
        activity G β A i a b * l i ^ 2 / w i else 0 := by
  have hinst (F : Finset (Sym2 V) × Finset V) :
      4 * (prior G β 0 F *
        ∑ x ∈ inst A p F, f x * gen (hard F.1) (flagList A p F.2) w f x) ≤
        prior G β 0 F * (∑ i, ∑ a ∈ A i, ∑ b ∈ A i, if a < b then
          ((active (hard F.1) A i a b).card : ℝ) * l i ^ 2 / w i else 0) := by
    rcases F.2.eq_empty_or_nonempty with h | ⟨v,hv⟩
    · have he : flagList A p F.2 = A := by funext i; simp [flagList, h]
      unfold inst
      rw [he, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (gen_lip (hard F.1) A hw hf)
        (prior_nonneg G β 0 hβ (by intro i; simp) F)
    · have hz : prior G β 0 F = 0 := by
        unfold prior
        rw [prod_eq_zero (mem_univ v) (by simp [hv]), mul_zero]
      simp [hz]
  rw [dirichlet, sum_mul_avgGen, mul_sum]
  refine (sum_le_sum fun F (_ : F ∈ flags G) => hinst F).trans_eq ?_
  simp only [mul_sum]
  refine sum_comm.trans (sum_congr rfl fun i _ => ?_)
  refine sum_comm.trans (sum_congr rfl fun a _ => ?_)
  refine sum_comm.trans (sum_congr rfl fun b _ => ?_)
  by_cases h : a < b
  · simp only [if_pos h, activity, sum_mul, sum_div, mul_div_assoc, mul_assoc]
  · simp [h]

end Rising.Lip
end
end


/-! ## LipProjected -/
section
open Potts.Sampling
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Optimal.Field
noncomputable section
namespace Rising.Lip
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {A : V → Finset ℕ} {w l : V → ℝ}
  {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)} {D : Finset V}
  {f : (V → ℕ) → ℝ}

variable {β : Sym2 V → ℝ} {r : ℝ} {q : ℕ}

def Leaves (G : SimpleGraph V) (β : Sym2 V → ℝ) (A : V → Finset ℕ)
    (w l : V → ℝ) (r : ℝ) :=
  ∀ i, l i = 0 ∨ ∃ h : ℕ → ℝ, (∑ a ∈ A i, h a) = r*w i ∧
    (∀ a ∈ A i, 0 < h a) ∧
    (∀ a ∈ A i, ∃ v, G.Adj i v ∧ A v = {a} ∧ β s(i,v) = h a)

lemma cost (hA : ∀ i, A i ⊆ range q) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (hl : Leaves G β A w l r) (i : V) :
    (∑ a ∈ A i, ∑ b ∈ A i, if a < b then activity G β A i a b *
      l i ^ 2 / w i else 0) ≤
      2 * (∑ x ∈ supp G β 0 A q, weight G β 0 A q x) * (r * l i ^ 2) := by
  rcases hl i with h | ⟨h, he, hh, hleaf⟩
  · simp [h]
  have hi : ∀ x ∈ supp G β 0 A q, ∀ j, x j ∈ A j := by
    rw [supp_eq_zeroEdges hA hβ]
    exact fun _ hx => (mem_Ω_iff'.mp hx).1
  have hm := marg_moment hi i (fun _ => 1) 1
  simp only [one_pow,mul_one,div_one] at hm
  rw [← hm,mul_sum,sum_mul]
  refine sum_le_sum fun a ha => ?_
  have hp : 0 ≤ marg G β A q i a :=
    sum_nonneg fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2.le
  calc
    _ ≤ ∑ b ∈ A i, 2 * (marg G β A q i a * h b) * l i ^ 2 / w i := by
      refine sum_le_sum fun b hb => ?_
      split_ifs with hab
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((activity_le hA hβ h hleaf ha hb hab).trans
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) (sq_nonneg _)) (hw i).le
      · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hp (hh b hb).le))
          (sq_nonneg _)) (hw i).le
    _ = _ := by
      rw [← sum_div,← sum_mul,← mul_sum,← mul_sum,he]
      have := hw i
      field_simp

theorem projected (hA : ∀ i, A i ⊆ range q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, w i ≤ effSpare G β A i)
    (hl : Leaves G β A w l r) (hf : Bounded A f l) :
    let T := supp G β 0 A q
    let W := weight G β 0 A q
    (∑ x ∈ T, W x * f x ^ 2) - (∑ x ∈ T, W x * f x)^2 / (∑ x ∈ T, W x) ≤
      (∑ x ∈ T, W x) * (r * ∑ i, l i ^ 2) := by
  intro T W
  refine (poincare_supp hA hβ hw (fun i => (hw i).trans_le (hs i))
    (fun i _ => hs i) f).trans ?_
  have h := (dirichlet_lip G β A q hβ hw hf).trans
    (sum_le_sum (s := univ) fun i _ => cost hA hβ hw hl i)
  rw [← mul_sum, ← mul_sum, show (4:ℝ) = 2 * 2 by norm_num, mul_assoc, mul_assoc 2] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)
end Rising.Lip
end
end


/-! ## LipFields -/
section
open Rising.Soft
open Optimal (wt)
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Optimal.Field
noncomputable section
namespace Rising.Lip
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {A : V → Finset ℕ} {w l : V → ℝ}
  {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)} {D : Finset V}
  {f : (V → ℕ) → ℝ}

theorem fields {q : ℕ} {B : Sym2 V → ℝ} {h : V → ℕ → ℝ} {r : ℝ}
    (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1)
    (hA : ∀ i, A i ⊆ range q) (hne : (Fintype.piFinset A).Nonempty)
    (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1) (hr : 0 < r)
    (hs : ∀ i, (∑ a ∈ A i, h i a)/r ≤ (∑ a ∈ A i, h i a) - totalDeg G B i)
    (hf : Bounded A f l) :
    let T := Fintype.piFinset A
    let W := fun x => (∏ e ∈ mono G x, B e) * wt univ h x
    (∑ x ∈ T, W x * f x ^ 2) - (∑ x ∈ T, W x * f x)^2 / (∑ x ∈ T, W x) ≤
      (∑ x ∈ T, W x) * (r * ∑ i, l i ^ 2) := by
  let w : LV V q → ℝ := Sum.elim (fun i => (∑ a ∈ A i, h i a)/r)
    (fun z => effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) (.inr z))
  let L : LV V q → ℝ := Sum.elim l (fun _ => 0)
  let F := fun x : LV V q → ℕ => f (fun i => x (.inl i))
  have hw : ∀ i, 0 < w i := by
    rintro (i | z)
    · obtain ⟨x, hx⟩ := hne
      exact div_pos (sum_pos (fun a ha => (hh i a ha).1)
        ⟨x i, Fintype.mem_piFinset.mp hx i⟩) hr
    · exact Soft.leafSpare_inr_pos G B q hh z
  have hs' : ∀ i, w i ≤ effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) i := by
    rintro (i | z)
    · rw [Soft.leafSpare_inl G B h hA]
      exact hs i
    · exact le_rfl
  have hl : Leaves (leafGraph G A q) (leafBeta B h q) (leafList A q) w L r := by
    rintro (i | z)
    · exact Or.inr ⟨h i, (mul_div_cancel₀ _ hr.ne').symm, fun a ha => (hh i a ha).1,
        Soft.leaf_exists B G h hA i⟩
    · exact Or.inl rfl
  have hF : Bounded (leafList A q) F L := by
    intro x hx y hy D hh
    have h (z : LV V q → ℕ) (hz : z ∈ Fintype.piFinset (leafList A q)) :
        (fun i => z (Sum.inl i)) ∈ Fintype.piFinset A :=
      Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hz (Sum.inl i)
    refine (hf _ (h x hx) _ (h y hy) D.toLeft
      (fun i hi => hh _ (fun e => hi (mem_toLeft.mpr e)))).trans_eq ?_
    simpa only [toLeft_disjSum_toRight,sum_const_zero,add_zero] using
      (sum_sumElim D.toLeft D.toRight l (fun _ => (0:ℝ))).symm
  have hc := Lip.projected (leafList_range hA) (Soft.leafBeta_bounds G hB h1 q hh) hw hs' hl hF
  dsimp only [F] at hc ⊢
  have hmass := Soft.sum_support (G := G) hB hA hh (fun _ => 1)
  simp only [mul_one] at hmass
  have hsum : (∑ i, L i ^ 2) = ∑ i, l i ^ 2 := by
    rw [Fintype.sum_sum_type]; simp [L]
  rw [hmass, Soft.sum_support hB hA hh (fun x => f x ^ 2),Soft.sum_support hB hA hh f,hsum] at hc
  exact hc
end Rising.Lip
end
end


/-! ## Regular -/
section
open Optimal (wt)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

structure Regular (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (S r : ℝ) : Prop extends Slack G L B S where
  unit : 1 ≤ r
  scale : ∀ i, totalDeg G B i ≤ (r-1)*S

omit [DecidableEq V] in
lemma palette (L : V → Finset ℕ) : ∃ q, ∀ i, L i ⊆ range q := by
  let U := univ.biUnion L
  exact ⟨U.sup id + 1, fun i c hc => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) (mem_biUnion.mpr ⟨i,mem_univ _,hc⟩)))⟩

omit [DecidableEq V] in
lemma Regular.posR (h : Regular G L B S r) : 0 < r := zero_lt_one.trans_le h.unit

omit [DecidableEq V] in
lemma Regular.scaleLive (h : Regular G L B S r) (s : Finset V) (i : V) :
    degree G B s i ≤ (r-1)*S := (h.toSlack.mono s i).trans (h.scale i)

lemma Regular.boundary (h : Regular G L B S r) (s : Finset V) (σ : V → ℕ) (i : V) :
    (∑ a ∈ pinList L s σ i, Soft.boundary G B s σ i a)/r ≤
      (∑ a ∈ pinList L s σ i, Soft.boundary G B s σ i a) - totalDeg (inside G s) B i := by
  rw [interior]
  by_cases hi : i ∈ s
  · rw [if_pos hi,pinList,if_pos hi,div_le_iff₀ h.posR]
    linarith only [h.scaleLive s i,
      mul_le_mul_of_nonneg_left (boundary_sum h.toSlack σ hi) (sub_nonneg.mpr h.unit)]
  · rw [if_neg hi,sub_zero]
    exact div_le_self (sum_nonneg fun a _ => (boundary_bound G h.low h.high s σ i a).1.le) h.unit

omit [DecidableEq V] in
lemma Regular.inv (h : Regular G L B S r) (s : Finset V) (i : V) :
    1/r ≤ 1 - degree G B s i / (S+degree G B s i) := by
  have hd := h.toSlack.nonneg s i
  have hp := h.pos
  rw [show 1 - degree G B s i / (S+degree G B s i) =
    S/(S+degree G B s i) by field_simp; ring]
  rw [div_le_div_iff₀ h.posR (by positivity)]
  linarith only [h.scaleLive s i]

lemma variance {X : Type} {U : Finset X} {μ : Mass X} {F : X → ℝ}
    (hu : U.Nonempty) {A : ℝ}
    (h : (∑ x ∈ U, μ.w x * F x ^ 2) - (∑ x ∈ U, μ.w x * F x)^2 / Z μ U ≤ Z μ U * A) :
    Shift.V μ U F ≤ A := by
  have hz := Z_pos μ U hu
  unfold Shift.V E
  field_simp at h ⊢
  linarith

end Rising.Soft
end
end


/-! ## LipPinned -/
section
open Optimal (wt)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma Regular.lip (h : Regular G L B S r) (hσ : σ ∈ space L) {l : V → ℝ}
    (hf : ∀ x ∈ pin L s σ, ∀ y ∈ pin L s σ, ∀ D : Finset V,
      (∀ i, i ∉ D → x i = y i) → |f x - f y| ≤ ∑ i ∈ D, l i) :
    Shift.V (law G h.low) (pin L s σ) f ≤ r * ∑ i, l i ^ 2 := by
  obtain ⟨q,hq⟩ := palette L
  have hne : (Fintype.piFinset (pinList L s σ)).Nonempty := by
    rw [pinList_eq hσ s]
    exact pin_ne hσ s
  have hbd : Lip.Bounded (pinList L s σ) f l := by
    unfold Lip.Bounded
    rwa [pinList_eq hσ s]
  have he := Lip.fields h.low h.high (fun i => (pinList_subset hσ s i).trans (hq i))
    hne (fun i a _ => boundary_bound G h.low h.high s σ i a)
    h.posR (h.boundary s σ) hbd
  dsimp only at he
  rw [pinList_eq hσ s] at he
  let C := ∏ e ∈ mono (inside G sᶜ) σ, B e
  have hc : 0 < C := prod_pos fun e _ => h.low e
  let W := fun x => (∏ e ∈ mono (inside G s) x, B e) * wt univ (Soft.boundary G B s σ) x
  have heq (x) (hx : x ∈ pin L s σ) : (law G h.low).w x = C * W x := by
    rw [factor G h.low hx]
    unfold C W wt
    rw [← prod_subset (subset_univ s) (f := fun i => Soft.boundary G B s σ i (x i))
      (fun i _ hi => by simp [Soft.boundary,hi])]
  have hsum (g : (V → ℕ) → ℝ) : (∑ x ∈ pin L s σ, (law G h.low).w x * g x) =
      C * (∑ x ∈ pin L s σ, W x * g x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [heq x hx,mul_assoc]
  apply variance (pin_ne hσ _)
  rw [hsum,hsum,Z,sum_congr rfl heq,← mul_sum, mul_pow, sq C, mul_assoc,
    mul_div_mul_left _ _ hc.ne',mul_div_assoc,← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left he hc.le

lemma Regular.single (h : Regular G L B S r) (s : Finset V) (hσ : σ ∈ space L)
    (u : V → ℕ → ℝ) :
    let T := pin L s σ
    let μ := law G h.low
    Shift.V μ T (fun x => ∑ i ∈ s, u i (x i)) ≤
       r * E μ T (fun x => ∑ i ∈ s, u i (x i)^2) := by
  intro T μ
  obtain ⟨q,hq⟩ := palette L
  have hs := tilt_pinned (α := fun _ => 1) (ρ := fun _ => 1/r) h.toSlack hq hσ
    (fun _ _ => ⟨zero_lt_one,le_rfl⟩) (fun i _ => ⟨one_div_pos.mpr h.posR, by
      rw [div_one]; exact h.inv s i⟩)
    (fun _ _ => 1) (fun _ _ _ _ => ⟨le_rfl,le_rfl⟩) u
  have he (x : V → ℕ) : (∑ i ∈ s, u i (x i)^2 / (1/r)) = r * ∑ i ∈ s, u i (x i)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp [div_eq_mul_inv,mul_comm]
  simp only [wt,prod_const_one,mul_one,he] at hs
  have hn := Z_pos μ T (pin_ne hσ s)
  rw [← E_smul]
  unfold Shift.V E
  field_simp
  rw [mul_comm (Z μ T)]
  simp only [mul_assoc]
  exact hs
end Rising.Soft
end
end


/-! ## Flux -/
section
/-! # Interaction across a cut, measured in both directions -/
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def power (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (i j : V) := if G.Adj i j then 1 - B s(i,j) else 0

def flux (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (a b : Finset V) :=
  ∑ j ∈ b, degree G B a j

def boundaryMass (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s a : Finset V) := flux G B a (s \ a)

def contact (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s a : Finset V) (j : V) := if j ∈ s \ a then degree G B a j else 0

omit [Fintype V] [DecidableEq V] in
lemma power_comm (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (i j : V) :
    power G B i j = power G B j i := by
  unfold power
  rw [show s(i,j) = s(j,i) from Sym2.eq_swap]
  exact if_congr (G.adj_comm i j) rfl rfl

omit [Fintype V] [DecidableEq V] in
lemma degree_eq (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (a : Finset V) (i : V) :
    degree G B a i = ∑ j ∈ a, power G B i j := sum_filter .. 

omit [Fintype V] [DecidableEq V] in
lemma flux_comm (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (a b : Finset V) :
    flux G B a b = flux G B b a := by
  simp only [flux,degree_eq]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => power_comm G B j i

omit [Fintype V] [DecidableEq V] in
lemma degree_mono (h : ∀ e, B e ≤ 1) (hab : a ⊆ b) (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    degree G B a i ≤ degree G B b i :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hab)
    fun _ _ _ => sub_nonneg.mpr (h _)

omit [Fintype V] [DecidableEq V] in
lemma flux_mono (h : ∀ e, B e ≤ 1) (hab : a ⊆ b) (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : Finset V) : flux G B u a ≤ flux G B u b :=
  sum_le_sum_of_subset_of_nonneg hab fun _ _ _ =>
    sum_nonneg fun _ _ => sub_nonneg.mpr (h _)

omit [Fintype V] in
lemma contact_sum (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s a b : Finset V) :
    (∑ j ∈ b, contact G B s a j) = flux G B a (b ∩ (s \ a)) := by
  simp only [contact,← sum_filter,filter_mem_eq_inter,flux]

lemma Slack.cost (h : Slack G L B S) (s a : Finset V) : 0 ≤ boundaryMass G B s a :=
  sum_nonneg fun j _ => h.nonneg a j

lemma Slack.contact (h : Slack G L B S) (s a : Finset V) (j : V) :
    0 ≤ Soft.contact G B s a j := by
  unfold Soft.contact
  split
  · exact h.nonneg _ _
  · exact le_rfl

lemma Slack.mass_mono (h : Slack G L B S) (hab : a ⊆ b) (u : Finset V) :
    boundaryMass G B a u ≤ boundaryMass G B b u :=
  flux_mono h.high (sdiff_subset_sdiff hab Subset.rfl) G u
end Rising.Soft
end
end


/-! ## WeakEdges -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma compare_flag (h : Slack G L B S) {W : Finset V} (hi : i ∈ a)
    (he : ∀ j, j ∉ a → j ∉ W → x j = y j) (c : ℕ) :
    (1-degree G B W i) * boundary G B a y i c ≤ boundary G B a x i c := by
  let U := G.neighborFinset i \ a
  let p := fun j => if j ∈ W then B s(i,j) else 1
  have hp (j) : 0 ≤ p j ∧ p j ≤ 1 := by
    unfold p
    split
    · exact ⟨(h.low _).le,h.high _⟩
    · exact ⟨zero_le_one,le_rfl⟩
  have hm : 1 - degree G B W i ≤ ∏ j ∈ U, p j := by
    refine le_trans (sub_le_sub_left ?_ 1)
      (Potts.Counting.one_sub_sum_le_prod U p (fun j _ => hp j))
    have hsub : U.filter (· ∈ W) ⊆ W.filter (G.Adj i) := fun j hj => mem_filter.mpr
      ⟨(mem_filter.mp hj).2, (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_filter.mp hj).1).1⟩
    have heq (j) : 1 - p j = if j ∈ W then 1 - B s(i,j) else 0 := by
      by_cases hj : j ∈ W <;> simp [p,hj]
    simp_rw [heq]
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sub_nonneg.mpr (h.high _)
  refine le_trans (mul_le_mul_of_nonneg_right hm
    (boundary_bound G h.low h.high a y i c).1.le) ?_
  rw [boundary,boundary,if_pos hi,if_pos hi,score,score,← prod_mul_distrib]
  refine prod_le_prod (fun j _ => mul_nonneg (hp j).1 (edgeAt_bound (h.low _) (h.high _) _ _).1.le)
    (fun j hj => ?_)
  by_cases hj' : j ∈ W
  · rw [show p j = B s(i,j) from if_pos hj']
    refine (mul_le_of_le_one_right (h.low _).le (edgeAt_bound (h.low _) (h.high _) _ _).2).trans ?_
    unfold edgeAt
    split
    · exact le_rfl
    · exact h.high _
  · rw [show p j = 1 from if_neg hj',one_mul,he j (mem_sdiff.mp hj).2 hj']

lemma compare_boundary (h : Slack G L B S) {W : Finset V}
    (hw : flux G B a W ≤ 1) (he : ∀ j, j ∉ a → j ∉ W → x j = y j) (z : V → ℕ) :
    (1-flux G B a W) * (∏ i ∈ a, boundary G B a y i (z i)) ≤
      ∏ i ∈ a, boundary G B a x i (z i) := by
  rw [flux_comm] at hw ⊢
  have hd (i) (hi : i ∈ a) : 0 ≤ 1 - degree G B W i ∧ 1 - degree G B W i ≤ 1 :=
    ⟨sub_nonneg.mpr ((single_le_sum (fun j _ => h.nonneg W j) hi).trans hw),
      sub_le_self _ (h.nonneg _ _)⟩
  have hh := Potts.Counting.one_sub_sum_le_prod a (fun i => 1-degree G B W i) hd
  simp only [sub_sub_cancel] at hh
  refine (mul_le_mul_of_nonneg_right hh (prod_nonneg (fun i _ =>
    (boundary_bound G h.low h.high a y i (z i)).1.le))).trans ?_
  rw [← prod_mul_distrib]
  exact prod_le_prod (fun i hi => mul_nonneg (hd i hi).1
    (boundary_bound G h.low h.high _ _ _ _).1.le) (fun i hi => compare_flag h hi he (z i))
end Rising.Soft
end
end


/-! ## Refill -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def Local (a : Finset V) (f : (V → ℕ) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ a, x i = y i) → f x = f y

def fill (a : Finset V) (x z : V → ℕ) (j : V) := if j ∈ a then z j else x j

lemma fill_pin (hx : x ∈ space L) (hz : z ∈ space L) (a : Finset V) : fill a x z ∈ pin L a x := by
  refine mem_filter.mpr ⟨in_space.mpr fun i => ?_,fun j hj => if_neg hj⟩
  unfold fill
  split
  · exact in_space.mp hz i
  · exact in_space.mp hx i

lemma fill_inverse (hy : y ∈ pin L a x) (z : V → ℕ) : fill a x (fill a z y) = y := by
  ext i
  by_cases h : i ∈ a
  · simp [fill,h]
  · simp [fill,h,(mem_filter.mp hy).2 i h]

lemma fill_sum (hx : x ∈ space L) (hy : y ∈ space L) (a : Finset V) (f : (V → ℕ) → ℝ) :
    (∑ z ∈ pin L a x, f z) = ∑ z ∈ pin L a y, f (fill a x z) := by
  symm
  exact sum_nbij' (fill a x) (fill a y)
    (fun _ h => fill_pin hx (mem_filter.mp h).1 _) (fun _ h => fill_pin hy (mem_filter.mp h).1 _)
    (fun _ h => fill_inverse h x) (fun _ h => fill_inverse h y) (fun _ _ => rfl)

lemma fill_mono (G : SimpleGraph V) [DecidableRel G.Adj] (a : Finset V) (x z : V → ℕ) :
    mono (inside G a) (fill a x z) = mono (inside G a) z := by
  ext e
  induction e using Sym2.ind with
  | h i j =>
    rw [Potts.Counting.mem_mono_mk,Potts.Counting.mem_mono_mk]
    exact and_congr_right fun h => by simp [fill,h.2.1,h.2.2]

def response (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (a : Finset V)
    (x z : V → ℕ) :=
  (∏ e ∈ mono (inside G a) z, B e) * (∏ i ∈ a, boundary G B a x i (z i))

lemma response_pos (h : Slack G L B S) (a : Finset V) (x z : V → ℕ) :
    0 < response G B a x z := mul_pos (prod_pos (fun _ _ => h.low _))
      (prod_pos (fun _ _ => (boundary_bound G h.low h.high _ _ _ _).1))

lemma value (h : Slack G L B S) (hx : x ∈ space L) (hy : y ∈ space L) (hf : Local a f) :
    E (law G h.low) (pin L a x) f =
      (∑ z ∈ pin L a y, response G B a x z * f z) / ∑ z ∈ pin L a y, response G B a x z := by
  let c := ∏ e ∈ mono (inside G aᶜ) x, B e
  have hc : 0 < c := prod_pos fun _ _ => h.low _
  have he (z) (hz : z ∈ pin L a y) :
      (law G h.low).w (fill a x z) = c * response G B a x z := by
    rw [factor G h.low (fill_pin hx (mem_filter.mp hz).1 a),fill_mono]
    unfold c response
    congr 2
    exact prod_congr rfl fun i hi => by simp [fill,hi]
  have he' (z) (hz : z ∈ pin L a y) :
      (law G h.low).w (fill a x z) * f (fill a x z) = c * (response G B a x z * f z) := by
    rw [he z hz,hf (fill a x z) z (fun i hi => if_pos hi),mul_assoc]
  unfold E Z
  rw [fill_sum hx hy a,fill_sum hx hy a,sum_congr rfl he',sum_congr rfl he,← mul_sum,← mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

end Rising.Soft
end
end


/-! ## ResponseBound -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

lemma lower_response (h : Slack G L B S) {W : Finset V} (hx : x ∈ space L) (hy : y ∈ space L)
    (hw : flux G B a W ≤ 1) (he : ∀ j, j ∉ a → j ∉ W → x j = y j)
    (hf : Local a f) (hp : ∀ z ∈ pin L a y, 0 ≤ f z) :
    (1-flux G B a W)^2 * E (law G h.low) (pin L a y) f ≤
      E (law G h.low) (pin L a x) f := by
  let T := pin L a y
  let v := 1-flux G B a W
  let R := response G B a
  have hv : 0 ≤ v := sub_nonneg.mpr hw
  have hl (z) : v * R y z ≤ R x z := by
    unfold R response v
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (compare_boundary h hw he z)
      (prod_nonneg fun _ _ => (h.low _).le)
  have hr (z) : v * R x z ≤ R y z := by
    unfold R response v
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (compare_boundary h hw (fun j hj hj' => (he j hj hj').symm) z)
      (prod_nonneg fun _ _ => (h.low _).le)
  have hs (z) : 0 < ∑ t ∈ T, R z t :=
    sum_pos (fun _ _ => response_pos h _ _ _) (pin_ne hy _)
  have h₁ : v * (∑ z ∈ T, R y z * f z) ≤ ∑ z ∈ T, R x z * f z := by
    rw [mul_sum]
    exact sum_le_sum fun z hz => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hl z) (hp z hz)
  have h₂ : v * (∑ z ∈ T, R x z) ≤ ∑ z ∈ T, R y z := by
    rw [mul_sum]; exact sum_le_sum fun z _ => hr z
  rw [value h hy hy hf,value h hx hy hf,← mul_div_assoc,div_le_div_iff₀ (hs y) (hs x)]
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ h₂ (mul_nonneg hv (hs x).le)
    (sum_nonneg fun z hz => mul_nonneg (response_pos h _ _ _).le (hp z hz)))
  unfold T v R
  ring

lemma response_bounds (h : Slack G L B S) {W : Finset V} (hx : x ∈ pin L s σ) (hy : y ∈ pin L s σ)
    (ha : a ⊆ s) (hw : flux G B a W ≤ 1/4) (he : ∀ j, j ∉ a → j ∉ W → x j = y j)
    (hf : Local a f) (hp : ∀ z ∈ pin L s σ, 0 ≤ f z) :
    let μ := law G h.low
    let X := E μ (pin L a x) f
    let Y := E μ (pin L a y) f
    (1-2*flux G B a W)*Y ≤ X ∧ X ≤ (1+4*flux G B a W)*Y := by
  intro μ X Y
  have ht (z) (hz : z ∈ pin L s σ) (t) (ht : t ∈ pin L a z) : 0 ≤ f t := by
    rw [← pin_fiber ha hz] at ht
    exact hp _ (mem_filter.mp ht).1
  have hn : 0 ≤ Y := E_nonneg _ _ (ht y hy)
  let p := flux G B a W
  have hp' : 0 ≤ p := sum_nonneg fun j _ => h.nonneg _ j
  have h₁ := lower_response h (mem_filter.mp hx).1 (mem_filter.mp hy).1
    (by linarith : p ≤ 1) he hf (ht y hy)
  have h₂ : (1-p)^2 * X ≤ Y := lower_response h (mem_filter.mp hy).1 (mem_filter.mp hx).1
    (by linarith : p ≤ 1) (fun j hj hj' => (he j hj hj').symm) hf (ht x hx)
  constructor
  · exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg p] : 1-2*p ≤ (1-p)^2) hn).trans h₁
  · change p ≤ 1/4 at hw
    apply le_of_mul_le_mul_left _ (by have : 0 < 1 - p := by linarith
                                      exact pow_pos this 2 : 0 < (1-p)^2)
    rw [← mul_assoc]
    exact h₂.trans (le_mul_of_one_le_left hn (show 1 ≤ (1-p)^2*(1+4*p) by
      nlinarith [mul_nonneg hp' (sq_nonneg p),mul_le_mul_of_nonneg_left hw hp']))
end Rising.Soft
end
end


/-! ## BlockMean -/
section
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

def observe (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (a : Finset V)
    (f : (V → ℕ) → ℝ) (x : V → ℕ) := E μ (pin L a x) f

lemma tower (μ : Mass (V → ℕ)) (ha : a ⊆ s) (σ : V → ℕ) (L : V → Finset ℕ)
    (f : (V → ℕ) → ℝ) :
    E μ (pin L s σ) (observe μ L a f) = E μ (pin L s σ) f := by
  rw [← E_given μ (pin L s σ) (outside a) f]
  exact E_congr _ _ fun x hx => by rw [given,pin_fiber ha hx]; rfl

lemma orthog (μ : Mass (V → ℕ)) (ha : a ⊆ s) (σ : V → ℕ) (L : V → Finset ℕ)
    (f : (V → ℕ) → ℝ) {g : (V → ℕ) → ℝ}
    (hg : ∀ x ∈ pin L s σ, ∀ y ∈ pin L s σ, (∀ i, i ∉ a → x i = y i) → g x = g y) :
    E μ (pin L s σ) (fun x => g x * observe μ L a f x) =
      E μ (pin L s σ) (fun x => g x * f x) := by
  rw [← E_pair μ _ (outside a) f (g := g)
    (fun x hx y hy he => hg x hx y hy (fun i hi => congrFun he ⟨i,hi⟩))]
  exact E_congr _ _ fun x hx => by rw [given,pin_fiber ha hx]; rfl

lemma obs_constant (μ : Mass (V → ℕ)) (f : (V → ℕ) → ℝ) (L : V → Finset ℕ)
    (hx : x ∈ space L) (_hy : y ∈ space L) (he : ∀ i, i ∉ a → x i = y i) :
    observe μ L a f x = observe μ L a f y := by
  have h : x ∈ pin L a y := mem_filter.mpr ⟨hx,he⟩
  unfold observe; rw [pin_swap h]

lemma obs_bound (h : Slack G L B S) (hx : x ∈ pin L s σ) (ha : a ⊆ s)
    (hw : boundaryMass G B s a ≤ 1/4) (hf : Local a f) (hp : ∀ z ∈ pin L s σ, 0 ≤ f z) :
    observe (law G h.low) L a f x ≤
      (1+4*boundaryMass G B s a) * E (law G h.low) (pin L s σ) f := by
  let μ := law G h.low
  let T := pin L s σ
  rw [← tower μ ha σ L f,← E_smul]
  conv_lhs => rw [← E_const μ T ⟨x,hx⟩ (observe μ L a f x)]
  refine E_mono _ _ fun y hy => ?_
  have he (i) (hi : i ∉ a) (hj : i ∉ s \ a) : x i = y i := by
    have hi' : i ∉ s := fun e => hj (mem_sdiff.mpr ⟨e,hi⟩)
    exact ((mem_filter.mp hx).2 i hi').trans ((mem_filter.mp hy).2 i hi').symm
  exact (response_bounds h hx hy ha hw he hf hp).2

lemma weak_control (h : Slack G L B S) (ha : a ⊆ s) (hw : boundaryMass G B s a ≤ 1/4)
    (hf : Local a f) (hp : ∀ z ∈ pin L s σ, 0 ≤ f z) {g : (V → ℕ) → ℝ}
    (hg : ∀ z ∈ pin L s σ, 0 ≤ g z)
    (he : ∀ x ∈ pin L s σ, ∀ y ∈ pin L s σ, (∀ i, i ∉ a → x i = y i) → g x = g y) :
    let μ := law G h.low
    let T := pin L s σ
    E μ T (fun x => f x * g x) ≤ (1+4*boundaryMass G B s a) * E μ T f * E μ T g := by
  intro μ T
  simp_rw [mul_comm (f _) (g _)]
  rw [← orthog μ ha σ L f he,← E_smul]
  exact E_mono _ _ fun x hx => (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_right (obs_bound h hx ha hw hf hp) (hg x hx))
end Rising.Soft
end
end


/-! ## SignedBlock -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}

omit [Fintype V] [DecidableEq V] in
lemma Local.abs (hf : Local a f) : Local a (fun x => |f x|) :=
  fun x y he => congrArg _ (hf x y he)

private lemma signed_scalar {u v X Y E p : ℝ} (hp : 0 ≤ p)
    (hx : (1-2*p)*Y ≤ X) (hy : Y ≤ 2*E) (hv : |v| ≤ Y)
    (h₁ : X + u ≤ (1+4*p)*(Y+v)) (h₂ : X-u ≤ (1+4*p)*(Y-v)) :
    |u-v| ≤ 20*p*E := by
  obtain ⟨hl,hr⟩ := abs_le.mp hv
  rw [abs_le]
  constructor <;> linarith only [hx,h₁,h₂,mul_le_mul_of_nonneg_left hy hp,
    mul_le_mul_of_nonneg_left hr hp,mul_le_mul_of_nonneg_left hl hp]

lemma block_swing (h : Slack G L B S) (ha : a ⊆ s) (hw : boundaryMass G B s a ≤ 1/4)
    (hf : Local a f) (hx : x ∈ pin L s σ) (hy : y ∈ pin L s σ) (b : Finset V)
    (he : ∀ j, j ∉ b → x j = y j) :
    let μ := law G h.low
    |observe μ L a f x - observe μ L a f y| ≤
      20 * (∑ j ∈ b, contact G B s a j) * E μ (pin L s σ) (fun z => |f z|) := by
  intro μ
  let W := b ∩ (s \ a)
  let T := pin L s σ
  let X := pin L a x
  let Y := pin L a y
  let g := fun z => |f z|
  have hwp : 0 ≤ flux G B a W := sum_nonneg fun j _ => h.nonneg _ j
  have hw' : flux G B a W ≤ 1/4 := (flux_mono h.high inter_subset_right G a).trans hw
  have he' (j) (hj : j ∉ a) (hn : j ∉ W) : x j = y j := by
    by_cases hj' : j ∈ s
    · exact he j fun h => hn (mem_inter.mpr ⟨h,mem_sdiff.mpr ⟨hj',hj⟩⟩)
    · exact ((mem_filter.mp hx).2 j hj').trans ((mem_filter.mp hy).2 j hj').symm
  have h₀ := (response_bounds h hx hy ha hw' he' hf.abs (fun _ _ => abs_nonneg _)).1
  have h₁ := (response_bounds h hx hy ha hw' he' (f := fun z => g z + f z)
    (fun u v e => congrArg₂ _ (hf.abs u v e) (hf u v e))
    (fun _ _ => neg_le_iff_add_nonneg.mp (neg_le_abs _))).2
  have h₂ := (response_bounds h hx hy ha hw' he' (f := fun z => g z - f z)
    (fun u v e => congrArg₂ _ (hf.abs u v e) (hf u v e))
    (fun _ _ => sub_nonneg.mpr (le_abs_self _))).2
  simp only [E_add,E_sub] at h₁ h₂
  have hn : E μ Y g ≤ 2 * E μ T g :=
    (obs_bound h hy ha hw hf.abs (fun _ _ => abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (E_nonneg _ _ fun _ _ => abs_nonneg _))
  have hv : |E μ Y f| ≤ E μ Y g := by
    rw [abs_le]
    have hl := E_mono μ Y (f := fun z => -1*f z) (g := g) (fun z _ => by
      rw [neg_one_mul]; exact neg_le_abs _)
    rw [E_smul,neg_one_mul] at hl
    exact ⟨by linarith,E_mono _ _ fun _ _ => le_abs_self _⟩
  rw [contact_sum]
  exact signed_scalar hwp h₀ hn hv h₁ h₂
end Rising.Soft
end
end


/-! ## VarianceAlgebra -/
section
open Finset Function Thermal
noncomputable section
namespace Rising.Shift
variable {X Y : Type} {μ : Mass X} {T : Finset X} {F G W D : X → ℝ}

lemma variance_formula (μ : Mass X) (ht : T.Nonempty) (F : X → ℝ) :
    V μ T F = E μ T (fun x => (F x - E μ T F)^2) := by
  rw [← shift ht μ F (E μ T F),V,E_sub,E_const _ _ ht,sub_self,sq,zero_mul,sub_zero]

lemma first_moment (μ : Mass X) (ht : T.Nonempty) (F : X → ℝ) :
    (E μ T (fun x => |F x|))^2 ≤ E μ T (fun x => F x ^ 2) := by
  have hh := (variance_formula μ ht (fun x => |F x|)).symm.le
  have hn := (E_nonneg _ _ (fun _ _ => sq_nonneg _)).trans hh
  unfold V at hn
  simp only [sq_abs] at hn
  exact sub_nonneg.mp hn

lemma double (μ : Mass X) (ht : T.Nonempty) (F G : X → ℝ) :
    V μ T (fun x => F x + G x) ≤ 2 * V μ T F + 2 * V μ T G := by
  rw [variance_formula μ ht,variance_formula μ ht,variance_formula μ ht,E_add,
    ← E_smul,← E_smul]
  conv_rhs => rw [← E_add]
  exact E_mono _ _ fun x _ => by nlinarith [sq_nonneg ((F x - E μ T F) - (G x - E μ T G))]

variable {I : Type} {s : Finset I} {u v : I → X → ℝ} {R : X → ℝ}

lemma expansion (μ : Mass X) (T : Finset X) (s : Finset I) (u v : I → X → ℝ)
    (R H : X → ℝ) :
    E μ T (fun x => H x * (R x + ∑ i ∈ s, u i x)) =
      E μ T (fun x => H x * (R x + ∑ i ∈ s, v i x)) +
        ∑ i ∈ s, (E μ T (fun x => H x * u i x) - E μ T (fun x => H x * v i x)) := by
  simp only [mul_add,mul_sum,E_add,E_sum,sum_sub_distrib]
  ring

lemma residual_variance {c d : I → ℝ}
    (he : ∀ i ∈ s, E μ T (v i) = E μ T (u i))
    (hu : ∀ i ∈ s, E μ T (fun x => (R x + ∑ j ∈ s, u j x) * u i x) -
      E μ T (fun x => (R x + ∑ j ∈ s, u j x) * v i x) ≤ c i)
    (hv : ∀ i ∈ s, E μ T (fun x => (R x + ∑ j ∈ s, v j x) * u i x) -
      E μ T (fun x => (R x + ∑ j ∈ s, v j x) * v i x) ≤ d i) :
    V μ T (fun x => R x + ∑ j ∈ s, u j x) ≤
      V μ T (fun x => R x + ∑ j ∈ s, v j x) + (∑ i ∈ s, c i) + ∑ i ∈ s, d i := by
  let F := fun x => R x + ∑ j ∈ s, u j x
  let H := fun x => R x + ∑ j ∈ s, v j x
  have hm : E μ T H = E μ T F := by unfold F H; rw [E_add,E_add,E_sum,E_sum,sum_congr rfl he]
  have hx : E μ T (fun x => F x ^ 2) ≤ E μ T (fun x => H x * F x) + ∑ i ∈ s, c i := by
    simp only [sq,mul_comm (H _) (F _)]
    exact (expansion μ T s u v R F).le.trans (add_le_add_right (sum_le_sum hu) _)
  have hy : E μ T (fun x => H x * F x) ≤ E μ T (fun x => H x ^ 2) + ∑ i ∈ s, d i := by
    simp only [sq]
    exact (expansion μ T s u v R H).le.trans (add_le_add_right (sum_le_sum hv) _)
  change V μ T F ≤ V μ T H + _ + _
  unfold V
  rw [hm]
  linarith
end Rising.Shift
end
end


/-! ## Residuals -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}

def Off (a : Finset V) (R : (V → ℕ) → ℝ) : Prop :=
  ∀ x y, (∀ i, i ∉ a → x i = y i) → R x = R y

lemma self_adjoint (μ : Mass (V → ℕ)) (ha : a ⊆ s) (σ : V → ℕ) (L : V → Finset ℕ)
    (f g : (V → ℕ) → ℝ) :
    let T := pin L s σ
    E μ T (fun x => g x * observe μ L a f x) = E μ T (fun x => observe μ L a g x * f x) := by
  intro T
  have he (v : (V → ℕ) → ℝ) (x) (hx : x ∈ T) (y) (hy : y ∈ T)
      (h : ∀ i, i ∉ a → x i = y i) := obs_constant μ v L (mem_filter.mp hx).1 (mem_filter.mp hy).1 h
  rw [← orthog μ ha σ L f (he g)]
  simp_rw [mul_comm (observe μ L a g _) (observe μ L a f _),mul_comm (g _) (observe μ L a f _)]
  exact (orthog μ ha σ L g (he f)).symm

lemma own_residual (μ : Mass (V → ℕ)) (ha : a ⊆ s) (σ : V → ℕ) (L : V → Finset ℕ)
    (h : Off a (fun x => g x - f x)) :
    let T := pin L s σ
    E μ T (fun x => g x * f x) - E μ T (fun x => g x * observe μ L a f x) ≤
      E μ T (fun x => f x ^ 2) := by
  intro T
  have he := orthog μ ha σ L f (g := fun x => g x - f x) (fun _ _ _ _ e => h _ _ e)
  have hp := orthog μ ha σ L f (g := observe μ L a f) (fun _ hx _ hy e =>
    obs_constant μ f L (mem_filter.mp hx).1 (mem_filter.mp hy).1 e)
  simp only [sub_mul,E_sub,mul_comm (f _) (observe μ L a f _)] at he
  have hn : 0 ≤ E μ T (fun x => observe μ L a f x * f x) :=
    (E_nonneg _ _ (fun _ _ => mul_self_nonneg _)).trans_eq hp
  simp only [sq]
  unfold T at *
  linarith

lemma cross_residual (μ : Mass (V → ℕ)) (ha : a ⊆ s) (σ : V → ℕ) (L : V → Finset ℕ)
    (h : ∀ x ∈ pin L s σ, ∀ y ∈ pin L s σ, (∀ i, i ∉ a → x i = y i) → |g x - g y| ≤ D) :
    let T := pin L s σ
    E μ T (fun x => g x * f x) - E μ T (fun x => g x * observe μ L a f x) ≤
      D * E μ T (fun x => |f x|) := by
  intro T
  rw [self_adjoint μ ha σ L f g,← E_sub,← E_smul]
  refine E_mono _ _ fun x hx => ?_
  have hn := pin_ne (mem_filter.mp hx).1 a
  have he : |g x - observe μ L a g x| ≤ D := by
    have hh (y) (hy : y ∈ pin L a x) : -D ≤ g x - g y ∧ g x - g y ≤ D := by
      have ht := hy
      rw [← pin_fiber ha hx] at ht
      exact abs_le.mp (h x hx y (mem_filter.mp ht).1 (fun i hi => ((mem_filter.mp hy).2 i hi).symm))
    have hl := E_mono μ (pin L a x) (fun y hy => (hh y hy).1)
    have hu := E_mono μ (pin L a x) (fun y hy => (hh y hy).2)
    rw [E_const _ _ hn,E_sub,E_const _ _ hn] at hl
    rw [E_sub,E_const _ _ hn,E_const _ _ hn] at hu
    exact abs_le.mpr ⟨hl,hu⟩
  rw [← sub_mul]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _)))
end Rising.Soft
end
end


/-! ## SquareWeights -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}

def lengthSum (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (s : Finset V)
    (P : Finset (Finset V)) (m : Finset V → ℝ) (j : V) :=
  20 * ∑ a ∈ P, contact G B s a j * m a

lemma weighted_square {X : Type} (A : Finset X) {w : X → ℝ} (m : X → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) :
    (∑ i ∈ A, w i * m i)^2 ≤ (∑ i ∈ A, w i) * ∑ i ∈ A, w i * (m i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*m i)
  have he (i) (hi : i ∈ A) : Real.sqrt (w i)^2 = w i := Real.sq_sqrt (hw i hi)
  simp only [← mul_assoc,← sq,mul_pow] at h
  rw [sum_congr rfl he,sum_congr rfl (fun i hi => congrArg (· * m i) (he i hi)),
    sum_congr rfl (fun i hi => congrArg (· * (m i)^2) (he i hi))] at h
  exact h

lemma contact_total (h : Slack G L B S) (hd : Set.PairwiseDisjoint (P : Set (Finset V)) id)
    (s : Finset V) (j : V) : (∑ a ∈ P, contact G B s a j) ≤ totalDeg G B j := by
  calc
    _ ≤ ∑ a ∈ P, degree G B a j := by
      refine sum_le_sum fun a _ => ?_
      unfold contact
      split
      · exact le_rfl
      · exact h.nonneg _ _
    _ = degree G B (P.biUnion id) j := by
      simp only [degree_eq]
      exact (sum_biUnion (f := power G B j) hd).symm
    _ ≤ _ := h.mono _ _

lemma length_square (h : Slack G L B S) (hd : Set.PairwiseDisjoint (P : Set (Finset V)) id)
    (hmax : ∀ i, totalDeg G B i ≤ D) (s : Finset V) (m : Finset V → ℝ) :
    (∑ j, (lengthSum G B s P m j)^2) ≤
      400 * D * ∑ a ∈ P, boundaryMass G B s a * (m a)^2 := by
  have he (j) : lengthSum G B s P m j ^ 2 ≤
      400 * D * (∑ a ∈ P, contact G B s a j * m a ^ 2) := by
    rw [lengthSum,mul_pow,mul_assoc (400:ℝ),show (20:ℝ)^2 = 400 by norm_num]
    refine mul_le_mul_of_nonneg_left ((weighted_square P m (w := fun a => contact G B s a j)
      (fun _ _ => h.contact _ _ _)).trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right ((contact_total h hd s j).trans (hmax j))
      (sum_nonneg (fun _ _ => mul_nonneg (h.contact _ _ _) (sq_nonneg _)))
  refine (sum_le_sum (fun j _ => he j)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  refine congrArg (400*D*·) (sum_congr rfl fun a _ => ?_)
  rw [← sum_mul,contact_sum,univ_inter]
  rfl
end Rising.Soft
end
end


/-! ## CrossWeights -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}

lemma cross_length (h : Slack G L B S) (hd : Set.PairwiseDisjoint (P : Set (Finset V)) id)
    (hs : ∀ a ∈ P, a ⊆ s) (m : Finset V → ℝ) :
    (∑ a ∈ P, (∑ j ∈ a, lengthSum G B s P m j) * m a) ≤
      20 * ∑ a ∈ P, boundaryMass G B s a * m a ^ 2 := by
  let w := fun a b => ∑ j ∈ b, contact G B s a j
  have hw (a b) : 0 ≤ w a b := sum_nonneg fun _ _ => h.contact _ _ _
  have heq (a) (ha : a ∈ P) (b) (hb : b ∈ P) (hne : a ≠ b) :
      w a b = flux G B a b := by
    have hdis : Disjoint a b := hd ha hb hne
    have hsub : b ⊆ s \ a := fun j hj =>
      mem_sdiff.mpr ⟨hs b hb hj,disjoint_left.mp hdis.symm hj⟩
    rw [show w a b = _ from contact_sum G B s a b, inter_eq_left.mpr hsub]
  have hsym (a) (ha : a ∈ P) (b) (hb : b ∈ P) : w a b = w b a := by
    by_cases e : a = b
    · rw [e]
    · rw [heq a ha b hb e,heq b hb a ha (Ne.symm e),flux_comm]
  have hrow (a) : (∑ b ∈ P, w a b) ≤ boundaryMass G B s a := by
    change (∑ b ∈ P, ∑ j ∈ id b, contact G B s a j) ≤ _
    rw [← sum_biUnion (f := contact G B s a) hd, contact_sum]
    exact flux_mono h.high inter_subset_right _ _
  have he (a) (ha : a ∈ P) :
      (∑ j ∈ a, lengthSum G B s P m j) * m a =
        20 * ∑ b ∈ P, w a b * (m b * m a) := by
    unfold lengthSum
    rw [← mul_sum,sum_comm,mul_assoc,sum_mul]
    refine congrArg (20*·) (sum_congr rfl fun b hb => ?_)
    rw [← sum_mul,hsym a ha b hb,mul_assoc]
  rw [sum_congr rfl he,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 20)
  let U := ∑ a ∈ P, boundaryMass G B s a * (m a)^2
  have ht : (∑ a ∈ P, ∑ b ∈ P, w a b * m a ^ 2) ≤ U :=
    sum_le_sum fun a _ => by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hrow a) (sq_nonneg _)
  have ht' : (∑ a ∈ P, ∑ b ∈ P, w a b * m b ^ 2) ≤ U := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun a ha => sum_congr rfl fun b hb =>
      congrArg (· * (m a)^2) (hsym b hb a ha))) ht
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul U]
  refine le_trans ?_ (add_le_add ht ht')
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun b _ => by
    nlinarith only [mul_nonneg (hw a b) (sq_nonneg (m a - m b))]
end Rising.Soft
end
end


/-! ## WeakFamily -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}

structure Weak (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (s : Finset V)
    (P : Finset (Finset V)) : Prop where
  disjoint : Set.PairwiseDisjoint (P : Set (Finset V)) id
  sub : ∀ a ∈ P, a ⊆ s
  small : ∀ a ∈ P, boundaryMass G B s a ≤ 1/4

def sizeOfMean (μ : Mass (V → ℕ)) (T : Finset (V → ℕ)) (F : Finset V → (V → ℕ) → ℝ)
    (a : Finset V) := E μ T (fun x => |F a x|)

def residual (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (F : Finset V → (V → ℕ) → ℝ)
    (a : Finset V) := observe μ L a (F a)

lemma Weak.osc (p : Weak G B s P) (h : Slack G L B S) (hf : ∀ a ∈ P, Local a (F a))
    (hx : x ∈ pin L s σ) (hy : y ∈ pin L s σ) (b : Finset V)
    (he : ∀ j, j ∉ b → x j = y j) :
    let μ := law G h.low
    let m := sizeOfMean μ (pin L s σ) F
    |(∑ a ∈ P, residual μ L F a x) - ∑ a ∈ P, residual μ L F a y| ≤
       ∑ j ∈ b, lengthSum G B s P m j := by
  intro μ m
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s := P) (fun a ha =>
    block_swing h (p.sub a ha) (p.small a ha) (hf a ha) hx hy b he)).trans_eq ?_)
  unfold lengthSum
  rw [← mul_sum,sum_comm (s := b),mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul,mul_assoc]
  rfl

omit [Fintype V] in
lemma Weak.off (p : Weak G B s P) (hf : ∀ a ∈ P, Local a (F a))
    (ho : ∀ a ∈ P, Off a R) (ha : a ∈ P) :
    Off a (fun x => R x + (∑ b ∈ P, F b x) - F a x) := by
  intro x y he
  have heq : (∑ b ∈ P.erase a, F b x) = ∑ b ∈ P.erase a, F b y := by
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    exact hf b hb _ _ (fun j hj => he j (disjoint_left.mp (p.disjoint hb ha hne) hj))
  dsimp only
  rw [← sum_erase_add _ _ ha,← sum_erase_add P (fun b => F b y) ha,heq,ho a ha x y he]
  ring
end Rising.Soft
end
end


/-! ## WeakVariance -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}

def penalty (r D : ℝ) := 20 + 800*r*D

theorem Weak.variance (p : Weak G B s P) (h : Regular G L B S r)
    (hD : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D) (hσ : σ ∈ space L)
    (hf : ∀ a ∈ P, Local a (F a)) (ho : ∀ a ∈ P, Off a R) :
    let μ := law G h.low
    let T := pin L s σ
    Shift.V μ T (fun x => R x + ∑ a ∈ P, F a x) ≤ 2 * Shift.V μ T R +
      ∑ a ∈ P, (1+penalty r D * boundaryMass G B s a) * E μ T (fun x => F a x ^ 2) := by
  intro μ T
  let m := sizeOfMean μ T F
  let l := lengthSum G B s P m
  let g := residual μ L F
  let Q := fun x => ∑ a ∈ P, g a x
  let W := ∑ a ∈ P, boundaryMass G B s a * m a ^ 2
  have ht : T.Nonempty := pin_ne hσ s
  have hv : Shift.V μ T Q ≤ r * (400 * D * W) :=
    (h.lip hσ (s := s) (f := Q) (l := l) (fun _ hx _ hy => p.osc h.toSlack hf hx hy)).trans
      (mul_le_mul_of_nonneg_left (length_square h.toSlack p.disjoint hm s m) h.posR.le)
  have he (a) (ha : a ∈ P) : E μ T (g a) = E μ T (F a) := tower μ (p.sub a ha) σ L (F a)
  have hd (a) (ha : a ∈ P) (x) (hx : x ∈ T) (y) (hy : y ∈ T)
      (hxy : ∀ i, i ∉ a → x i = y i) :
      |(R x + Q x) - (R y + Q y)| ≤ ∑ j ∈ a, l j := by
    rw [ho a ha _ _ hxy,add_sub_add_left_eq_sub]
    exact p.osc h.toSlack hf hx hy a hxy
  have hsum : (∑ a ∈ P, (∑ j ∈ a, l j) * m a) ≤ 20*W :=
    cross_length h.toSlack p.disjoint p.sub m
  have htot := Shift.residual_variance (u := F) (v := g) (R := R) (c := fun a =>
      E μ T (fun x => F a x ^ 2)) (d := fun a => (∑ j ∈ a, l j) * m a) he
    (fun a ha => own_residual μ (p.sub a ha) σ L (p.off hf ho ha))
    (fun a ha => cross_residual μ (p.sub a ha) σ L (hd a ha))
  have hrate : W ≤ ∑ a ∈ P, boundaryMass G B s a * E μ T (fun x => F a x ^ 2) :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Shift.first_moment μ ht (F a))
      (h.toSlack.cost _ _)
  refine htot.trans ?_
  have hmain : Shift.V μ T (fun x => R x + Q x) ≤
      2 * Shift.V μ T R + 2 * (r * (400 * D * W)) :=
    (Shift.double μ ht R Q).trans (add_le_add_right (mul_le_mul_of_nonneg_left hv (by norm_num)) _)
  have hk := mul_le_mul_of_nonneg_left hrate
    (by have := h.posR; unfold penalty; positivity : 0 ≤ penalty r D)
  calc
    _ ≤ 2 * Shift.V μ T R + (∑ a ∈ P, E μ T (fun x => F a x ^ 2)) + penalty r D * W := by
      unfold Q at hmain
      unfold penalty
      linarith only [hmain,hsum]
    _ ≤ _ := by
      simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum]
      linarith only [hk]
end Rising.Soft
end
end


/-! ## Partition -/
section
/-! # A partition into weak blocks and single sites -/
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}

def pieces (I : Finset V) (P : Finset (Finset V)) := P ∪ I.image fun i => ({i} : Finset V)

structure Partition (s : Finset V) (P : Finset (Finset V)) : Prop where
  disjoint : Set.PairwiseDisjoint (P : Set (Finset V)) id
  sub : ∀ a ∈ P, a ⊆ s
  ne : ∀ a ∈ P, a.Nonempty
  cover : ∀ i ∈ s, ∃ a ∈ P, i ∈ a

structure Blocks (s I : Finset V) (P : Finset (Finset V)) : Prop where
  part : Partition s (pieces I P)
  separate : ∀ i ∈ I, ({i} : Finset V) ∉ P

omit [Fintype V] in
lemma left_piece (I : Finset V) (ha : a ∈ P) : a ∈ pieces I P := mem_union_left _ ha

omit [Fintype V] in
lemma atom_piece (P : Finset (Finset V)) (hi : i ∈ I) :
    ({i} : Finset V) ∈ pieces I P := mem_union_right _ (mem_image_of_mem _ hi)

omit [Fintype V] in
lemma piece_cases (ha : a ∈ pieces I P) : a ∈ P ∨ ∃ i ∈ I, ({i} : Finset V) = a :=
  (mem_union.mp ha).imp_right mem_image.mp

omit [Fintype V] in
lemma Partition.same (h : Partition s P) (ha : a ∈ P) (hb : b ∈ P) (hi : i ∈ a) (hj : i ∈ b) :
    a = b := by
  by_contra e
  exact disjoint_left.mp (h.disjoint ha hb e) hi hj

omit [Fintype V] in
lemma Partition.remove (h : Partition s P) (hh : H ⊆ P) :
  Partition (s \ H.biUnion id) (P \ H) := by
  refine ⟨fun a ha b hb => h.disjoint (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1,?_,
    fun a ha => h.ne a (mem_sdiff.mp ha).1,?_⟩
  · intro a ha i hi
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    refine mem_sdiff.mpr ⟨h.sub a ha hi,fun he => ?_⟩
    obtain ⟨b,hb,hj⟩ := mem_biUnion.mp he
    exact hna ((h.same ha (hh hb) hi hj).symm ▸ hb)
  · intro i hi
    obtain ⟨his,hn⟩ := mem_sdiff.mp hi
    obtain ⟨a,ha,hj⟩ := h.cover i his
    exact ⟨a,mem_sdiff.mpr ⟨ha,fun he => hn (mem_biUnion.mpr ⟨a,he,hj⟩)⟩,hj⟩

omit [Fintype V] in
lemma Blocks.collect (h : Blocks s I P) (e : Finset V → ℝ) :
    (∑ a ∈ pieces I P, e a) = (∑ i ∈ I, e {i}) + ∑ a ∈ P, e a := by
  have hd : Disjoint P (I.image fun i => ({i} : Finset V)) := by
    refine disjoint_left.mpr fun a ha h' => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact h.separate i hi ha
  rw [pieces,sum_union hd,add_comm]
  exact congrArg (· + ∑ a ∈ P, e a) (sum_image (fun i _ j _ he => singleton_inj.mp he))

omit [Fintype V] in
lemma Blocks.atom_sub (h : Blocks s I P) : I ⊆ s :=
  fun i hi => h.part.sub _ (atom_piece P hi) (mem_singleton_self i)

omit [Fintype V] in
lemma Blocks.drop (h : Blocks s I P) (hh : H ⊆ pieces I P) :
    Blocks (s \ H.biUnion id) (I.filter (fun i => ({i} : Finset V) ∉ H)) (P \ H) ∧
    pieces (I.filter (fun i => ({i} : Finset V) ∉ H)) (P \ H) = pieces I P \ H := by
  have he : pieces (I.filter (fun i => ({i} : Finset V) ∉ H)) (P \ H) = pieces I P \ H := by
    ext a
    simp only [pieces,mem_union,mem_sdiff,mem_image,mem_filter]
    constructor
    · rintro (⟨hp,hn⟩|⟨i,⟨hi,hn⟩,rfl⟩)
      · exact ⟨Or.inl hp,hn⟩
      · exact ⟨Or.inr ⟨i,hi,rfl⟩,hn⟩
    · rintro ⟨hp|⟨i,hi,rfl⟩,hn⟩
      · exact Or.inl ⟨hp,hn⟩
      · exact Or.inr ⟨i,⟨hi,hn⟩,rfl⟩
  refine ⟨⟨?_,fun i hi e => h.separate i (mem_filter.mp hi).1 (mem_sdiff.mp e).1⟩,he⟩
  rw [he]
  exact h.part.remove hh

end Rising.Soft
end
end


/-! ## BlockTag -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}

def tag (P : Finset (Finset V)) (a : Finset V) (x : V → ℕ) : ℕ :=
  if a ∈ P then (Countable.exists_injective_nat (a → ℕ)).choose (fun i => x i) else 0

lemma tag_eq (ha : a ∈ P) : tag P a x = tag P a y ↔ ∀ i ∈ a, x i = y i := by
  rw [tag,tag,if_pos ha,if_pos ha,(Countable.exists_injective_nat (a → ℕ)).choose_spec.eq_iff]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.2⟩

lemma tag_local (P : Finset (Finset V)) (a : Finset V) (u : ℕ → ℝ) :
    Local a (fun x => u (tag P a x)) := by
  intro x y he
  by_cases ha : a ∈ P
  · exact congrArg u ((tag_eq ha).mpr he)
  · simp [tag,ha]

lemma Partition.inj (h : Partition s P) (L : V → Finset ℕ) (σ : V → ℕ) :
    Set.InjOn (fun x a => tag P a x) (pin L s σ : Set (V → ℕ)) := by
  intro x hx y hy he
  ext i
  by_cases hi : i ∈ s
  · obtain ⟨a,ha,hj⟩ := h.cover i hi
    exact (tag_eq ha).mp (congrFun he a) i hj
  · exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm

lemma restrict_tags (hh : H ⊆ P) (hx : x ∈ pin L s σ) :
    Shift.restrict (pin L s σ) (tag P) H x = pin L (s \ H.biUnion id) x := by
  ext y
  simp only [Shift.restrict,mem_filter,pin]
  constructor
  · rintro ⟨⟨hy,he⟩,hh'⟩
    refine ⟨hy,fun i hi => ?_⟩
    by_cases his : i ∈ s
    · have hia : i ∈ H.biUnion id := by
        by_contra hn
        exact hi (mem_sdiff.mpr ⟨his,hn⟩)
      obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hia
      exact (tag_eq (hh ha)).mp (hh' a ha) _ hj
    · exact (he i his).trans ((mem_filter.mp hx).2 i his).symm
  · rintro ⟨hy,he⟩
    exact ⟨⟨hy,fun i hi => (he i (fun e => hi (mem_sdiff.mp e).1)).trans
      ((mem_filter.mp hx).2 i hi)⟩,fun a ha => (tag_eq (hh ha)).mpr (fun i hi =>
      he i (fun e => (mem_sdiff.mp e).2 (mem_biUnion.mpr ⟨a,ha,hi⟩)))⟩

lemma Partition.other (h : Partition s P) (ha : a ∈ P) (he : ∀ i, i ∉ a → x i = y i)
    (b : Finset V) (hb : b ≠ a) : tag P b x = tag P b y := by
  by_cases hb' : b ∈ P
  · exact (tag_eq hb').mpr fun j hj => he j (disjoint_left.mp (h.disjoint hb' ha hb) hj)
  · simp [tag,hb']

end Rising.Soft
end
end


/-! ## StrongSites -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}

lemma strong_sites (h : Regular G L B S r) (hσ : σ ∈ space L) (hs : I ⊆ s)
    (hf : ∀ a, Local a (F a)) :
    let μ := law G h.low
    let T := pin L s σ
    Shift.V μ T (fun x => ∑ i ∈ I, F {i} x) ≤
      r * ∑ i ∈ I, E μ T (fun x => F {i} x ^ 2) := by
  intro μ T
  let u := fun i c => if i ∈ I then F {i} (fun _ => c) else 0
  have hu (i : V) (x : V → ℕ) :
      u i (x i) = if i ∈ I then F {i} x else 0 := by
    unfold u
    split
    · exact hf {i} _ _ (by simp)
    · rfl
  have he (x : V → ℕ) : (∑ i ∈ s, u i (x i)) = ∑ i ∈ I, F {i} x := by
    simp only [hu,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  have hq (x : V → ℕ) : (∑ i ∈ s, u i (x i)^2) = ∑ i ∈ I, F {i} x ^ 2 := by
    simp only [hu,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  have hm := h.single s hσ u
  dsimp only at hm
  simp_rw [he,hq] at hm
  rw [E_sum] at hm
  exact hm

omit [Fintype V] in
lemma Blocks.outside (p : Blocks s I P) (hf : ∀ a, Local a (F a)) (a : Finset V) (ha : a ∈ P) :
    Off a (fun x => ∑ i ∈ I, F {i} x) := by
  intro x y he
  refine sum_congr rfl fun i hi => hf {i} x y (fun j hj => he j ?_)
  have hn : ({i} : Finset V) ≠ a := by rintro rfl; exact p.separate i hi ha
  exact disjoint_left.mp (p.part.disjoint (atom_piece P hi) (left_piece _ ha) hn) hj

lemma Blocks.bound (p : Blocks s I P) (h : Regular G L B S r)
    (hD : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D) (hσ : σ ∈ space L)
    (hw : ∀ a ∈ P, boundaryMass G B s a ≤ 1/4)
    (h₁ : ∀ i ∈ I, 2*r ≤ 1 + e {i}) (h₂ : ∀ a ∈ P, penalty r D * boundaryMass G B s a ≤ e a)
    (hf : ∀ a, Local a (F a)) :
    let μ := law G h.low
    let T := pin L s σ
    Shift.V μ T (fun x => ∑ a ∈ pieces I P, F a x) ≤
      E μ T (fun x => ∑ a ∈ pieces I P, (1+e a) * F a x ^ 2) := by
  intro μ T
  have hp : Weak G B s P := ⟨fun _ ha _ hb => p.part.disjoint
    (left_piece I ha) (left_piece I hb), fun _ ha => p.part.sub _ (left_piece _ ha),hw⟩
  have hv := hp.variance h hD hm hσ (fun a _ => hf a) (p.outside hf)
  have he (x : V → ℕ) := p.collect (fun a => F a x)
  simp_rw [he]
  rw [E_sum,p.collect]
  refine hv.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left (strong_sites h hσ p.atom_sub hf) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [E_smul]
    exact mul_le_mul_of_nonneg_right (h₁ i hi) (E_nonneg _ _ fun _ _ => sq_nonneg _)
  · refine sum_le_sum fun a ha => ?_
    rw [E_smul]
    exact mul_le_mul_of_nonneg_right (add_le_add_right (h₂ a ha) _) (E_nonneg _ _ fun _ _ => sq_nonneg _)

end Rising.Soft
end
end


/-! ## PinnedParts -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}

lemma forget {X Y : Type} [DecidableEq Y] {μ : Mass X} {T : Finset X} {x : X}
    {P H : Finset Y} {A : Y → X → ℕ} {e : Y → ℝ}
    (hh : H ⊆ P) (hx : x ∈ T) (he : ∀ i ∈ H, 0 ≤ e i)
    (hv : Shift.Diag μ (Shift.restrict T A H x) A (P \ H) e) :
    Shift.Diag μ (Shift.restrict T A H x) A P e := by
  intro u
  let U := Shift.restrict T A H x
  let g := fun z => ∑ i ∈ P, u i (A i z)
  let F := fun z => ∑ i ∈ P \ H, u i (A i z)
  let c := ∑ i ∈ H, u i (A i x)
  have hn : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩
  have h (z) (hz : z ∈ U) : g z - c = F z := by
    unfold g c F
    rw [← sum_sdiff hh,show (∑ i ∈ H, u i (A i z)) = ∑ i ∈ H, u i (A i x) from
      sum_congr rfl (fun i hi => congrArg _ ((mem_filter.mp hz).2 i hi)),add_sub_cancel_right]
  have v : Shift.V μ U g = Shift.V μ U F := by
    rw [← Shift.shift hn μ g c,Shift.V,Shift.V,E_congr _ _ (fun z hz => congrArg (· ^ 2) (h z hz)),
      E_congr _ _ h]
  refine v.le.trans ((hv u).trans (E_mono μ U fun z _ =>
    sum_le_sum_of_subset_of_nonneg sdiff_subset ?_))
  intro i hi hn
  exact mul_nonneg (he i (by by_contra hh; exact hn (mem_sdiff.mpr ⟨hi,hh⟩))) (sq_nonneg _)

lemma Blocks.inherit (p : Blocks s I P) (h : Regular G L B S r)
    (hD : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D) (σ : V → ℕ)
    (hw : ∀ a ∈ P, boundaryMass G B s a ≤ 1/4)
    (he : ∀ a ∈ pieces I P, 0 ≤ e a)
    (h₁ : ∀ i ∈ I, 2*r ≤ 1 + e {i}) (h₂ : ∀ a ∈ P, penalty r D * boundaryMass G B s a ≤ e a) :
    Shift.Hereditary (law G h.low) (pin L s σ) (tag (pieces I P)) (pieces I P)
      (fun a => 1+e a) := by
  intro H hh x hx
  refine forget hh hx (fun a ha => add_nonneg zero_le_one (he a (hh ha))) ?_
  obtain ⟨p',eq⟩ := p.drop hh
  rw [restrict_tags hh hx,← eq]
  intro u
  have hmono (a) := h.toSlack.mass_mono
    (sdiff_subset : s \ H.biUnion id ⊆ s) a
  have hp : 0 ≤ penalty r D := by have := h.posR; unfold penalty; positivity
  exact p'.bound (e := e) h hD hm (mem_filter.mp hx).1
    (fun a ha => (hmono a).trans (hw a (mem_sdiff.mp ha).1))
    (fun i hi => h₁ i (mem_filter.mp hi).1)
    (fun a ha => (mul_le_mul_of_nonneg_left (hmono a) hp).trans (h₂ a (mem_sdiff.mp ha).1))
    (fun a => tag_local (pieces I P) a (u a))

end Rising.Soft
end
end


/-! ## PartsControl -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}

def expense (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (r D : ℝ) (s : Finset V) (P : Finset (Finset V)) (a : Finset V) :=
  if a ∈ P then penalty r D * boundaryMass G B s a else 2*r

lemma Blocks.control (p : Blocks s I P) (h : Regular G L B S r)
    (hD : 0 ≤ D) (hσ : σ ∈ space L) (hw : ∀ a ∈ P, boundaryMass G B s a ≤ 1/4) :
    Shift.Control (law G h.low) (pin L s σ) (tag (pieces I P)) (pieces I P)
      (expense G B r D s P) := by
  intro a ha v hv g hg he
  let T := pin L s σ
  have hm (x) (hx : x ∈ T) (y) (hy : y ∈ T) (h' : ∀ j, j ∉ a → x j = y j) : g x = g y :=
    he x hx y hy (p.part.other ha h')
  rcases piece_cases ha with h₀ | ⟨i,hi,rfl⟩
  · have hh := weak_control h.toSlack (p.part.sub a ha) (hw a h₀)
      (tag_local _ _ v) hv hg hm
    refine hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (E_nonneg _ _ hv)) (E_nonneg _ _ hg))
    rw [expense,if_pos h₀]
    have hp : 4 ≤ 3*penalty r D := by
      unfold penalty; nlinarith [mul_nonneg h.posR.le hD]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hp (h.toSlack.cost s a)])
      (Real.add_one_le_exp _)
  · let u := fun c => v (tag (pieces I P) {i} (fun _ => c))
    have heq (x : V → ℕ) : v (tag (pieces I P) {i} x) = u (x i) :=
      tag_local _ _ _ _ _ (by simp)
    simp_rw [heq] at hv ⊢
    have hh := dom_pinned h.toSlack s hσ i (p.atom_sub hi) u hv g hg
      (fun x hx y hy he => hm x hx y hy fun j hj => he j (by simpa using hj))
    refine hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (E_nonneg _ _ hv)) (E_nonneg _ _ hg))
    rw [expense,if_neg (p.separate i hi)]
    have ht : degree G B s i / S ≤ r-1 := (div_le_iff₀ h.pos).mpr (h.scaleLive s i)
    exact Real.exp_le_exp.mpr (by linarith only [h.posR,ht])
end Rising.Soft
end
end


/-! ## BlockProjection -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}

def fraction (r : ℝ) := 1/(2*r+2)

def minimumRate (r : ℝ) := fraction r ^ 2 / 32

def partRate (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (r D : ℝ) (s : Finset V) (P : Finset (Finset V)) (a : Finset V) :=
  rate (fraction r) (expense G B r D s P a)

lemma fraction_bounds (hr : 1 ≤ r) : 0 < fraction r ∧ fraction r < 1 := by
  have h : 1 < 2*r+2 := by linarith
  exact ⟨one_div_pos.mpr (zero_lt_one.trans h),(div_lt_iff₀ (zero_lt_one.trans h)).mpr (by linarith)⟩

lemma minimum_pos (hr : 1 ≤ r) : 0 < minimumRate r := by
  have := (fraction_bounds hr).1
  unfold minimumRate
  positivity

lemma penalty_ge (hr : 1 ≤ r) (hd : 0 ≤ D) : 4 ≤ penalty r D := by
  unfold penalty
  nlinarith [mul_nonneg (zero_le_one.trans hr) hd]

theorem Blocks.projection (p : Blocks s I P) (h : Regular G L B S r)
    (hD : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D) (hσ : σ ∈ space L)
    (hw : ∀ a ∈ P, penalty r D * boundaryMass G B s a ≤ 1) :
    Shift.Fractional (law G h.low) (pin L s σ) (tag (pieces I P)) (pieces I P)
      (partRate G B r D s P) := by
  have hsmall (a) (ha : a ∈ P) : boundaryMass G B s a ≤ 1/4 := by
    linarith only [hw a ha,mul_le_mul_of_nonneg_right
      (penalty_ge h.unit hD) (h.toSlack.cost s a)]
  have he (a) (_ : a ∈ pieces I P) : 0 ≤ expense G B r D s P a := by
    unfold expense
    split
    · exact mul_nonneg (by linarith [penalty_ge h.unit hD]) (h.toSlack.cost s a)
    · have := h.posR
      positivity
  obtain ⟨hk,hk'⟩ := fraction_bounds h.unit
  refine Shift.projection (pin_ne hσ _) (p.part.inj _ _) hk hk' he ?_
    (p.control h hD hσ hsmall) (p.inherit h hD hm σ hsmall he ?_ ?_)
  · intro a _
    rw [fraction,one_div,one_div,inv_inv]
    unfold expense
    split_ifs with ha
    · linarith [hw a ha,h.unit]
    · linarith
  · intro i hi
    rw [expense,if_neg (p.separate i hi)]
    linarith
  · intro a ha
    rw [expense,if_pos ha]

end Rising.Soft
end
end


/-! ## SoftBudget -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}

def Pays (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ)
    (J : V → (V → ℕ) → ℝ) (s : Finset V) (σ : V → ℕ) (k : V → ℝ) :=
  ent μ (pin L s σ) f ≤ ∑ i ∈ s, k i * E μ (pin L s σ) (J i)

def saving (C : Finset V → V → ℝ) (s : Finset V) (j : V) (a : Finset V) :=
  C s j - if j ∈ a then 0 else C (s \ a) j

def Saves (C : Finset V → V → ℝ) (s : Finset V) (P : Finset (Finset V))
    (e : Finset V → ℝ) :=
  ∀ j ∈ s, C s j ≤ ∑ a ∈ P, e a * saving C s j a

omit [Fintype V] in
lemma Saves.column (hs : Saves C s P e) (hj : j ∈ s) :
    (∑ a ∈ P, e a * (if j ∈ a then 0 else C (s \ a) j)) ≤
      ((∑ a ∈ P, e a) - 1) * C s j := by
  have h := hs j hj
  simp only [saving,mul_sub,sum_sub_distrib,← sum_mul] at h
  linarith only [h]

omit [Fintype V] in
lemma Saves.heavy (hs : Saves C s P e) (hp : Partition s P)
    (hpos : ∀ u i, 0 < C u i) (hr : ∀ a ∈ P, 0 < e a)
    (hP : 1 < P.card) : 1 < ∑ a ∈ P, e a := by
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp hP
  obtain ⟨j,hj⟩ := hp.ne b hb
  have hn : j ∉ a := disjoint_left.mp (hp.disjoint hb ha hab.symm) hj
  have hc : 0 < ∑ a ∈ P, e a * (if j ∈ a then 0 else C (s \ a) j) := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun a ha => mul_nonneg (hr a ha).le
      (ite_nonneg le_rfl (hpos _ _).le)) ha)
    rw [if_neg hn]
    exact mul_pos (hr a ha) (hpos _ _)
  exact sub_pos.mp (pos_of_mul_pos_left (hc.trans_le (hs.column (hp.sub b hb hj))) (hpos _ _).le)

lemma average {K : V → ℝ} {Y : Type} [DecidableEq Y] (H : (V → ℕ) → Y)
    (h : ∀ x ∈ pin L s σ,
      let T := (pin L s σ).filter fun y => H y = H x
      ent μ T f ≤ ∑ i ∈ a, K i * E μ T (J i)) :
    ent μ (pin L s σ) f - ent μ (pin L s σ) (given μ (pin L s σ) H f) ≤
      ∑ i ∈ a, K i * E μ (pin L s σ) (J i) := by
  let T := pin L s σ
  rw [total_entropy]
  calc
    _ ≤ E μ T (fun x => ∑ i ∈ a, K i * given μ T H (J i) x) := E_mono μ _ h
    _ = ∑ i ∈ a, K i * E μ T (given μ T H (J i)) :=
      (weighted_mean μ T a K (fun i => given μ T H (J i))).symm
    _ = _ := by simp only [T,E_given]


lemma tag_fiber (ha : a ∈ P) (hx : x ∈ pin L s σ) :
    (pin L s σ).filter (fun y => tag P a y = tag P a x) = pin L (s \ a) x := by
  have he := restrict_tags (singleton_subset_iff.mpr ha) hx
  simpa [Shift.restrict] using he

end Rising.Soft
end
end


/-! ## SoftStep -/
section
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}

theorem delete_parts (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) (hj' : ∀ i, ∀ x ∈ space L, 0 ≤ J i x)
    (hpart : Partition s P) (hP : 1 < P.card)
    (hEI : Shift.Fractional μ (pin L s σ) (tag P) P e)
    (hr : ∀ a ∈ P, 0 < e a) (hpos : ∀ u i, 0 < C u i) (hdrop : Saves C s P e)
    (ih : ∀ a ∈ P, ∀ τ ∈ pin L s σ, Pays μ L f J (s \ a) τ (C (s \ a))) :
    Pays μ L f J s σ (C s) := by
  unfold Pays
  let T := pin L s σ
  let d := fun j => E μ T (J j)
  let p := fun a => ent μ T (given μ T (tag P a) f)
  have hv (a) (ha : a ∈ P) :
      ent μ T f - p a ≤ ∑ j ∈ s, (if j ∈ a then 0 else C (s \ a) j) * d j := by
    have hm : ent μ T f - p a ≤ ∑ j ∈ s \ a, C (s \ a) j * d j :=
      average (tag P a) (fun τ hτ => by rw [tag_fiber ha hτ]; exact ih a ha τ hτ)
    refine hm.trans_eq ?_
    rw [show s \ a = s.filter (fun j => j ∉ a) from by ext; simp,sum_filter]
    exact sum_congr rfl fun j _ => by by_cases hj : j ∈ a <;> simp [hj]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hdrop.heavy hpart hpos hr hP))
  calc
    _ ≤ ∑ a ∈ P, e a * (ent μ T f - p a) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
      exact sub_le_sub_left (hEI f hf) _
    _ ≤ ∑ a ∈ P, e a * ∑ j ∈ s, (if j ∈ a then 0 else C (s \ a) j) * d j :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hv a ha) (hr a ha).le
    _ = ∑ j ∈ s, (∑ a ∈ P, e a * (if j ∈ a then 0 else C (s \ a) j)) * d j := by
      simp_rw [mul_sum,← mul_assoc,sum_mul]; rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdrop.column hj)
        (E_nonneg _ _ (fun _ hx => hj' j _ (mem_filter.mp hx).1))

omit [Fintype V] [DecidableEq V] in
lemma Partition.many (hp : Partition s P) (hs : m < s.card) (ha : ∀ a ∈ P, a.card ≤ m) :
    1 < P.card := by
  have ht : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := ht
  obtain ⟨a,h,hj⟩ := hp.cover i hi
  by_contra! hn
  have he := card_eq_one.mp (le_antisymm hn (card_pos.mpr ⟨a,h⟩))
  obtain ⟨b,rfl⟩ := he
  have hsub : s ⊆ b := by
    intro j hj
    obtain ⟨c,hc,hj'⟩ := hp.cover j hj
    rwa [mem_singleton.mp hc] at hj'
  exact hs.not_ge ((card_le_card hsub).trans (ha b (mem_singleton_self _)))

end Rising.Soft
end
end


/-! ## Drop -/
section
open Finset Real
noncomputable section
namespace Rising.Reduction
variable {X : Type} {P : Finset X} {A t c d u W : ℝ} {r p y : X → ℝ}

private lemma exp_drop {a b : ℝ} (h : b ≤ a) (h' : a - b ≤ 1) :
    ((a - b) / 2) * exp a ≤ exp a - exp b := by
  have h0 : 1 ≤ (1 - (a - b) / 2) * exp (a - b) := by
    refine le_trans (b := (1 - (a - b) / 2) * (a - b + 1)) ?_
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  have he := mul_le_mul_of_nonneg_right h0 (exp_pos b).le
  rw [mul_assoc, ← exp_add, sub_add_cancel] at he
  linarith


lemma linear_drop (hc : 0 < c) (hA : 0 ≤ A) (hr : ∀ a ∈ P, c ≤ r a)
    (hp : ∀ a ∈ P, 0 ≤ p a ∧ p a ≤ 1)
    (hy : ∀ a ∈ P, y a ≤ A * exp (t - p a)) :
    (c/2 * ∑ a ∈ P, p a) * (A * exp t) ≤ ∑ a ∈ P, r a * (A * exp t - y a) := by
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun a ha => ?_
  have h₁ := exp_drop (a := t) (b := t-p a) (sub_le_self t (hp a ha).1)
    (by linarith [(hp a ha).2])
  rw [sub_sub_cancel] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hA
  have hn := mul_nonneg (div_nonneg (hp a ha).1 (by norm_num : (0:ℝ) ≤ 2)) (exp_pos t).le
  have h₃ : 0 ≤ A * exp t - y a := by linarith only [hy a ha,h₂,mul_nonneg hA hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr a ha) h₃)
  linarith only [mul_le_mul_of_nonneg_left h₂ hc.le,mul_le_mul_of_nonneg_left (hy a ha) hc.le]

def slope (c : ℝ) := 32/c

lemma sqrt_decrease (hc : 0 < c) (hp : 0 ≤ d) (hu : d ≤ u)
    (hlim : slope c ^ 2 * d ≤ 1) :
    0 ≤ slope c * (sqrt u - sqrt (u-d)) ∧ slope c * (sqrt u - sqrt (u-d)) ≤ 1 := by
  have hm := mul_nonneg (show 0 ≤ slope c by unfold slope; positivity)
    (sub_nonneg.mpr (sqrt_le_sqrt (sub_le_self u hp)))
  refine ⟨hm,?_⟩
  have hh : (sqrt u - sqrt (u-d))^2 ≤ d := by
    nlinarith only [sq_sqrt (hp.trans hu),sq_sqrt (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right (sqrt_le_sqrt (sub_le_self u hp)) (sqrt_nonneg (u-d))]
  have h := (mul_le_mul_of_nonneg_left hh (sq_nonneg (slope c))).trans hlim
  rw [← mul_pow] at h
  nlinarith

lemma sqrt_total (hp : ∀ a ∈ P, 0 ≤ p a) (hs : (∑ a ∈ P, p a) = W) :
    sqrt W ≤ 2 * ∑ a ∈ P, (sqrt W - sqrt (W-p a)) := by
  have hw : 0 ≤ W := (sum_nonneg hp).trans_eq hs
  rcases hw.eq_or_lt with h|h
  · rw [← h,sqrt_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun a ha => by rw [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (hp a ha))]; simp)
  have hh (a) (ha : a ∈ P) :
      p a ≤ 2 * sqrt W * (sqrt W - sqrt (W-p a)) := by
    have h₀ := (single_le_sum hp ha).trans_eq hs
    nlinarith only [sq_nonneg (sqrt W - sqrt (W-p a)),sq_sqrt hw,sq_sqrt (sub_nonneg.mpr h₀)]
  have ht := sum_le_sum hh
  rw [hs,← mul_sum] at ht
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr h)
  nlinarith only [ht,sq_sqrt hw]
end Rising.Reduction
end
end


/-! ## RootDrop -/
section
open Finset Real
noncomputable section
namespace Rising.Reduction
variable {X : Type} {P : Finset X} {A t c d u W : ℝ} {r p y : X → ℝ}

def curved (A c W : ℝ) := A * exp (slope c * sqrt W)

theorem root_drop (hc : 0 < c) (hA : 0 ≤ A) (hr : ∀ a ∈ P, c ≤ r a)
    (hp : ∀ a ∈ P, 0 ≤ p a) (hlim : ∀ a ∈ P, slope c ^ 2 * p a ≤ 1)
    (hs : (∑ a ∈ P, p a) = W)
    (hy : ∀ a ∈ P, y a ≤ curved A c (W-p a)) :
    8 * sqrt W * curved A c W ≤ ∑ a ∈ P, r a * (curved A c W - y a) := by
  let t := slope c * sqrt W
  let u := fun a => slope c * (sqrt W - sqrt (W-p a))
  have hv := linear_drop (t := t) (p := u) (y := y) hc hA hr
    (fun a ha => sqrt_decrease hc (hp a ha) ((single_le_sum hp ha).trans_eq hs) (hlim a ha))
    (fun a ha => (hy a ha).trans_eq (by unfold curved u t; ring_nf))
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA (exp_pos _).le)) hv
  unfold u
  rw [← mul_sum,← mul_assoc,show c/2 * slope c = 16 by unfold slope; field_simp; norm_num]
  linarith only [sqrt_total hp hs]

lemma curved_mono (hA : 0 ≤ A) (hc : 0 < c) (h : u ≤ W) : curved A c u ≤ curved A c W :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt h) (by unfold slope; positivity))) hA

lemma curved_ge (hA : 0 ≤ A) (hc : 0 < c) (u : ℝ) : A ≤ curved A c u :=
  le_mul_of_one_le_right hA (one_le_exp_iff.mpr (mul_nonneg
    (by unfold slope; positivity) (sqrt_nonneg _)))

end Rising.Reduction
end
end


/-! ## SoftSingleton -/
section
open Rising.Reduction
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}

lemma step {rates : V → ℝ} (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) (hj' : ∀ i, ∀ x ∈ space L, 0 ≤ J i x)
    (hEI : EI μ (pin L s σ) s rates)
    (hr : ∀ i ∈ s, 0 ≤ rates i) (hR : 1 < ∑ i ∈ s, rates i)
    (hdrop : ∀ j ∈ s, ∑ i ∈ s.erase j, rates i * C (s.erase i) j ≤
      ((∑ i ∈ s, rates i) - 1) * C s j)
    (ih : ∀ i ∈ s, ∀ τ ∈ pin L s σ, Pays μ L f J (s.erase i) τ (C (s.erase i))) :
    Pays μ L f J s σ (C s) := by
  unfold Pays
  let T := pin L s σ
  let e := fun j => E μ T (J j)
  let p := fun i : V => ent μ T (given μ T (fun x => x i) f)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hR)
  calc
    _ ≤ ∑ i ∈ s, rates i * (ent μ T f - p i) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
      exact sub_le_sub_left (hEI f hf) _
    _ ≤ ∑ i ∈ s, rates i * ∑ j ∈ s.erase i, C (s.erase i) j * e j :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (average (fun y => y i) (fun τ hτ => by
          rw [pin_erase hτ i]; exact ih i hi τ hτ)) (hr i hi)
    _ = ∑ j ∈ s, (∑ i ∈ s.erase j, rates i * C (s.erase i) j) * e j := by
      simp_rw [mul_sum, ← mul_assoc, sum_mul]
      refine sum_comm' fun i j => ?_
      simp only [mem_erase]
      tauto
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdrop j hj) (E_nonneg μ _ fun _ hx => hj' j _ (mem_filter.mp hx).1)



def fast (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (S c : ℝ) (s : Finset V) (j : V) := curved 1 c (degree G B s j / S)

omit [Fintype V] [DecidableEq V] in
lemma fast_ge (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (S : ℝ) (hc : 0 < c) (s : Finset V) (j : V) : 1 ≤ fast G B S c s j :=
  curved_ge zero_le_one hc _

omit [DecidableEq V] in
lemma fast_le (h : Regular G L B S r) (hc : 0 < c) (s : Finset V) (j : V) :
    fast G B S c s j ≤ curved 1 c (r-1) :=
  curved_mono zero_le_one hc ((div_le_iff₀ h.pos).mpr (h.scaleLive s j))

omit [DecidableEq V] in
lemma power_nonneg (h : Slack G L B S) (i j : V) : 0 ≤ power G B i j := by
  unfold power; split
  · exact sub_nonneg.mpr (h.high _)
  · exact le_rfl

omit [DecidableEq V] in
lemma power_le (h : Slack G L B S) (i j : V) : power G B i j ≤ 1 := by
  unfold power; split
  · exact sub_le_self _ (h.low _).le
  · exact zero_le_one

omit [Fintype V] in
lemma degree_erase (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (hi : i ∈ s) (j : V) :
    degree G B (s.erase i) j = degree G B s j - power G B j i := by
  rw [degree_eq,degree_eq,eq_sub_iff_add_eq,sum_erase_add _ _ hi]

end Rising.Soft
end
end


/-! ## FastStep -/
section
open Rising.Reduction
open Real (sqrt)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}

lemma fast_drop {R : V → ℝ} (h : Slack G L B S) (hc : 0 < c)
    (hlarge : slope c ^ 2 ≤ S) (hr : ∀ i ∈ s, c ≤ R i) (hj : j ∈ s) :
    8 * sqrt (degree G B s j/S) * fast G B S c s j ≤
      ∑ i ∈ s.erase j, R i * (fast G B S c s j - fast G B S c (s.erase i) j) := by
  let p := fun i => power G B j i / S
  have ht : (∑ i ∈ s.erase j, p i) = degree G B s j / S := by
    unfold p
    rw [← sum_div,degree_eq,← sum_erase_add _ (power G B j) hj]
    simp [show power G B j j = 0 by simp [power]]
  have hlim (i) (_ : i ∈ s.erase j) : slope c ^ 2 * p i ≤ 1 := by
    unfold p
    rw [← mul_div_assoc,div_le_iff₀ h.pos,one_mul]
    exact (mul_le_of_le_one_right (sq_nonneg _) (power_le h _ _)).trans hlarge
  refine root_drop hc zero_le_one (fun i hi => hr i (mem_of_mem_erase hi))
    (fun i _ => div_nonneg (power_nonneg h _ _) h.pos.le) hlim ht ?_
  intro i hi
  rw [fast,degree_erase G B (mem_of_mem_erase hi) j,sub_div]

lemma fast_step {r : V → ℝ} (h : Slack G L B S) (hc : 0 < c)
    (hlarge : slope c ^ 2 ≤ S)
    (hs : 1 < s.card) (hr : ∀ i ∈ s, c ≤ r i)
    (hl : ∀ i ∈ s, 1 - r i ≤ 8 * sqrt (degree G B s i/S)) :
    1 < ∑ i ∈ s, r i ∧ ∀ j ∈ s,
      ∑ i ∈ s.erase j, r i * fast G B S c (s.erase i) j ≤
        ((∑ i ∈ s, r i) - 1) * fast G B S c s j := by
  have hstep (j : V) (hj : j ∈ s) :
      ∑ i ∈ s.erase j, r i * fast G B S c (s.erase i) j ≤
        ((∑ i ∈ s, r i) - 1) * fast G B S c s j := by
    have h := (mul_le_mul_of_nonneg_right (hl j hj)
      (show 0 ≤ fast G B S c s j from (zero_le_one.trans (fast_ge G B S hc _ _)))).trans
        (fast_drop h hc hlarge hr hj)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
    rw [← sum_erase_add s r hj]
    linarith only [h]
  refine ⟨?_, hstep⟩
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp hs
  have hpos : 0 < ∑ k ∈ s.erase j, r k * fast G B S c (s.erase k) j :=
    sum_pos (fun k hk => mul_pos (hc.trans_le (hr k (mem_of_mem_erase hk))) (zero_lt_one.trans_le (fast_ge G B S hc _ _)))
      ⟨i, mem_erase.mpr ⟨hij, hi⟩⟩
  exact sub_pos.mp (pos_of_mul_pos_left (hpos.trans_le (hstep j hj)) (zero_le_one.trans (fast_ge G B S hc _ _)))

end Rising.Soft
end
end


/-! ## HighEntropy -/
section
open Rising.Reduction
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}

def oneSite (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ)
    (i : V) (x : V → ℕ) := ent μ (pin L {i} x) f

lemma one_nn (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x) (i : V) (x : V → ℕ) :
    0 ≤ oneSite μ L f i x := ent_nonneg _ _ fun _ hx => hf _ (mem_filter.mp hx).1

lemma pay_mono (hj : ∀ i, ∀ x ∈ space L, 0 ≤ J i x)
    {v w : V → ℝ} (h : Pays μ L f J s σ v) (hle : ∀ i ∈ s, v i ≤ w i) :
    Pays μ L f J s σ w :=
  le_trans h (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hle i hi) (E_nonneg μ _ fun _ hx => hj i _ (mem_filter.mp hx).1))

lemma single_base (μ : Mass (V → ℕ)) (hσ : σ ∈ space L) (hs : s.card ≤ 1) (f : (V → ℕ) → ℝ) :
    Pays μ L f (oneSite μ L f) s σ (fun _ => 1) := by
  unfold Pays
  rcases s.eq_empty_or_nonempty with h|h
  · subst s
    rw [pin_self hσ]
    simp only [ent,E,Z,sum_singleton,sum_empty,mul_div_cancel_left₀ _ (μ.pos σ).ne',sub_self,le_refl]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr h))
    rw [sum_singleton,one_mul]
    exact le_of_eq ((E_const μ _ (pin_ne hσ _) _).symm.trans
      (E_congr _ _ (fun x hx => by rw [oneSite,pin_swap hx])))

def ceilingScale (r : ℝ) := slope (minimumRate r)^2

def highCost (r : ℝ) := curved 1 (minimumRate r) (r-1)

theorem high (h : Regular G L B S r) (hl : ceilingScale r ≤ S)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (s : Finset V) (hσ : σ ∈ space L) :
    let μ := law G h.low
    Pays μ L f (oneSite μ L f) s σ (fun _ => highCost r) := by
  intro μ
  let c := minimumRate r
  let C := fast G B S c
  obtain ⟨q,hq⟩ := palette L
  have hc := minimum_pos h.unit
  have hj (j) (x) (_ : x ∈ space L) := one_nn μ hf j x
  refine pay_mono hj (v := C s) ?_ (fun j _ => fast_le h hc s j)
  induction s using Finset.strongInductionOn generalizing σ with
  | _ s ih =>
    rcases le_or_gt s.card 1 with hs|hs
    · exact pay_mono hj (single_base μ hσ hs f) (fun i _ => fast_ge G B S hc s i)
    let R := fun i => rate (fraction r) (degree G B s i / S)
    have hr (i) (_ : i ∈ s) : c ≤ R i := le_max_left _ _
    have hy (i) (_ : i ∈ s) : 1-R i ≤ 8*Real.sqrt (degree G B s i / S) :=
      sub_le_comm.mp (le_max_right _ _)
    obtain ⟨ht,hdrop⟩ := fast_step h.toSlack hc hl hs hr hy
    have hm (i) : totalDeg G B i / S ≤ 1 / fraction r - 1 := by
      rw [fraction,one_div,one_div,inv_inv]
      exact ((div_le_iff₀ h.pos).mpr (h.scale i)).trans (by linarith [h.unit])
    obtain ⟨hk,hk'⟩ := fraction_bounds h.unit
    exact step (C := C) (fun _ hx => hf _ (mem_filter.mp hx).1) hj
      (local_ei hk hk' h.toSlack hq hm s hσ) (fun i hi => hc.le.trans (hr i hi)) ht hdrop
      (fun i hi _ hx => ih _ (erase_ssubset hi) (mem_filter.mp hx).1)
end Rising.Soft
end
end


/-! ## Tuning -/
section
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}

structure Scale (r D : ℝ) where
  k : ℕ
  τ : ℝ
  γ : ℝ
  J : ℝ
  one : 1 ≤ k
  tau : 0 < τ
  gamma : 0 < γ
  linear : 0 < J
  limit : penalty r D * τ ≤ 1
  curve : slope (minimumRate r)^2 * (penalty r D * τ) ≤ 1
  large : 2 ≤ minimumRate r * k
  spare : 2 * ((k:ℝ)*k*γ) ≤ τ
  small : J * ((k:ℝ)*k*γ) ≤ 1
  middle : 4 ≤ minimumRate r * J * τ

def select (hr : 1 ≤ r) (hd : 0 ≤ D) : Scale r D :=
  let c := minimumRate r
  let k := ⌈2/c⌉₊ + 1
  let τ := 1/((slope c ^ 2 + 1)*penalty r D)
  let J := 4/(c*τ)
  let γ := min (τ/2) (1/J) / ((k:ℝ)*k)
  have hc : 0 < c := minimum_pos hr
  have hp : 0 < penalty r D := lt_of_lt_of_le (by norm_num) (penalty_ge hr hd)
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
  have ht : 0 < τ := by unfold τ; positivity
  have hj : 0 < J := by unfold J; positivity
  have he : (k:ℝ)*k*γ = min (τ/2) (1/J) := mul_div_cancel₀ _ (by positivity)
  have hv : penalty r D * τ = 1/(slope c ^ 2 + 1) := by unfold τ; field_simp
  { k := k, τ := τ, γ := γ, J := J
    one := Nat.le_add_left _ _
    tau := ht
    gamma := by unfold γ; positivity
    linear := hj
    limit := by rw [hv]; exact div_le_self zero_le_one (by nlinarith [sq_nonneg (slope c)])
    curve := by
      rw [hv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      change slope c ^ 2 * 1 ≤ 1*(slope c ^ 2+1)
      linarith
    large := by
      have hh : 2/c ≤ (k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp hh
    spare := by rw [he]; linarith only [min_le_left (τ/2) (1/J)]
    small := by
      rw [he,mul_comm]
      exact (le_div_iff₀ hj).mp (min_le_right _ _)
    middle := by
      change 4 ≤ c * (4/(c*τ)) * τ
      field_simp
      exact le_rfl }
end Rising.Soft
end
end


/-! ## StrongGraph -/
section
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

def strong (G : SimpleGraph V) (B : Sym2 V → ℝ) (γ : ℝ) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ γ < 1 - B s(i,j)
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm,by rw [show s(j,i) = s(i,j) from Sym2.eq_swap]; exact h.2⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance strong_dec (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (γ : ℝ) :
    DecidableRel (strong G B γ).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj i j ∧ γ < 1 - B s(i,j)))

def capped (B : Sym2 V → ℝ) (γ : ℝ) (e : Sym2 V) := 1 - min (1-B e) γ

def incident (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (γ : ℝ)
    (s a : Finset V) := flux G (capped B γ) a s

omit [Fintype V] [DecidableEq V] in
lemma capped_le (h : ∀ e, B e ≤ 1) (hg : 0 < γ) (e : Sym2 V) : capped B γ e ≤ 1 :=
  sub_le_self _ (le_min (sub_nonneg.mpr (h e)) hg.le)

omit [Fintype V] [DecidableEq V] in
lemma capped_degree (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (γ : ℝ) (s : Finset V) (i : V) : degree G (capped B γ) s i ≤ degree G B s i := by
  refine sum_le_sum fun j _ => ?_
  simp only [capped,sub_sub_cancel,min_le_iff,le_refl,true_or]

omit [Fintype V] [DecidableEq V] in
lemma incident_mono (h : ∀ e, B e ≤ 1) (hg : 0 < γ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hu : u ⊆ s) (ha : a ⊆ b) :
    incident G B γ u a ≤ incident G B γ s b :=
  le_trans (flux_mono (capped_le h hg) hu G a) (sum_le_sum fun j _ =>
    degree_mono (capped_le h hg) ha G j)

omit [DecidableEq V] in
lemma incident_nn (h : Slack G L B S) (hg : 0 < γ) (s a : Finset V) :
    0 ≤ incident G B γ s a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sub_nonneg.mpr (capped_le h.high hg _)

omit [DecidableEq V] in
lemma incident_cap (h : Slack G L B S) (hm : ∀ i, totalDeg G B i ≤ D)
    (γ : ℝ) (s a : Finset V) : incident G B γ s a ≤ (a.card:ℝ)*D := by
  rw [incident,flux_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => (capped_degree G B γ s i).trans ((h.mono s i).trans (hm i))

omit [DecidableEq V] in
lemma strong_degree (h : Slack G L B S) (hm : ∀ i, totalDeg G B i ≤ D) (hg : 0 < γ) :
    (strong G B γ).maxDegree ≤ ⌈D/γ⌉₊ := by
  refine (strong G B γ).maxDegree_le_of_forall_degree_le _ ?_
  intro i
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ((le_div_iff₀ hg).mpr ?_) (Nat.le_ceil (D/γ))
  let H := strong G B γ
  have hsub : H.neighborFinset i ⊆ G.neighborFinset i :=
    fun j hj => (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hj).1
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← nsmul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum (fun j hj => ((H.mem_neighborFinset i j).mp hj).2.le))
    ((sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => sub_nonneg.mpr (h.high _))).trans (hm i))
end Rising.Soft
end
end


/-! ## Capped -/
section
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

omit [Fintype V] [DecidableEq V] in
lemma capped_flux (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (hg : 0 < γ)
    (ha : a.card ≤ k) (hb : b.card ≤ k) :
    flux G (capped B γ) a b ≤ (k:ℝ)*k*γ := by
  have h (i : V) : degree G (capped B γ) a i ≤ (k:ℝ)*γ := by
    refine le_trans (b := ∑ _ ∈ a.filter (G.Adj i), γ) (sum_le_sum fun j _ => ?_) ?_
    · rw [capped,sub_sub_cancel]; exact min_le_right _ _
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans ha)) hg.le
  refine (sum_le_sum (s := b) (fun i _ => h i)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)

omit [Fintype V] in
lemma unchanged (h : Closed (strong G B γ) s a) (hb : b ⊆ s \ a) :
    flux G (capped B γ) a b = flux G B a b := by
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  obtain ⟨hia,hg⟩ := mem_filter.mp hi
  have hw : 1-B s(j,i) ≤ γ := by
    by_contra! he
    exact separated h i hia j (hb hj) ((show (strong G B γ).Adj j i from ⟨hg,he⟩).symm)
  rw [capped,sub_sub_cancel,min_eq_left hw]

omit [Fintype V] in
lemma incident_decomp (h : Closed (strong G B γ) s a) (ha : a ⊆ s) :
    boundaryMass G B s a + flux G (capped B γ) a a = incident G B γ s a := by
  rw [boundaryMass,← unchanged h Subset.rfl,incident,flux,flux,flux,sum_sdiff ha]

lemma outer_bound (h : Slack G L B S) (hg : 0 < γ)
    (ha : Closed (strong G B γ) s a) (hs : a ⊆ s) :
    boundaryMass G B s a ≤ incident G B γ s a := by
  rw [← incident_decomp ha hs]
  exact le_add_of_nonneg_right (incident_nn h hg _ _)

omit [Fintype V] in
lemma flux_reduce (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (hb : b ⊆ s \ a) :
    boundaryMass G B (s \ b) a = boundaryMass G B s a - flux G B a b := by
  rw [boundaryMass,boundaryMass,show ((s \ b) \ a) = ((s \ a) \ b) by ext; simp; tauto]
  exact eq_sub_iff_add_eq.mpr (sum_sdiff hb)

omit [Fintype V] in
lemma incident_reduce (h : Closed (strong G B γ) s a) (hb : b ⊆ s \ a) :
    incident G B γ (s \ b) a = incident G B γ s a - flux G B a b := by
  rw [← unchanged h hb]
  exact eq_sub_iff_add_eq.mpr (sum_sdiff (hb.trans sdiff_subset))
end Rising.Soft
end
end


/-! ## Cells -/
section
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

namespace Scale

def cell (M : Scale r D) (G : SimpleGraph V) (B : Sym2 V → ℝ) (s : Finset V) (j : V) :=
  part (strong G B M.γ) s j

def light (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s a : Finset V) : Prop := a.card ≤ M.k ∧ incident G B M.γ s a ≤ M.τ

instance decLight (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s a : Finset V) : Decidable (M.light G B s a) := by unfold light; infer_instance

def weak (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s : Finset V) := (s.image (M.cell G B s)).filter (M.light G B s)

def sites (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s : Finset V) := s.filter fun j => ¬ M.light G B s (M.cell G B s j)

def parts (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s : Finset V) := pieces (M.sites G B s) (M.weak G B s)

omit [Fintype V] [DecidableRel G.Adj] in
lemma cell_sub (M : Scale r D) (G : SimpleGraph V) (B : Sym2 V → ℝ) (s : Finset V) (j : V) :
    M.cell G B s j ⊆ s := Cluster.sub _ _ _

omit [Fintype V] [DecidableRel G.Adj] in
lemma cell_mem (M : Scale r D) (G : SimpleGraph V) (B : Sym2 V → ℝ) (hj : j ∈ s) :
    j ∈ M.cell G B s j := Cluster.self _ hj

omit [Fintype V] in
lemma weak_eq (ha : a ∈ M.weak G B s) (hi : i ∈ a) : M.cell G B s i = a := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  exact Cluster.same hi

omit [Fintype V] in
lemma weak_sub (ha : a ∈ M.weak G B s) : a ⊆ s := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  exact M.cell_sub G B s j

omit [Fintype V] in
lemma weak_cell (hj : j ∈ s) (h : M.light G B s (M.cell G B s j)) :
    M.cell G B s j ∈ M.weak G B s := mem_filter.mpr ⟨mem_image_of_mem _ hj,h⟩

omit [Fintype V] in
lemma strong_out (hj : j ∈ M.sites G B s) (ha : a ∈ M.weak G B s) : j ∉ a := by
  intro h
  exact (mem_filter.mp hj).2 ((weak_eq ha h).symm ▸ (mem_filter.mp ha).2)

omit [Fintype V] in
lemma partition (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Sym2 V → ℝ) (s : Finset V) :
    Blocks s (M.sites G B s) (M.weak G B s) := by
  refine ⟨⟨?_,?_,?_,?_⟩,fun i hi ha => strong_out hi ha (mem_singleton_self _)⟩
  · intro a ha b hb hn
    refine disjoint_left.mpr fun i hia hib => hn ?_
    rcases piece_cases ha with h | ⟨j,h,rfl⟩ <;> rcases piece_cases hb with h' | ⟨l,h',rfl⟩
    · exact (weak_eq h hia).symm.trans (weak_eq h' hib)
    · exact False.elim (strong_out h' h (mem_singleton.mp hib ▸ hia))
    · exact False.elim (strong_out h h' (mem_singleton.mp hia ▸ hib))
    · exact singleton_inj.mpr ((mem_singleton.mp hia).symm.trans (mem_singleton.mp hib))
  · intro a ha
    rcases piece_cases ha with h|⟨i,h,rfl⟩
    · exact weak_sub h
    · exact singleton_subset_iff.mpr (mem_filter.mp h).1
  · intro a ha
    rcases piece_cases ha with h|⟨i,_,rfl⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_filter.mp h).1
      exact ⟨j,M.cell_mem G B hj⟩
    · exact singleton_nonempty i
  · intro j hj
    by_cases h : M.light G B s (M.cell G B s j)
    · exact ⟨_,left_piece _ (weak_cell hj h),M.cell_mem G B hj⟩
    · exact ⟨{j},atom_piece _ (mem_filter.mpr ⟨hj,h⟩),mem_singleton_self _⟩

end Scale
end Rising.Soft
end
end


/-! ## Regions -/
section
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

namespace Scale

omit [Fintype V] in
lemma size (ha : a ∈ M.parts G B s) : a.card ≤ M.k := by
  rcases piece_cases ha with h|⟨i,_,rfl⟩
  · exact (mem_filter.mp h).2.1
  · simpa using M.one

lemma weak_cost (h : Slack G L B S) (hr : 1 ≤ r) (hd : 0 ≤ D)
    (ha : a ∈ M.weak G B s) :
    penalty r D * boundaryMass G B s a ≤ penalty r D * M.τ := by
  have h₀ := (mem_filter.mp ha).2.2
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  exact mul_le_mul_of_nonneg_left
    ((outer_bound h M.gamma (closed _ _ _) (M.cell_sub G B s i)).trans h₀)
    (by linarith [penalty_ge hr hd])

omit [Fintype V] [DecidableRel G.Adj] in
lemma cell_mono (M : Scale r D) (G : SimpleGraph V) (B : Sym2 V → ℝ)
    (hu : u ⊆ s) (hj : j ∈ u) : M.cell G B u j ⊆ M.cell G B s j :=
  least (fun i hi k hk => closed _ _ _ i hi k (hu hk)) (M.cell_mem G B (hu hj))

omit [Fintype V] [DecidableRel G.Adj] in
lemma cell_stable (hj : j ∈ s) (hb : b ⊆ s \ M.cell G B s j) :
    M.cell G B (s \ b) j = M.cell G B s j := by
  have hs : M.cell G B s j ⊆ s \ b :=
    fun _ hi => mem_sdiff.mpr ⟨M.cell_sub G B s j hi,fun e => (mem_sdiff.mp (hb e)).2 hi⟩
  have he : M.cell G B (M.cell G B s j) j = M.cell G B s j := Cluster.inside (closed (strong G B M.γ) s j) (M.cell_sub G B s j) (M.cell_mem _ _ hj)
  exact Subset.antisymm (M.cell_mono G B sdiff_subset (hs (M.cell_mem _ _ hj)))
    (by conv_lhs => rw [← show M.cell G B (M.cell G B s j) j = _ from he]
        exact M.cell_mono G B hs (M.cell_mem _ _ hj))

omit [Fintype V] in
lemma covers (ha : a ∈ M.parts G B s) (j : V) :
    a ⊆ M.cell G B s j ∨ a ⊆ s \ M.cell G B s j := by
  have hs := (M.partition G B s).part.sub _ ha
  by_cases h : ∃ i ∈ a, i ∈ M.cell G B s j
  · obtain ⟨i,hia,hi⟩ := h
    left
    rcases piece_cases ha with h | ⟨k,_,rfl⟩
    · rw [← weak_eq h hia,show M.cell G B s i = M.cell G B s j from Cluster.same hi]
    · exact singleton_subset_iff.mpr (mem_singleton.mp hia ▸ hi)
  · exact Or.inr (fun i hi => mem_sdiff.mpr ⟨hs hi,fun e => h ⟨i,hi,e⟩⟩)

def exterior (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (s : Finset V) (j : V) :=
  (M.parts G B s).filter (fun a => a ⊆ s \ M.cell G B s j)

omit [Fintype V] in
lemma exterior_sum (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Sym2 V → ℝ) (s : Finset V) (j : V) :
    (∑ a ∈ M.exterior G B s j, flux G B (M.cell G B s j) a) =
      boundaryMass G B s (M.cell G B s j) := by
  have hp := (M.partition G B s).part
  have hd : Set.PairwiseDisjoint (M.exterior G B s j : Set (Finset V)) id :=
    fun _ ha _ hb => hp.disjoint (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have he : (M.exterior G B s j).biUnion id = s \ M.cell G B s j := by
    ext i
    constructor
    · intro hi
      obtain ⟨a,ha,h⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp ha).2 h
    · intro hi
      obtain ⟨a,ha,h⟩ := hp.cover i (mem_sdiff.mp hi).1
      exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,(covers ha j).resolve_left
        (fun e => (mem_sdiff.mp hi).2 (e h))⟩,h⟩
  rw [boundaryMass,← he]
  exact (sum_biUnion (f := degree G B (M.cell G B s j)) hd).symm

end Scale
end Rising.Soft
end
end


/-! ## Price -/
section
open Optimal (ball ballCost)
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

namespace Scale

variable {A : ℝ}

def grouped (M : Scale r D) (A : ℝ) := curved A (minimumRate r) (penalty r D * M.τ)

def priorCost (M : Scale r D) (A : ℝ) := M.grouped A * Real.exp (M.J * (M.k * D))

def budget (M : Scale r D) (A : ℝ) :=
  M.priorCost A * 2^((⌈D/M.γ⌉₊ + 1)^M.k)

def price (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (A : ℝ) (s : Finset V) (j : V) :=
  let a := M.cell G B s j
  if M.light G B s a then
    curved A (minimumRate r) (penalty r D * boundaryMass G B s a)
  else if a.card ≤ M.k then
    M.grouped A * Real.exp (M.J * incident G B M.γ s a)
  else Optimal.ballCost (strong G B M.γ) M.k (M.priorCost A) s j

lemma first_pos (M : Scale r D) (hA : 0 < A) : 0 < M.grouped A :=
  mul_pos hA (Real.exp_pos _)

lemma prior_pos (M : Scale r D) (hA : 0 < A) : 0 < M.priorCost A :=
  mul_pos (M.first_pos hA) (Real.exp_pos _)

lemma first_le (M : Scale r D) (hd : 0 ≤ D) (hA : 0 < A) : M.grouped A ≤ M.priorCost A :=
  le_mul_of_one_le_right (M.first_pos hA).le
    (Real.one_le_exp_iff.mpr (mul_nonneg M.linear.le (by positivity)))

lemma price_ge (h : Slack G L B S) (hr : 1 ≤ r) (hd : 0 ≤ D)
    (M : Scale r D) (hA : 0 < A) (s : Finset V) (j : V) :
    A ≤ M.price G B A s j := by
  have hc := minimum_pos hr
  have ht : A ≤ M.grouped A := curved_ge hA.le hc _
  rw [price]
  split_ifs
  · exact curved_ge hA.le hc _
  · exact ht.trans (le_mul_of_one_le_right (M.first_pos hA).le
      (Real.one_le_exp_iff.mpr (mul_nonneg M.linear.le (incident_nn h M.gamma _ _))))
  · exact (ht.trans (M.first_le hd hA)).trans (Optimal.le_ballCost _ _ (M.prior_pos hA).le _ _)

lemma light_le (h : Regular G L B S r) (hd : 0 ≤ D) (hA : 0 < A)
    (hj : j ∈ s) (hl : M.light G B s (M.cell G B s j)) : M.price G B A s j ≤ M.grouped A := by
  simp only [price,if_pos hl]
  exact curved_mono hA.le (minimum_pos h.unit)
    (weak_cost h.toSlack h.unit hd (weak_cell hj hl))

lemma small_le (h : Regular G L B S r) (hd : 0 ≤ D) (hA : 0 < A)
    (hj : j ∈ s) (hl : (M.cell G B s j).card ≤ M.k) :
    M.price G B A s j ≤ M.grouped A * Real.exp (M.J * incident G B M.γ s (M.cell G B s j)) := by
  by_cases h₀ : M.light G B s (M.cell G B s j)
  · exact (light_le h hd hA hj h₀).trans (le_mul_of_one_le_right (M.first_pos hA).le
      (Real.one_le_exp_iff.mpr (mul_nonneg M.linear.le (incident_nn h.toSlack M.gamma _ _))))
  · simp [price,h₀,hl]

lemma ball_le (h : Regular G L B S r) (hd : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D)
    (M : Scale r D) (hA : 0 < A) (hj : j ∈ s) :
    M.price G B A s j ≤ Optimal.ballCost (strong G B M.γ) M.k (M.priorCost A) s j := by
  by_cases hl : (M.cell G B s j).card ≤ M.k
  · refine (small_le h hd hA hj hl).trans (le_trans ?_ (Optimal.le_ballCost _ _ (M.prior_pos hA).le _ _))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((incident_cap h.toSlack hm _ _ _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hd)) M.linear.le)) (M.first_pos hA).le
  · have hn : ¬ M.light G B s (M.cell G B s j) := fun he => hl he.1
    simp [price,hl,hn]

lemma uniform_price (h : Regular G L B S r) (hd : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D)
    (M : Scale r D) (hA : 0 < A) (hj : j ∈ s) : M.price G B A s j ≤ M.budget A :=
  (ball_le h hd hm M hA hj).trans ((Optimal.ballCost_le _ _ (M.prior_pos hA).le _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (strong_degree h.toSlack hm M.gamma) 1) _))
        (M.prior_pos hA).le))

end Scale
end Rising.Soft
end
end


/-! ## ExteriorDrop -/
section
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

namespace Scale

variable {A : ℝ}

omit [Fintype V] in
lemma outside_drops (hb : b ∈ M.exterior G B s j) :
    incident G B M.γ (s \ b) (M.cell G B s j) =
      incident G B M.γ s (M.cell G B s j) - flux G B (M.cell G B s j) b :=
  incident_reduce (closed _ _ _) (mem_filter.mp hb).2

lemma grouped_eq (h : Slack G L B S) (hj : j ∈ s)
    (hl : M.light G B s (M.cell G B s j)) (hb : b ∈ M.exterior G B s j) (A : ℝ) :
    M.price G B A (s \ b) j = curved A (minimumRate r)
      (penalty r D * boundaryMass G B s (M.cell G B s j) -
        penalty r D * flux G B (M.cell G B s j) b) := by
  have he := (mem_filter.mp hb).2
  have ht : M.light G B (s \ b) (M.cell G B s j) :=
    ⟨hl.1,(incident_mono h.high M.gamma G sdiff_subset Subset.rfl).trans hl.2⟩
  simp only [price,cell_stable hj he,if_pos ht,flux_reduce G B he,mul_sub]

omit [Fintype V] in
lemma outer_part (hl : M.light G B s (M.cell G B s j)) (hj : j ∈ s) :
    M.parts G B s = insert (M.cell G B s j) (M.exterior G B s j) := by
  have hp := (M.partition G B s).part
  have ha : M.cell G B s j ∈ M.parts G B s := left_piece _ (weak_cell hj hl)
  ext b
  rw [mem_insert]
  constructor
  · intro hb
    rcases covers hb j with hh|hh
    · obtain ⟨i,hi⟩ := hp.ne b hb
      exact Or.inl (hp.same hb ha hi (hh hi))
    · exact Or.inr (mem_filter.mpr ⟨hb,hh⟩)
  · rintro (rfl | h)
    · exact ha
    · exact (mem_filter.mp h).1

omit [Fintype V] in
lemma exterior_excl (hj : j ∈ s) (hb : b ∈ M.exterior G B s j) : j ∉ b :=
  fun h => (mem_sdiff.mp ((mem_filter.mp hb).2 h)).2 (M.cell_mem G B hj)

omit [Fintype V] in
lemma ext_cost (C : Finset V → V → ℝ) (e : Finset V → ℝ)
    (M : Scale r D) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (hj : j ∈ s) :
    (∑ b ∈ M.exterior G B s j, e b * saving C s j b) =
    ∑ b ∈ M.exterior G B s j, e b * (C s j - C (s \ b) j) := by
  exact sum_congr rfl fun b hb => by rw [saving,if_neg (exterior_excl hj hb)]

lemma grouped_save (h : Regular G L B S r) (hd : 0 ≤ D) (hA : 0 < A)
    (hl : M.light G B s (M.cell G B s j)) (hj : j ∈ s) :
    let C := M.price G B A
    let R := partRate G B r D s (M.weak G B s)
    C s j ≤ ∑ b ∈ M.parts G B s, R b * saving C s j b := by
  intro C R
  let a := M.cell G B s j
  let w := penalty r D * boundaryMass G B s a
  let Y := M.exterior G B s j
  let p := fun b => penalty r D * flux G B a b
  have he : C s j = curved A (minimumRate r) w := by simp [C,price,hl,w,a]
  have hp : 0 ≤ penalty r D := by linarith [penalty_ge h.unit hd]
  have hc := minimum_pos h.unit
  have hr (b) (_ : b ∈ Y) : minimumRate r ≤ R b := le_max_left _ _
  have hpn (b) (_ : b ∈ Y) : 0 ≤ p b :=
    mul_nonneg hp (sum_nonneg fun _ _ => h.toSlack.nonneg _ _)
  have hs : (∑ b ∈ Y, p b) = w := by
    unfold p w a Y
    rw [← mul_sum,exterior_sum]
  have hlim (b) (hb : b ∈ Y) : slope (minimumRate r)^2 * p b ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) M.curve
    exact ((single_le_sum hpn hb).trans_eq hs).trans (weak_cost h.toSlack h.unit hd (weak_cell hj hl))
  have ht := root_drop (y := fun b => C (s \ b) j) hc hA.le hr hpn hlim hs
    (fun b hb => (grouped_eq h.toSlack hj hl hb A).le)
  rw [← he] at ht
  have hr' : 1 - R a ≤ 8 * Real.sqrt w := by
    unfold R partRate expense
    rw [if_pos (weak_cell hj hl)]
    exact sub_le_comm.mp (le_max_right _ _)
  have hn : a ∉ Y := fun e => exterior_excl hj e (M.cell_mem _ _ hj)
  rw [outer_part hl hj,sum_insert hn,ext_cost _ _ _ _ _ hj,saving,if_pos (M.cell_mem _ _ hj),sub_zero]
  have hcost : 0 < C s j := hA.trans_le (price_ge h.toSlack h.unit hd M hA s j)
  change C s j ≤ R a * C s j + ∑ b ∈ Y, R b * (C s j - C (s \ b) j)
  linarith only [ht,mul_le_mul_of_nonneg_right hr' hcost.le]

end Scale
end Rising.Soft
end
end


/-! ## MiddleDrop -/
section
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

namespace Scale

variable {A : ℝ}

lemma monotone_small (h : Regular G L B S r) (hd : 0 ≤ D) (hA : 0 < A)
    (hn : ¬ M.light G B s (M.cell G B s j)) (hk : (M.cell G B s j).card ≤ M.k)
    (hu : u ⊆ s) (hj : j ∈ u) :
    M.price G B A u j ≤ M.price G B A s j := by
  have ht := M.cell_mono G B hu hj
  refine (small_le h hd hA hj ((card_le_card ht).trans hk)).trans ?_
  simp only [price,if_neg hn,if_pos hk]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (incident_mono h.high M.gamma G hu ht) M.linear.le)) (M.first_pos hA).le

lemma middle_save (h : Regular G L B S r) (hd : 0 ≤ D) (hA : 0 < A)
    (hn : ¬ M.light G B s (M.cell G B s j)) (hk : (M.cell G B s j).card ≤ M.k)
    (hj : j ∈ s) {R : Finset V → ℝ} (hr : ∀ b ∈ M.parts G B s, minimumRate r ≤ R b) :
    let C := M.price G B A
    C s j ≤ ∑ b ∈ M.parts G B s, R b * saving C s j b := by
  intro C
  let a := M.cell G B s j
  let w := M.J * incident G B M.γ s a
  let Y := M.exterior G B s j
  let p := fun b => M.J * flux G B a b
  have he : C s j = M.grouped A * Real.exp w := by simp [C,price,hn,hk,w,a]
  have hc := minimum_pos h.unit
  have hr' (b) (hb : b ∈ Y) := hr b (mem_filter.mp hb).1
  have hp (b) (hb : b ∈ Y) : 0 ≤ p b ∧ p b ≤ 1 := by
    refine ⟨mul_nonneg M.linear.le (sum_nonneg fun _ _ => h.toSlack.nonneg _ _),?_⟩
    refine (mul_le_mul_of_nonneg_left ?_ M.linear.le).trans M.small
    rw [← unchanged (a := a) (closed _ _ _) (mem_filter.mp hb).2]
    exact capped_flux G B M.gamma hk (size (mem_filter.mp hb).1)
  have hy (b) (hb : b ∈ Y) : C (s \ b) j ≤ M.grouped A * Real.exp (w-p b) := by
    have hjs := mem_sdiff.mpr ⟨hj,exterior_excl hj hb⟩
    have ht := cell_stable hj (mem_filter.mp hb).2
    refine (small_le h hd hA hjs (ht.symm ▸ hk : (M.cell G B (s \ b) j).card ≤ M.k)).trans_eq ?_
    rw [ht,outside_drops hb,mul_sub]
  have hbig : M.τ ≤ 2 * boundaryMass G B s a := by
    have hw : M.τ < incident G B M.γ s a := lt_of_not_ge (fun e => hn ⟨hk,e⟩)
    have ht : boundaryMass G B s a + flux G (capped B M.γ) a a = incident G B M.γ s a :=
      incident_decomp (closed _ _ _) (M.cell_sub _ _ _ _)
    have hIn : flux G (capped B M.γ) a a ≤ (M.k:ℝ)*M.k*M.γ := capped_flux G B M.gamma hk hk
    linarith only [hw,ht,hIn,M.spare]
  have hs : 1 ≤ minimumRate r/2 * ∑ b ∈ Y, p b := by
    unfold p Y
    rw [← mul_sum,show (∑ b ∈ M.exterior G B s j, flux G B a b) =
        boundaryMass G B s a from M.exterior_sum G B s j]
    linarith only [M.middle,mul_le_mul_of_nonneg_left hbig (mul_pos hc M.linear).le]
  have ht := linear_drop hc (M.first_pos hA).le hr' hp hy
  rw [← he] at ht
  have hcost : 0 < C s j := hA.trans_le (price_ge h.toSlack h.unit hd M hA s j)
  refine le_trans (b := ∑ b ∈ Y, R b * saving C s j b) ?_ ?_
  · rw [ext_cost C R M G B hj]
    exact (le_mul_of_one_le_left hcost.le hs).trans ht
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b hb _ =>
      mul_nonneg (hc.le.trans (hr b hb)) (sub_nonneg.mpr ?_)
    split_ifs with hj'
    · exact hcost.le
    · exact monotone_small h hd hA hn hk sdiff_subset (mem_sdiff.mpr ⟨hj,hj'⟩)

end Scale
end Rising.Soft
end
end


/-! ## BallSavings -/
section
open Optimal (ball ballCost)
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

namespace Scale

variable {A : ℝ}

omit [Fintype V] in
lemma connected (H : SimpleGraph V) (s : Finset V) (j : V) :
    Optimal.NoCut H (Cluster.part H s j) := by
  intro u hu hn hb
  obtain ⟨i,hi⟩ := hn
  obtain ⟨k,hk⟩ := hb
  by_contra! h
  have hc : Closed H s u := by
    intro i hi l hl hadj
    by_contra e
    exact h i hi l (mem_sdiff.mpr ⟨closed H s j i (hu hi) l hl hadj,e⟩) hadj
  have hm : Cluster.part H s j ⊆ u := by
    rw [← Cluster.same (hu hi)]
    exact least hc hi
  exact (mem_sdiff.mp hk).2 (hm (mem_sdiff.mp hk).1)

lemma large_save (h : Regular G L B S r) (hd : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D)
    (hA : 0 < A) (hk : M.k < (M.cell G B s j).card)
    (hj : j ∈ s) {R : Finset V → ℝ} (hr : ∀ b ∈ M.parts G B s, minimumRate r ≤ R b) :
    let C := M.price G B A
    C s j ≤ ∑ b ∈ M.parts G B s, R b * saving C s j b := by
  intro C
  let H := strong G B M.γ
  let a := M.cell G B s j
  let U := ball H a j M.k
  let Y := U.image (fun i => ({i} : Finset V))
  have hc := minimum_pos h.unit
  have hn : ¬ M.light G B s a := fun e => hk.not_ge e.1
  have he : C s j = ballCost H M.k (M.priorCost A) s j := by
    simp only [C,price,if_neg (show ¬ M.light G B s (M.cell G B s j) from hn),if_neg hk.not_ge]
    rfl
  have hcost : 0 < C s j := hA.trans_le (price_ge h.toSlack h.unit hd M hA s j)
  have hsub : Y ⊆ M.parts G B s := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have hi' : i ∈ a := Optimal.ball_subset H a j M.k hi
    have ha : M.cell G B s i = a := Cluster.same hi'
    exact atom_piece _ (mem_filter.mpr ⟨M.cell_sub G B s j hi',fun e => hn (ha ▸ e)⟩)
  have hw : 2 ≤ ∑ b ∈ Y, R b := by
    have hu : M.k ≤ U.card := Optimal.le_card_ball H (connected H s j) (M.cell_mem G B hj) hk
    have hy : Y.card = U.card := card_image_of_injective _
      (fun _ _ e => singleton_inj.mp e)
    refine M.large.trans (le_trans ?_ (sum_le_sum (s := Y) (fun b hb => hr b (hsub hb))))
    rw [sum_const,nsmul_eq_mul,hy,mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hc.le
  have ht (b) (hb : b ∈ Y) : C s j/2 ≤ saving C s j b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    rw [saving]
    split_ifs with hji
    · linarith
    · have hi' := Optimal.ball_mono H (M.cell_sub G B s j) j M.k hi
      have hs : C (s \ {i}) j ≤ C s j/2 := by
        refine (ball_le h hd hm M hA (mem_sdiff.mpr ⟨hj,hji⟩)).trans ?_
        rw [he,sdiff_singleton_eq_erase]
        exact Optimal.ballCost_erase_le_half H M.k (M.prior_pos hA).le hi'
      linarith
  calc
    _ = 2 * (C s j/2) := by ring
    _ ≤ (∑ b ∈ Y, R b) * (C s j/2) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ ∑ b ∈ Y, R b * saving C s j b := by
      rw [sum_mul]
      exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (ht b hb) (hc.le.trans (hr b (hsub hb)))
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun b hb _ =>
        mul_nonneg (hc.le.trans (hr b hb)) (sub_nonneg.mpr ?_)
      split_ifs with hbj
      · exact hcost.le
      · exact (ball_le h hd hm M hA (mem_sdiff.mpr ⟨hj,hbj⟩)).trans
          ((Optimal.ballCost_mono H M.k (M.prior_pos hA).le sdiff_subset j).trans_eq he.symm)

end Scale
end Rising.Soft
end
end


/-! ## ScaleDeletion -/
section
open Rising.Reduction Rising.Cluster
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {P : Finset (Finset V)} {F : Finset V → (V → ℕ) → ℝ}
  {R g : (V → ℕ) → ℝ} {l : V → ℝ}
variable {I : Finset V} {Q H : Finset (Finset V)} {e : Finset V → ℝ}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {γ τ : ℝ} {k : ℕ} {H₀ : SimpleGraph V}
variable {M : Scale r D}

namespace Scale

variable {A : ℝ}

theorem savings (h : Regular G L B S r) (hd : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D)
    (hA : 0 < A) (M : Scale r D) (s : Finset V) :
    Saves (M.price G B A) s (M.parts G B s) (partRate G B r D s (M.weak G B s)) := by
  intro j hj
  have hr (b) (_ : b ∈ M.parts G B s) :
      minimumRate r ≤ partRate G B r D s (M.weak G B s) b := le_max_left _ _
  by_cases hl : M.light G B s (M.cell G B s j)
  · exact grouped_save h hd hA hl hj
  rcases le_or_gt (M.cell G B s j).card M.k with hk|hk
  · exact middle_save h hd hA hl hk hj hr
  · exact large_save h hd hm hA hk hj hr

theorem bounded_to_global {U : Finset V} (h : Regular G L B S r) (hd : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D)
    (hA : 0 < A) (M : Scale r D) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (hj : ∀ i, ∀ x ∈ space L, 0 ≤ J i x)
    (hbase : ∀ u : Finset V, u ⊆ U → u.card ≤ M.k → ∀ x ∈ space L,
      Pays (law G h.low) L f J u x (fun _ => A))
    (s : Finset V) (hu : s ⊆ U) (hσ : σ ∈ space L) :
    Pays (law G h.low) L f J s σ (fun _ => M.budget A) := by
  let C := M.price G B A
  refine pay_mono hj (v := C s) ?_ (fun j hj => uniform_price h hd hm M hA hj)
  induction s using Finset.strongInductionOn generalizing σ with
  | _ s ih =>
    rcases le_or_gt s.card M.k with hs|hs
    · exact pay_mono hj (hbase s hu hs σ hσ) (fun _ _ => price_ge h.toSlack h.unit hd M hA _ _)
    have hp := M.partition G B s
    have hv := hp.projection h hd hm hσ (fun a ha =>
      (weak_cost h.toSlack h.unit hd ha).trans M.limit)
    have hc := minimum_pos h.unit
    refine delete_parts (fun _ hx => hf _ (mem_filter.mp hx).1) hj hp.part
      (hp.part.many hs (fun _ ha => size ha)) hv (fun _ _ => hc.trans_le (le_max_left _ _))
      (fun _ _ => hA.trans_le (price_ge h.toSlack h.unit hd M hA _ _))
      (savings h hd hm hA M s) ?_
    intro a ha x hx
    obtain ⟨i,hi⟩ := hp.part.ne a ha
    exact ih _ ⟨sdiff_subset,fun he =>
      (mem_sdiff.mp (he (hp.part.sub _ ha hi))).2 hi⟩ (sdiff_subset.trans hu) (mem_filter.mp hx).1

end Scale
end Rising.Soft
end
end


/-! ## GlueScalar -/
section
/-! # Entropy with two complementary observations -/
open Finset Thermal
open Real (sqrt)
open Optimal (smallDiff)
noncomputable section
namespace Rising.Glue
variable {X Y : Type} {μ : Mass X} {T : Finset X} {f g u v : X → ℝ}
  {K D : ℝ}

lemma scalar {t a b m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < t → 0 < a ∧ 0 < b) :
    m * smallDiff t m ≤ m * (smallDiff t a + smallDiff t b) + |a-m| * |b-m| := by
  rw [← abs_mul]
  refine le_trans ?_ (add_le_add_right (le_abs_self _) _)
  rw [diff_eq,diff_eq,diff_eq]
  rcases ht.eq_or_lt with hh|hh
  · subst t
    nlinarith only [mul_nonneg ha hb]
  obtain ⟨ha',hb'⟩ := h hh
  have hv := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha' hb') (mul_pos hh hm))
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul ha'.ne' hb'.ne',
    Real.log_mul hh.ne' hm.ne'] at hv
  have hl := mul_le_mul_of_nonneg_right hv (mul_pos hh hm).le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (mul_pos hh hm).ne'] at hl
  linarith only [hl]

lemma cauchy (μ : Mass X) (T : Finset X) (f g : X → ℝ) :
    E μ T (fun x => f x * g x)^2 ≤ E μ T (fun x => f x ^ 2) * E μ T (fun x => g x ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq T (fun x => sqrt (μ.w x) * f x) (fun x => sqrt (μ.w x)*g x)
  have he (x) : sqrt (μ.w x) * f x * (sqrt (μ.w x) * g x) = μ.w x * (f x * g x) := by
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (μ.pos _).le]
  simp only [he,mul_pow,Real.sq_sqrt (μ.pos _).le] at h
  rw [E,E,E,div_pow,div_mul_div_comm,← sq (Z μ T)]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma variation (ht : T.Nonempty) (μ : Mass X) (hf : ∀ x ∈ T, 0 ≤ f x) :
    let m := E μ T f
    E μ T (fun x => |f x-m|)^2 ≤ 4 * m * E μ T (fun x => hell (f x) m) := by
  intro m
  have hm := E_nonneg μ _ hf
  let u := fun x => sqrt (f x) + sqrt m
  let v := fun x => |sqrt (f x) - sqrt m|
  have he (x) (hx : x ∈ T) : |f x - m| = u x * v x := by
    have hu : 0 ≤ u x := by unfold u; positivity
    unfold v
    rw [← abs_of_nonneg hu,← abs_mul]
    unfold u
    rw [← sq_sub_sq,Real.sq_sqrt (hf x hx),Real.sq_sqrt hm]
  have hu : E μ T (fun x => u x ^ 2) ≤ 4*m := by
    calc
      _ ≤ E μ T (fun x => 2*(f x + m)) := by
        refine E_mono _ _ fun x hx => ?_
        unfold u
        nlinarith only [Real.sq_sqrt (hf x hx),show (sqrt m)^2 = m from Real.sq_sqrt hm,
          sq_nonneg (sqrt (f x)-sqrt m)]
      _ = _ := by rw [E_smul,E_add,E_const _ _ ht]; unfold m; ring
  rw [E_congr μ T he]
  refine (cauchy μ T u v).trans ?_
  simp only [v,sq_abs]
  exact mul_le_mul_of_nonneg_right hu (E_nonneg _ _ fun _ _ => sq_nonneg _)

end Rising.Glue
end
end


/-! ## GlueLoss -/
section
open Finset Thermal
open Real (sqrt)
open Optimal (smallDiff)
noncomputable section
namespace Rising.Glue
variable {X Y : Type} {μ : Mass X} {T : Finset X} {f g u v : X → ℝ}
  {K D : ℝ}

def loss (μ : Mass X) (T : Finset X) (f g : X → ℝ) := E μ T fun x => smallDiff (f x) (g x)
def gap (μ : Mass X) (T : Finset X) (f g : X → ℝ) := E μ T fun x => hell (f x) (g x)
def dev (μ : Mass X) (T : Finset X) (f : X → ℝ) (m : ℝ) := E μ T fun x => |f x - m|

structure Good (μ : Mass X) (T : Finset X) (f g : X → ℝ) : Prop where
  nn : ∀ x ∈ T, 0 ≤ g x
  pos : ∀ x ∈ T, 0 < f x → 0 < g x
  reduce : ∀ m, dev μ T g m ≤ dev μ T f m
  sqrt_le : gap μ T f g ≤ loss μ T f g

lemma given_good [DecidableEq Y] (A : X → Y) (μ : Mass X) (hf : ∀ x ∈ T, 0 ≤ f x) :
    Good μ T f (given μ T A f) := by
  have hp (x : X) (y) (hy : y ∈ T.filter (fun z => A z = A x)) := hf y (mem_filter.mp hy).1
  have hmem (x) (hx : x ∈ T) : x ∈ T.filter (fun z => A z = A x) := mem_filter.mpr ⟨hx,rfl⟩
  refine ⟨fun x _ => E_nonneg _ _ (hp x),
    fun x hx h => mean_pos μ _ ⟨x,hmem x hx⟩ (hp x) ⟨x,hmem x hx,h⟩,?_,
    E_mono _ _ fun x hx => diff_lower μ (hp x) (hmem x hx)⟩
  intro m
  unfold dev
  rw [← E_given μ T A (fun x => |f x - m|)]
  refine E_mono _ _ fun x hx => ?_
  let U := T.filter (fun z => A z = A x)
  have hn : U.Nonempty := ⟨x,hmem x hx⟩
  have hl := E_mono μ U (f := fun y => m - f y) (g := fun y => |f y - m|)
    (fun y _ => by rw [abs_sub_comm]; exact le_abs_self _)
  have hu := E_mono μ U (f := fun y => f y - m) (g := fun y => |f y - m|) (fun y _ => le_abs_self _)
  rw [E_sub,E_const _ _ hn] at hl hu
  exact abs_le.mpr ⟨by rw [neg_le_sub_iff_le_add,add_comm]; exact sub_le_iff_le_add.mp hl,hu⟩

lemma given_loss [DecidableEq Y] (A : X → Y) (μ : Mass X) (T : Finset X) (f : X → ℝ) :
    loss μ T f (given μ T A f) =
      E μ T (fun x => ent μ (T.filter fun z => A z = A x) f) := by
  unfold loss
  rw [← E_given μ T A]
  refine E_congr _ _ fun x hx => ?_
  let U := T.filter (fun y => A y = A x)
  have hn : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [← E_diff μ hn]
  exact E_congr _ _ fun y hy => by simp only [given,U,(mem_filter.mp hy).2]

end Rising.Glue
end
end


/-! ## GlueCoupling -/
section
open Finset Thermal
open Real (sqrt)
open Optimal (smallDiff)
noncomputable section
namespace Rising.Glue
variable {X Y : Type} {μ : Mass X} {T : Finset X} {f g u v : X → ℝ}
  {K D : ℝ}

lemma contraction (ht : T.Nonempty) (hu : Good μ T f u) (hv : Good μ T f v)
    (he : E μ T u = E μ T f) {W : X → ℝ} (hw : E μ T W = gap μ T u v)
    (hb : ∀ x ∈ T, ∀ y ∈ T, hell (u x) (u y) ≤ 4 * (W x + W y)) :
    gap μ T f (fun _ => E μ T f) ≤ 34 * (loss μ T f u + loss μ T f v) := by
  have h₁ : gap μ T u v ≤ 2*(loss μ T f u + loss μ T f v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hu.sqrt_le hv.sqrt_le)
      (by norm_num : (0:ℝ) ≤ 2))
    unfold gap
    rw [← E_add,← E_smul]
    exact E_mono _ _ fun x _ => by rw [hell_swap (f x)]; exact hell_triangle _ _ _
  have h₂ (x) (hx : x ∈ T) : hell (u x) (E μ T f) ≤ 4 * (W x + E μ T W) := by
    rw [← he]
    refine (hell_mean μ ht hu.nn (hu.nn x hx)).trans ?_
    have h := E_mono μ T (hb x hx)
    rwa [E_smul,E_add,E_const _ _ ht] at h
  have h₃ : gap μ T f (fun _ => E μ T f) ≤ 2*(gap μ T f u + 4*(E μ T W+E μ T W)) := by
    have h := E_mono μ T (f := fun x => hell (f x) (E μ T f)) (g := fun x =>
      2 * (hell (f x) (u x) + 4 * (W x + E μ T W)))
      (fun x hx => (hell_triangle (f x) (u x) (E μ T f)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (h₂ x hx) _) (by norm_num)))
    rw [E_smul,E_add,E_smul,E_add,E_const _ _ ht] at h
    exact h
  have hn : 0 ≤ gap μ T f v := E_nonneg _ _ fun _ _ => hell_nn _ _
  rw [hw] at h₃
  linarith only [h₁,h₃,hu.sqrt_le,hv.sqrt_le,hn]

lemma glue (ht : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x)
    (hu : Good μ T f u) (hv : Good μ T f v)
    (hk : 0 ≤ K)
    (hc : let m := E μ T f; E μ T (fun x => |u x-m| * |v x-m|) ≤ K * dev μ T u m * dev μ T v m)
    (he : E μ T u = E μ T f) {W : X → ℝ} (hw : E μ T W = gap μ T u v)
    (hb : ∀ x ∈ T, ∀ y ∈ T, hell (u x) (u y) ≤ 4 * (W x + W y)) :
    ent μ T f ≤ (1+136*K) * (loss μ T f u + loss μ T f v) := by
  have hn (g : X → ℝ) (m : ℝ) : 0 ≤ dev μ T g m := E_nonneg _ _ fun _ _ => abs_nonneg _
  have h₁ := contraction ht hu hv he hw hb
  let m := E μ T f
  by_cases hp : ∃ x ∈ T, 0 < f x
  · have hm : 0 < m := mean_pos μ T ht hf hp
    have hh : E μ T (fun x => |u x-m| * |v x-m|) ≤ K * (4*m * (34*(loss μ T f u + loss μ T f v))) := by
      refine hc.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hk
      refine (mul_le_mul (hu.reduce _) (hv.reduce _) (hn v _) (hn f _)).trans ?_
      rw [← sq]
      exact (variation ht μ hf).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    have hs := E_mono μ T (fun x hx => scalar (hf x hx) hm (hu.nn _ hx) (hv.nn _ hx)
      (fun h => ⟨hu.pos _ hx h,hv.pos _ hx h⟩))
    rw [E_smul,E_diff μ ht,E_add,E_smul,E_add] at hs
    apply le_of_mul_le_mul_left _ hm
    unfold loss at *
    linarith only [hs,hh]
  · push Not at hp
    have heq (x) (hx : x ∈ T) := le_antisymm (hp x hx) (hf x hx)
    have hz : ent μ T f = 0 := by
      unfold ent
      rw [E_congr μ T (g := fun _ => Optimal.phi 0) (fun x hx => by rw [heq x hx]),
        E_congr μ T (g := fun _ => 0) heq,E_const _ _ ht,E_const _ _ ht,sub_self]
    rw [hz]
    exact mul_nonneg (by positivity) (add_nonneg
      ((E_nonneg _ _ fun _ _ => hell_nn _ _).trans hu.sqrt_le)
      ((E_nonneg _ _ fun _ _ => hell_nn _ _).trans hv.sqrt_le))

end Rising.Glue
end
end


/-! ## MeetColor -/
section
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}

omit [DecidableEq V] in
lemma overlap (h : Slack G L B S) (hi : 4*totalDeg G B i ≤ (L i).card) (x y : V → ℕ) :
    (L i).card / (2:ℝ) ≤ ∑ c ∈ L i, score B i (G.neighborFinset i) x c *
      score B i (G.neighborFinset i) y c := by
  let p := fun z => score B i (G.neighborFinset i) z
  have hv (c : ℕ) :
      p x c + p y c - 1 ≤ p x c * p y c := by
    have hx : p x c ≤ 1 := score_le h.low h.high _ _ _ _
    have hy : p y c ≤ 1 := score_le h.low h.high _ _ _ _
    linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hx : (L i).card - totalDeg G B i ≤ ∑ c ∈ L i, p x c := score_sum h.low h.high _ _ _ _
  have hy : (L i).card - totalDeg G B i ≤ ∑ c ∈ L i, p y c := score_sum h.low h.high _ _ _ _
  refine le_trans ?_ (sum_le_sum fun c _ => hv c)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith

lemma avg_floor (h : Slack G L B S) (hx : x ∈ space L) (i : V) (g : (V → ℕ) → ℝ)
    (hg : ∀ y, 0 ≤ g y) :
    (∑ c ∈ L i, score B i (G.neighborFinset i) x c * g (update x i c)) ≤
      (L i).card * P (law G h.low) L i g x := by
  have hn := h.pos.trans_le (norm_ge h x i)
  have hu : norm G L B x i ≤ ((L i).card : ℝ) := by
    refine (sum_le_sum fun c _ => score_le h.low h.high i (G.neighborFinset i) x c).trans_eq ?_
    simp
  rw [avg_eq _ _ hx]
  exact (le_of_eq (mul_div_cancel₀ _ hn.ne').symm).trans (mul_le_mul_of_nonneg_right hu
    (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (score_pos h.low _ _ _ _).le (hg _)) hn.le))

lemma meet (h : Slack G L B S) (hi : 4*totalDeg G B i ≤ (L i).card)
    (hx : x ∈ space L) (hy : y ∈ space L) (u v : (V → ℕ) → ℝ)
    (hu : ∀ z w, (∀ j, j ≠ i → z j = w j) → u z = u w) (hv : ∀ z w, z i = w i → v z = v w) :
    let W := P (law G h.low) L i (fun z => hell (u z) (v z))
    hell (u x) (u y) ≤ 4*(W x + W y) := by
  intro W
  let p := fun z => score B i (G.neighborFinset i) z
  let g := fun z => hell (u z) (v z)
  have hu' (z) (c) : u (update z i c) = u z := hu _ _ (fun j hj => update_of_ne hj ..)
  have hv' (c) : v (update x i c) = v (update y i c) := hv _ _ (by simp)
  have hi' (c) : p x c * p y c * hell (u x) (u y) ≤
      2 * (p x c * g (update x i c) + p y c * g (update y i c)) := by
    have hn (z) : 0 ≤ p z c := (score_pos h.low _ _ _ _).le
    have hp (z) : p z c ≤ 1 := score_le h.low h.high _ _ _ _
    have hh : hell (u x) (u y) ≤ 2 * (g (update x i c) + g (update y i c)) := by
      unfold g
      rw [hu',hu',hv',hell_swap (u y)]
      exact hell_triangle _ _ _
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (hn _) (hn _))).trans ?_
    rw [mul_left_comm,mul_add (p x c * _)]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hn _) (hp _)) (hell_nn _ _))
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hn _) (hp _)) (hell_nn _ _))) (by norm_num)
  have hs := sum_le_sum (s := L i) (fun c _ => hi' c)
  rw [← sum_mul,← mul_sum,sum_add_distrib] at hs
  have hh := ((mul_le_mul_of_nonneg_right (overlap h hi x y) (hell_nn (u x) (u y))).trans hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add (avg_floor h hx i g (fun _ => hell_nn _ _))
      (avg_floor h hy i g (fun _ => hell_nn _ _))) (by norm_num))
  have hc : 0 < ((L i).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x i,in_space.mp hx i⟩)
  apply le_of_mul_le_mul_left _ hc
  unfold W
  unfold g at hh
  linarith only [hh]
end Rising.Soft
end
end


/-! ## LongList -/
section
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}

def listCost (r : ℝ) := 1+136*Real.exp (2*r)

lemma list_cost_pos (r : ℝ) : 1 ≤ listCost r :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.exp_pos _).le)

theorem long_list (h : Regular G L B S r) (hi : i ∈ s) (hσ : σ ∈ space L)
    (hb : 4*totalDeg G B i ≤ (L i).card) (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) :
    let μ := law G h.low
    let T := pin L s σ
    ent μ T f ≤ listCost r * (E μ T (oneSite μ L f i) +
      E μ T (fun x => ent μ (pin L (s.erase i) x) f)) := by
  intro μ T
  let u := given μ T (outside {i}) f
  let v := given μ T (fun x => x i) f
  let W := P μ L i (fun z => hell (u z) (v z))
  have hu (x y : V → ℕ) (he : ∀ j, j ≠ i → x j = y j) : u x = u y := by
    have ho : outside {i} x = outside {i} y := funext fun j => he j (by simpa using j.2)
    simp only [u,given,ho]
  have hv (x y : V → ℕ) (he : x i = y i) : v x = v y := by simp only [v,given,he]
  have hg : Glue.loss μ T f u = E μ T (oneSite μ L f i) := by
    rw [Glue.given_loss]
    exact E_congr _ _ fun x hx => by rw [pin_fiber (singleton_subset_iff.mpr hi) hx]; rfl
  have he : Glue.loss μ T f v = E μ T (fun x => ent μ (pin L (s.erase i) x) f) := by
    rw [Glue.given_loss]
    exact E_congr _ _ fun x hx => by rw [pin_erase hx]
  rw [← hg,← he]
  refine Glue.glue (pin_ne hσ _) hf (Glue.given_good (outside {i}) μ hf)
    (Glue.given_good (fun x => x i) μ hf) (Real.exp_pos (2*r)).le ?_ (E_given ..)
    (W := W) (E_P μ hi σ L _) (fun x hx y hy =>
      meet h.toSlack hb (mem_filter.mp hx).1 (mem_filter.mp hy).1 u v hu hv)
  intro m
  let g := fun c => |E μ (T.filter fun y => y i = c) f - m|
  have ha (x : V → ℕ) (_ : x ∈ T) : 0 ≤ |u x - m| := abs_nonneg _
  have ht := dom_pinned h.toSlack s hσ i hi g (fun _ _ => abs_nonneg _)
    (fun x => |u x - m|) ha (fun _ _ _ _ e => by rw [hu _ _ e])
  have hk : Real.exp (2*(degree G B s i/S)) ≤ Real.exp (2*r) :=
    Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ h.pos).mpr (h.scaleLive s i)])
  change E μ T (fun x => |u x-m| * g (x i)) ≤
    Real.exp (2*r) * E μ T (fun x => |u x-m|) * E μ T (fun x => g (x i))
  simp_rw [mul_comm (|u _-m|) (g _)]
  rw [mul_assoc,mul_comm (E μ T (fun x => |u x-m|)),← mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (E_nonneg μ _ fun _ _ => abs_nonneg _)) (E_nonneg μ _ ha))

end Rising.Soft
end
end


/-! ## Trim -/
section
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}

lemma trim {U : Finset V} (h : Regular G L B S r) (hm : ∀ i, totalDeg G B i ≤ D)
    (hK : 1 ≤ K) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (hj : ∀ i, ∀ x ∈ space L, oneSite (law G h.low) L f i x ≤ J i x)
    (hbase : ∀ u : Finset V, u ⊆ U → u.card ≤ m → (∀ i ∈ u, ((L i).card : ℝ) ≤ 4*D) →
      ∀ x ∈ space L, Pays (law G h.low) L f J u x (fun _ => K))
    (hu : s ⊆ U) (hs : s.card ≤ m) (hσ : σ ∈ space L) :
    Pays (law G h.low) L f J s σ (fun _ => K * (listCost r)^m) := by
  let μ := law G h.low
  have hk := zero_le_one.trans hK
  have hc := list_cost_pos r
  have hn (i x) (hx : x ∈ space L) : 0 ≤ J i x := (one_nn μ hf i x).trans (hj i x hx)
  refine pay_mono hn (v := fun _ => K * (listCost r)^s.card) ?_
    (fun _ _ => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hs) hk)
  induction s using Finset.strongInductionOn generalizing σ with
  | _ s ih =>
    by_cases hl : ∀ i ∈ s, ((L i).card : ℝ) ≤ 4*D
    · exact pay_mono hn (hbase _ hu hs hl _ hσ)
        (fun _ _ => le_mul_of_one_le_right hk (one_le_pow₀ hc))
    push Not at hl
    obtain ⟨i,hi,hi'⟩ := hl
    let T := pin L s σ
    let a := K * (listCost r)^(s.erase i).card
    let e := fun j => E μ T (J j)
    have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hc)
    have ht : E μ T (fun x => ent μ (pin L (s.erase i) x) f) ≤ ∑ j ∈ s.erase i, a * e j := by
      have h' := average (J := J) (μ := μ) (L := L) (s := s) (σ := σ) (f := f)
        (K := fun _ => a) (a := s.erase i) (fun y => y i) (fun x hx => by
          rw [pin_erase hx]; exact ih _ (erase_ssubset hi) ((erase_subset _ _).trans hu)
            ((card_le_card (erase_subset i s)).trans hs) (mem_filter.mp hx).1)
      rw [total_entropy] at h'
      refine le_trans (le_of_eq (E_congr _ _ fun x hx => ?_)) h'
      rw [pin_erase hx]
    have he : E μ T (oneSite μ L f i) ≤ a * e i :=
      (E_mono μ T (fun x hx => hj i x (mem_filter.mp hx).1)).trans
        (le_mul_of_one_le_left (E_nonneg _ _ (fun x hx => hn _ _ (mem_filter.mp hx).1)) ha)
    refine (long_list h hi hσ ((mul_le_mul_of_nonneg_left (hm i) (by norm_num : (0:ℝ) ≤ 4)).trans hi'.le)
      (fun x hx => hf _ (mem_filter.mp hx).1)).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add he ht) (zero_le_one.trans hc)).trans_eq ?_
    rw [add_comm,sum_erase_add s (fun j => a * e j) hi,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold a e
    rw [← card_erase_add_one hi,pow_succ]
    ring

end Rising.Soft
end
end


/-! ## RawEntropy -/
section
/-! # Comparing conditional entropy under two weights -/
open Finset Thermal
open Real (sqrt)
open Optimal (smallDiff)
noncomputable section
namespace Rising.Compare
variable {X Y : Type} {μ ν : Mass X} {T : Finset X} {f g u v : X → ℝ}
  {K D : ℝ}

def cost (μ : Mass X) (T : Finset X) (f : X → ℝ) := Z μ T * ent μ T f

lemma cost_sum (μ : Mass X) (T : Finset X) (f : X → ℝ) :
    cost μ T f = ∑ x ∈ T, μ.w x * smallDiff (f x) (E μ T f) := by
  rcases T.eq_empty_or_nonempty with rfl|ht
  · simp [cost,Z]
  rw [cost,← E_diff μ ht,Z_mul_E]

lemma cost_nonneg (μ : Mass X) (hf : ∀ x ∈ T, 0 ≤ f x) :
    0 ≤ cost μ T f := mul_nonneg (Z_nn _ _) (ent_nonneg _ _ hf)

lemma use_mean (μ : Mass X) (hf : ∀ x ∈ T, 0 ≤ f x) (ν : Mass X) :
    cost μ T f ≤ ∑ x ∈ T, μ.w x * smallDiff (f x) (E ν T f) := by
  by_cases hp : ∃ x ∈ T, 0 < f x
  · obtain ⟨x,hx,hp⟩ := hp
    have ht : T.Nonempty := ⟨x,hx⟩
    have hh : 0 < E ν T f := mean_pos ν _ ht hf
      ⟨x,hx,hp⟩
    have hn := (sq_nonneg _).trans (Optimal.smallDiff_sqrt (E_nonneg μ T hf) hh)
    rw [cost,← Z_mul_E]
    refine mul_le_mul_of_nonneg_left ?_ (Z_nn _ _)
    simp only [smallDiff,E_sub,E_const _ _ ht,E_smul,ent] at hn ⊢
    linarith
  · push Not at hp
    have heq (x) (hx : x ∈ T) := le_antisymm (hp x hx) (hf x hx)
    have hz (ν : Mass X) : E ν T f = 0 := by
      unfold E
      rw [sum_eq_zero (fun x hx => by rw [heq x hx,mul_zero]),zero_div]
    rw [cost_sum,hz μ,hz ν]

lemma cost_le (hw : ∀ x ∈ T, μ.w x ≤ K * ν.w x)
    (hf : ∀ x ∈ T, 0 ≤ f x) : cost μ T f ≤ K * cost ν T f := by
  refine (use_mean μ hf ν).trans ?_
  rw [cost_sum,mul_sum]
  exact sum_le_sum fun x hx => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw _ hx)
      ((hell_nn _ _).trans (diff_lower ν hf hx))

variable [DecidableEq Y]

def localCost (μ : Mass X) (T : Finset X) (A : X → Y) (f : X → ℝ) :=
  Z μ T * E μ T (fun x => ent μ (T.filter (fun y => A y = A x)) f)

lemma local_sum (μ : Mass X) (T : Finset X) (A : X → Y) (f : X → ℝ) :
    localCost μ T A f = ∑ b ∈ T.image A, cost μ (T.filter (fun x => A x = b)) f := by
  rw [localCost,Z_mul_E,← sum_fiberwise_of_maps_to (g := A) (t := T.image A)
    (fun x hx => mem_image_of_mem A hx)]
  refine sum_congr rfl fun b _ => ?_
  rw [cost,Z,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma local_le (hw : ∀ x ∈ T, μ.w x ≤ K * ν.w x)
    (hf : ∀ x ∈ T, 0 ≤ f x) (A : X → Y) : localCost μ T A f ≤ K * localCost ν T A f := by
  rw [local_sum,local_sum,mul_sum]
  exact sum_le_sum fun b _ => cost_le (fun x hx => hw _ (mem_filter.mp hx).1)
    (fun x hx => hf _ (mem_filter.mp hx).1)
end Rising.Compare
end
end


/-! ## Elementary -/
section
open Finset Thermal
open Real (sqrt)
open Optimal (smallDiff)
noncomputable section
namespace Rising.Compare
variable {X Y : Type} {μ ν : Mass X} {T : Finset X} {f g u v : X → ℝ}
  {K D : ℝ}

variable [DecidableEq Y] {A : X → Y} {x y : X}

lemma local_nn (μ : Mass X) (hf : ∀ x ∈ T, 0 ≤ f x) (A : X → Y) :
    0 ≤ localCost μ T A f := by
  rw [local_sum]
  exact sum_nonneg fun _ _ => cost_nonneg _ (fun _ hx => hf _ (mem_filter.mp hx).1)

lemma local_identity (μ : Mass X) (T : Finset X) (A : X → Y) (f : X → ℝ) :
    localCost μ T A f =
      ∑ x ∈ T, μ.w x * smallDiff (f x) (given μ T A f x) := by
  rw [localCost,← Glue.given_loss A,Glue.loss,Z_mul_E]

lemma local_point (μ : Mass X) (hf : ∀ x ∈ T, 0 ≤ f x) (A : X → Y) (hx : x ∈ T) :
    μ.w x * smallDiff (f x) (given μ T A f x) ≤ localCost μ T A f := by
  rw [local_identity]
  refine single_le_sum (f := fun z => μ.w z * smallDiff (f z) (given μ T A f z)) (fun z hz => mul_nonneg (μ.pos z).le ?_) hx
  exact (hell_nn _ _).trans (diff_lower μ (T := T.filter fun t => A t = A z) (f := f) (fun _ hy => hf _ (mem_filter.mp hy).1)
    (mem_filter.mpr ⟨hz,rfl⟩))

lemma local_move (μ : Mass X) (hf : ∀ x ∈ T, 0 ≤ f x)
    (hx : x ∈ T) (hy : y ∈ T) (he : A x = A y)
    (hr : 0 ≤ K) (hxw : K ≤ μ.w x) (hyw : K ≤ μ.w y) :
    K * hell (f x) (f y) ≤ 4 * localCost μ T A f := by
  have h (z) (hz : z ∈ T) (hw : K ≤ μ.w z) :
      K * hell (f z) (given μ T A f z) ≤ localCost μ T A f :=
    (mul_le_mul_of_nonneg_right hw (hell_nn _ _)).trans
      ((mul_le_mul_of_nonneg_left
        (diff_lower μ (T := T.filter fun t => A t = A z) (f := f) (fun _ ht => hf _ (mem_filter.mp ht).1) (mem_filter.mpr ⟨hz,rfl⟩))
        (μ.pos z).le).trans (local_point μ hf A hz))
  have hv : given μ T A f y = given μ T A f x := by simp only [given,he]
  have hh := h y hy hyw
  rw [hv,hell_swap] at hh
  linarith only [hh,h x hx hxw,mul_le_mul_of_nonneg_left
    (hell_triangle (f x) (given μ T A f x) (f y)) hr]

lemma local_refine {Z : Type} [DecidableEq Z] {B : X → Z}
    (μ : Mass X) (hf : ∀ x ∈ T, 0 ≤ f x)
    (he : ∀ x ∈ T, ∀ y ∈ T, A x = A y → B x = B y) :
    localCost μ T A f ≤ localCost μ T B f := by
  rw [local_sum,local_identity,← sum_fiberwise_of_maps_to (g := A) (t := T.image A)
    (fun x hx => mem_image_of_mem A hx)]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  let U := T.filter (fun z => A z = A x)
  let W := T.filter (fun z => B z = B x)
  have hn : W.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have ht : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hsub : U ⊆ W := fun z hz => mem_filter.mpr
    ⟨(mem_filter.mp hz).1,he z (mem_filter.mp hz).1 x hx (mem_filter.mp hz).2⟩
  have hr : cost μ U f ≤ ∑ z ∈ U, μ.w z * smallDiff (f z) (E μ W f) := by
    rw [cost,← Z_mul_E]
    refine mul_le_mul_of_nonneg_left ?_ (Z_nn _ _)
    have hp (z) (hz : z ∈ W) := hf z (mem_filter.mp hz).1
    have hv : 0 ≤ smallDiff (E μ U f) (E μ W f) := by
      rcases (E_nonneg μ W hp).eq_or_lt with h|h
      · have hv : E μ U f = 0 := by
          refine E_congr μ U (g := fun _ => 0) ?_ |>.trans (E_const _ _ ht _)
          intro z hz
          exact (hp z (hsub hz)).eq_or_lt.elim Eq.symm fun h' =>
            False.elim ((mean_pos μ W hn hp ⟨z,hsub hz,h'⟩).ne h)
        simp [hv,← h,smallDiff]
      · exact (sq_nonneg _).trans
          (Optimal.smallDiff_sqrt (E_nonneg μ U (fun z hz => hp z (hsub hz))) h)
    simp only [smallDiff,E_sub,E_const _ _ ht,E_smul,ent] at hv ⊢
    linarith
  exact hr.trans_eq (sum_congr rfl fun z hz => by simp only [given,W,(mem_filter.mp (hsub hz)).2])
end Rising.Compare
end
end


/-! ## OrderCost -/
section
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

def swapTag (i j : V) (x : V → ℕ) := (outside {i,j} x, s(x i,x j))

def fiber (L : V → Finset ℕ) (i j : V) (x : V → ℕ) :=
  (space L).filter (fun y => swapTag i j y = swapTag i j x)

def order (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ)
    (i j : V) (x : V → ℕ) := ent μ (fiber L i j x) f

def charge (U : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) (i : V) (x : V → ℕ) :=
  oneSite μ L f i x + ∑ j ∈ U.filter (H.Adj i), order μ L f i j x

def localEnergy (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) (s : Finset V) (σ : V → ℕ) :=
  let T := pin L s σ
  ∑ i ∈ s, (localCost μ T (outside {i}) f +
    ∑ j ∈ s.filter (H.Adj i), localCost μ T (swapTag i j) f)

lemma order_nn (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x) (i j : V) (x : V → ℕ) :
    0 ≤ order μ L f i j x := ent_nonneg _ _ fun _ hx => hf _ (mem_filter.mp hx).1

lemma charge_le (U : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (hf : ∀ x ∈ space L, 0 ≤ f x) (i : V) (x : V → ℕ) :
    oneSite μ L f i x ≤ charge U H μ L f i x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => order_nn μ hf i _ x)

lemma charge_nn (U : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (hf : ∀ x ∈ space L, 0 ≤ f x) (i : V) (x : V → ℕ) : 0 ≤ charge U H μ L f i x :=
  (one_nn μ hf i x).trans (charge_le U H μ hf i x)

lemma order_pin (hi : i ∈ s) (hj : j ∈ s) (hx : x ∈ pin L s σ) :
    (pin L s σ).filter (fun y => swapTag i j y = swapTag i j x) = fiber L i j x := by
  ext y
  simp only [fiber,pin,mem_filter,swapTag,Prod.mk.injEq]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  intro k hk
  have h₀ : k ∉ ({i,j} : Finset V) := by
    simp only [mem_insert,mem_singleton]; rintro (rfl|rfl) <;> contradiction
  exact (congrFun h.2.1 ⟨k,h₀⟩).trans ((mem_filter.mp hx).2 k hk)

lemma transfer {X : Type} {T : Finset X} {a : X → ℝ} (μ : Mass X)
    {Y : Type} [DecidableEq Y] (tag : X → Y) (f : X → ℝ)
    (h : ∀ x ∈ T, ent μ (T.filter fun y => tag y = tag x) f = a x) :
    localCost μ T tag f = Z μ T * E μ T a := congrArg (_*·) (E_congr _ _ h)

lemma charge_energy {U : Finset V} (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (hf : ∀ x ∈ space L, 0 ≤ f x) (s : Finset V) (hu : s ⊆ U) (σ : V → ℕ) :
    localEnergy H μ L f s σ ≤ Z μ (pin L s σ) * ∑ i ∈ s, E μ (pin L s σ) (charge U H μ L f i) := by
  let T := pin L s σ
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  unfold charge
  rw [E_add,E_sum,mul_add,mul_sum]
  refine add_le_add (le_of_eq (transfer μ _ _ (fun x hx => by
    rw [pin_fiber (singleton_subset_iff.mpr hi) hx]; rfl))) ?_
  have hsub : s.filter (H.Adj i) ⊆ U.filter (H.Adj i) :=
    filter_subset_filter _ hu
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => mul_nonneg (Z_nn _ _) (E_nonneg _ _ fun _ _ => order_nn μ hf _ _ _)))
  exact sum_le_sum fun j hj => le_of_eq (transfer μ _ _ (fun x hx => by
    rw [order_pin hi (mem_filter.mp hj).1 hx]; rfl))

end Rising.Soft
end
end


/-! ## EnergyMove -/
section
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma energy_nn (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) : 0 ≤ localEnergy H μ L f s σ :=
  sum_nonneg fun _ _ => add_nonneg (local_nn μ hf _) (sum_nonneg fun _ _ => local_nn μ hf _)

lemma energy_le (H : SimpleGraph V) [DecidableRel H.Adj] (hf : ∀ x ∈ pin L s σ, 0 ≤ f x)
    (hw : ∀ x ∈ pin L s σ, μ.w x ≤ K * ν.w x) :
    localEnergy H μ L f s σ ≤ K * localEnergy H ν L f s σ := by
  unfold localEnergy
  simp only [mul_sum,mul_add]
  exact sum_le_sum fun i _ => add_le_add (local_le hw hf _) (sum_le_sum fun j _ => local_le hw hf _)

lemma single_cost (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) (hi : i ∈ s) :
    localCost μ (pin L s σ) (outside {i}) f ≤ localEnergy H μ L f s σ :=
  le_trans (le_add_of_nonneg_right
    (sum_nonneg (s := s.filter (H.Adj i)) (fun j _ => local_nn μ hf (swapTag i j))))
    (single_le_sum (f := fun k => localCost μ (pin L s σ) (outside {k}) f +
      ∑ j ∈ s.filter (H.Adj k), localCost μ (pin L s σ) (swapTag k j) f)
      (fun _ _ => add_nonneg (local_nn μ hf _) (sum_nonneg fun _ _ => local_nn μ hf _)) hi)

lemma pair_cost (μ : Mass (V → ℕ)) (hf : ∀ x ∈ pin L s σ, 0 ≤ f x)
    (hi : i ∈ s) (hj : j ∈ s) (he : H.Adj i j) :
    localCost μ (pin L s σ) (swapTag i j) f ≤ localEnergy H μ L f s σ := by
  have h := single_le_sum (f := fun j => localCost μ (pin L s σ) (swapTag i j) f)
    (fun _ _ => local_nn μ hf _) (mem_filter.mpr ⟨hj,he⟩)
  exact h.trans ((le_add_of_nonneg_left (local_nn μ hf (outside {i}))).trans
    (single_le_sum (f := fun k => localCost μ (pin L s σ) (outside {k}) f +
      ∑ j ∈ s.filter (H.Adj k), localCost μ (pin L s σ) (swapTag k j) f)
      (fun _ _ => add_nonneg (local_nn μ hf _) (sum_nonneg fun _ _ => local_nn μ hf _)) hi))

lemma single_point (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) (hi : i ∈ s) (hx : x ∈ pin L s σ) :
    μ.w x * smallDiff (f x) (P μ L i f x) ≤ localEnergy H μ L f s σ := by
  have hh := local_point μ hf (outside {i}) hx
  rw [given,pin_fiber (singleton_subset_iff.mpr hi) hx] at hh
  exact hh.trans (single_cost H μ hf hi)

omit [DecidableRel G.Adj] in
lemma energy_move (μ : Mass (V → ℕ)) (hf : ∀ x ∈ pin L s σ, 0 ≤ f x)
    (hx : x ∈ pin L s σ) (hy : y ∈ pin L s σ)
    (he : Root.Move G s H.Adj x y) (hr : 0 ≤ K) (hxw : K ≤ μ.w x) (hyw : K ≤ μ.w y) :
    K * hell (f x) (f y) ≤ 4*localEnergy H μ L f s σ := by
  rcases he with ⟨i,hi,h⟩ | ⟨i,hi,j,hj,hij,_,_,_,h₁,h₂,h₃⟩
  · have hh : outside {i} x = outside {i} y := funext fun j => h j (by simpa using j.2)
    exact (local_move μ hf hx hy hh hr hxw hyw).trans
      (mul_le_mul_of_nonneg_left (single_cost H μ hf hi) (by norm_num))
  · have hh : swapTag i j x = swapTag i j y := by
      unfold swapTag
      refine Prod.ext (funext fun k => h₃ k (mem_univ _)
        (fun h => k.2 (mem_insert.mpr (Or.inl h)))
        (fun h => k.2 (mem_insert.mpr (Or.inr (mem_singleton.mpr h))))) ?_
      change s(x i,x j) = s(y i,y j)
      rw [h₁,h₂,Sym2.eq_swap]
    exact (local_move μ hf hx hy hh hr hxw hyw).trans
      (mul_le_mul_of_nonneg_left (pair_cost μ hf hi hj hij) (by norm_num))

end Rising.Soft
end
end


/-! ## MinimumScore -/
section
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma lower_weight (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1)
    (hx : x ∈ space L) (hy : y ∈ pin L s x)
    (ht : 0 ≤ t) (hs : ∀ i ∈ s, t ≤ score B i (G.neighborFinset i) x (x i)) :
    t^s.card * (law G hB).w y ≤ (law G hB).w x := by
  induction s using Finset.induction_on generalizing G y with
  | empty =>
    rw [pin_self hx] at hy
    rw [mem_singleton.mp hy,card_empty,pow_zero,one_mul]
  | @insert i s hi ih =>
    let H := inside G {i}ᶜ
    let z := update y i (x i)
    have hz : z ∈ pin L {i} y :=
      change_mem (mem_singleton_self _) (own (mem_filter.mp hy).1 _) (in_space.mp hx i)
    have hzs : z ∈ pin L s x := by
      refine mem_filter.mpr ⟨(mem_filter.mp hz).1,fun j hj => ?_⟩
      by_cases he : j = i
      · simp [z,he]
      · rw [show z j = y j from update_of_ne he ..]
        exact (mem_filter.mp hy).2 j (by simp [he,hj])
    have h₁ (j) (hj : j ∈ s) : t ≤ score B j (H.neighborFinset j) x (x j) := by
      have hsub : H.neighborFinset j ⊆ G.neighborFinset j :=
        fun k hk => (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hk).1
      exact (hs j (mem_insert_of_mem hj)).trans
        (prod_le_prod_of_subset_of_le_one hsub
          (fun _ _ => (edgeAt_bound (hB _) (h1 _) _ _).1.le)
          (fun _ _ _ => (edgeAt_bound (hB _) (h1 _) _ _).2))
    have hzw : (law H hB).w z = (law H hB).w y := by
      have he : H.neighborFinset i = ∅ := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp [H,inside]
      rw [factor_single H hB hz,factor_single H hB (own (mem_filter.mp hy).1 {i}),he]
      simp [score]
    have iy := ih (G := H) hzs h₁
    rw [hzw] at iy
    have hw : (law G hB).w y ≤ (law H hB).w y := by
      rw [factor_single G hB (own (mem_filter.mp hy).1 {i})]
      exact mul_le_of_le_one_right ((law H hB).pos _).le (score_le hB h1 _ _ _ _)
    rw [card_insert_of_notMem hi,pow_succ,mul_right_comm,
      factor_single G hB (own hx {i})]
    exact mul_le_mul
      (((mul_le_mul_of_nonneg_left hw (pow_nonneg ht _))).trans iy)
      (hs i (mem_insert_self _ _)) ht ((law H hB).pos _).le

lemma weight_scale (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1)
    (hx : x ∈ pin L s σ) (hy : y ∈ pin L s σ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : ∀ i ∈ s, t ≤ score B i (G.neighborFinset i) x (x i)) (hm : s.card ≤ m) :
    t^m * (law G hB).w y ≤ (law G hB).w x := by
  rw [← pin_swap hx] at hy
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' hm) ((law G hB).pos _).le).trans
    (lower_weight hB h1 (mem_filter.mp hx).1 hy ht hs)
end Rising.Soft
end
end


/-! ## CleanSites -/
section
open ColoringFiveQuarters
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

def Spare (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) :=
  ∀ i, G.degree i + 1 ≤ (L i).card

omit [DecidableEq V] in
lemma free (h : Spare G L) (x : V → ℕ) (i : V) :
    ∃ a ∈ L i, ∀ j, G.Adj i j → x j ≠ a := by
  have hh := availCard_ge_sub_degree G L x i
  unfold availCard at hh
  have := h i
  have ha : 0 < (avail G L x i).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp ha
  exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩

omit [DecidableEq V] in
lemma fresh_score {a : ℕ} (B : Sym2 V → ℝ) (hf : ∀ j, G.Adj i j → x j ≠ a) :
    score B i (G.neighborFinset i) x a = 1 := by
  exact prod_eq_one (fun j hj => if_neg (Ne.symm (hf j ((G.mem_neighborFinset _ _).mp hj))))

lemma fresh_weight (hB : ∀ e, 0 < B e) (hx : x ∈ space L) {a : ℕ}
    (ha : a ∈ L i) (hf : ∀ j, G.Adj i j → x j ≠ a) :
    (law G hB).w x = score B i (G.neighborFinset i) x (x i) * (law G hB).w (update x i a) := by
  rw [factor_single G hB (own hx {i}),factor_single G hB
    (change_mem (mem_singleton_self i) (own hx _) ha),update_self,
    fresh_score B hf,mul_one,mul_comm]

lemma clean_max (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1)
    (hx : x ∈ pin L s σ) (hc : Clean G s x) (hy : y ∈ pin L s σ) :
    (law G hB).w y ≤ (law G hB).w x := by
  simpa only [one_pow,one_mul] using weight_scale (G := G) hB h1 hx hy zero_le_one le_rfl
    (fun i hi => (fresh_score B (hc i hi)).ge) (le_refl _)

lemma min_score (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1) (h : Spare G L)
    (hx : x ∈ pin L s σ) (hn : s.Nonempty) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (∀ i ∈ s, t ≤ score B i (G.neighborFinset i) x (x i)) ∧
      ∃ i ∈ s, ∃ y ∈ pin L {i} x, (law G hB).w x ≤ t * (law G hB).w y := by
  obtain ⟨i,hi,ht⟩ := exists_min_image s (fun j => score B j (G.neighborFinset j) x (x j)) hn
  obtain ⟨a,ha,hf⟩ := free h x i
  refine ⟨_,score_pos hB _ _ _ _,score_le hB h1 _ _ _ _,ht,i,hi,_,
    change_mem (mem_singleton_self i) (own (mem_filter.mp hx).1 _) ha,?_⟩
  exact (fresh_weight hB (mem_filter.mp hx).1 ha hf).le
end Rising.Soft
end
end


/-! ## RepairSites -/
section
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma repair (hq : Spare G L) (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) (hx : x ∈ pin L s σ) (hu : u ⊆ s) :
    ∃ y ∈ pin L s σ, Clean G u y ∧ (law G hB).w x ≤ (law G hB).w y ∧
      (law G hB).w x * hell (f x) (f y) ≤ 9^u.card * (4 * localEnergy H (law G hB) L f s σ) := by
  let μ := law G hB
  have hD := energy_nn H μ hf
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨x,hx,by simp [Clean],le_rfl,?_⟩
    change μ.w x * hell (f x) (f x) ≤ (9:ℝ)^((∅:Finset V).card) * (4 * localEnergy H μ L f s σ)
    simp only [hell,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  | @insert i u hi ih =>
    obtain ⟨his,hus⟩ := insert_subset_iff.mp hu
    obtain ⟨y,hy,hc,hle,hstep⟩ := ih hus
    obtain ⟨a,ha,hfree⟩ := free hq y i
    have hz := change_mem his hy ha
    have hw : μ.w y ≤ μ.w (update y i a) := by
      rw [show μ.w y = _ from fresh_weight hB (mem_filter.mp hy).1 ha hfree]
      exact mul_le_of_le_one_left (μ.pos _).le (score_le hB h1 _ _ _ _)
    refine ⟨update y i a,hz,?_,hle.trans hw,?_⟩
    · intro j hj k hjk
      rcases mem_insert.mp hj with rfl | hj
      · rw [update_self,update_of_ne hjk.ne.symm]
        exact hfree k hjk
      · have hji : j ≠ i := by rintro rfl; contradiction
        rw [update_of_ne hji]
        by_cases he : k = i
        · subst k
          rw [update_self]
          exact (hfree j hjk.symm).symm
        · rw [update_of_ne he]
          exact hc j hj k hjk
    · have hp := energy_move (G := G) (H := H) μ hf hy hz
        (Or.inl ⟨i,his,fun j hj => (update_of_ne hj _ _).symm⟩)
        (μ.pos x).le hle (hle.trans hw)
      have h₁ := le_mul_of_one_le_left (b := 4 * localEnergy H μ L f s σ) (by positivity)
        (one_le_pow₀ (n := u.card) (by norm_num : (1:ℝ) ≤ 9))
      rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
      change μ.w x * hell (f x) (f y) ≤ 9^u.card * (4 * localEnergy H μ L f s σ) at hstep
      change μ.w x * hell (f x) (f (update y i a)) ≤ 9 * (9^u.card * (4 * localEnergy H μ L f s σ))
      linarith only [hstep,hp,h₁,hD,mul_le_mul_of_nonneg_left
        (hell_triangle (f x) (f y) (f (update y i a))) (μ.pos x).le]

end Rising.Soft
end
end


/-! ## CleanPaths -/
section
open ColoringFiveQuarters Endpoint.Pinning
open Rising.Low (touching)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

def Targets (G H : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) :=
  ∀ i j, G.Adj i j → Root.Tight G L i → Root.Tight G L j → H.Adj i j

lemma clean_pin :
    x ∈ pinned (touching G s) L s σ ↔ x ∈ pin L s σ ∧ Clean G s x := by
  rw [pinned,mem_filter,mem_Ω_iff,pin,mem_filter]
  constructor
  · rintro ⟨⟨hc,hp⟩,he⟩
    exact ⟨⟨in_space.mpr hc,he⟩,fun i hi j hij => (hp i j ⟨hij,Or.inl hi⟩).symm⟩
  · rintro ⟨⟨hc,he⟩,hp⟩
    refine ⟨⟨in_space.mp hc,fun i j h => ?_⟩,he⟩
    rcases h.2 with hi | hj
    · exact (hp i hi j h.1).symm
    · exact hp j hj i h.1.symm

omit [DecidableRel H.Adj] in
lemma proper_paths (hq : Spare G L) (ht : Targets G H L)
    (hx : x ∈ pin L s σ) (hc : Clean G s x) (hy : y ∈ pin L s σ) (hd : Clean G s y)
    (hr : 0 < r) (hD : 0 ≤ D)
    (step : ∀ x ∈ pin L s σ, Clean G s x → ∀ y ∈ pin L s σ, Clean G s y →
      Root.Move (touching G s) s H.Adj x y → r * hell (f x) (f y) ≤ D) :
    r * hell (f x) (f y) ≤ (25:ℝ)^s.card * D := by
  have hle (i) : (touching G s).degree i ≤ G.degree i :=
    SimpleGraph.degree_le_of_le (v := i) (fun _ _ he => he.1)
  have hL (i : V) : (touching G s).degree i + 1 ≤ (L i).card :=
    (Nat.succ_le_succ (hle i)).trans (hq i)
  have htight (i : V) (hi : Root.Tight (touching G s) L i) : Root.Tight G L i :=
    le_antisymm (hi.le.trans (Nat.succ_le_succ (hle i))) (hq i)
  let T := pinned (touching G s) L s σ
  have hm (x) (hx : x ∈ T) (y) (hy : y ∈ T) (h : Root.Move (touching G s) s H.Adj x y) :
      |Real.sqrt (f x) - Real.sqrt (f y)| ≤ Real.sqrt (D/r) := by
    obtain ⟨hx,hc⟩ := clean_pin.mp hx
    obtain ⟨hy,hd⟩ := clean_pin.mp hy
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,le_div_iff₀ hr,mul_comm]
    exact step _ hx hc _ hy hd h
  have h := Root.paths (f := fun x => Real.sqrt (f x)) hL (fun i _ j _ h hi hj => ht i j h.1 (htight i hi) (htight j hj))
    (Real.sqrt_nonneg (D/r)) hm (clean_pin.mpr ⟨hx,hc⟩) (clean_pin.mpr ⟨hy,hd⟩)
  have he := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [mul_pow,Real.sq_sqrt (div_nonneg hD hr.le),← pow_mul,mul_comm s.card,pow_mul,
    show (5:ℝ)^2 = 25 by norm_num] at he
  unfold hell
  refine (mul_le_mul_of_nonneg_left he hr.le).trans_eq ?_
  field_simp

end Rising.Soft
end
end


/-! ## CleanAnchor -/
section
open Rising.Low (pathPrice)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma pin_size (hQ : 1 ≤ Q) (hL : ∀ i ∈ s, (L i).card ≤ Q)
    (hσ : σ ∈ space L) (hs : s.card ≤ m) :
    ((pin L s σ).card : ℝ) ≤ (Q:ℝ)^m := by
  rw [← pinList_eq hσ s,Fintype.card_piFinset]
  have he : (∏ i, (pinList L s σ i).card) = ∏ i ∈ s, (L i).card := by
    rw [← prod_subset (subset_univ s) (f := fun i => (pinList L s σ i).card)
      (fun i _ hi => by simp [pinList,hi])]
    exact prod_congr rfl fun i hi => by simp [pinList,hi]
  rw [he]
  have h : (∏ i ∈ s, (L i).card) ≤ Q^s.card := by
    rw [← prod_const]
    exact prod_le_prod' hL
  exact_mod_cast h.trans (Nat.pow_le_pow_right hQ hs)

theorem anchors (hq : Spare G L) (ht : Targets G H L)
    (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1)
    (hσ : σ ∈ space L) (hs : s.card ≤ m) (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) :
    ∃ z ∈ pin L s σ, ∀ x ∈ pin L s σ,
      (law G hB).w x * hell (f x) (f z) ≤
      pathPrice m * localEnergy H (law G hB) L f s σ := by
  let μ := law G hB
  let D := localEnergy H μ L f s σ
  have hD : 0 ≤ D := energy_nn _ _ hf
  obtain ⟨z,hz,hcz,_,_⟩ := repair hq hB h1 H hf (own hσ s) Subset.rfl
  refine ⟨z,hz,fun x hx => ?_⟩
  obtain ⟨y,hy,hcy,_,hxy⟩ := repair hq hB h1 H hf hx Subset.rfl
  have hyz : μ.w x * hell (f y) (f z) ≤ (25:ℝ)^s.card * (4*D) := by
    apply proper_paths hq ht hy hcy hz hcz (μ.pos x) (by positivity)
    exact fun v hv hc w hw hd hm => energy_move μ hf hv hw hm (μ.pos x).le
      (clean_max hB h1 hv hc hx) (clean_max hB h1 hw hd hx)
  have h₁ : μ.w x * hell (f x) (f y) ≤ (9:ℝ)^m*(4*D) :=
    hxy.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity : 0 ≤ 4*D))
  have h₂ := hyz.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs)
    (by positivity))
  change μ.w x * hell (f x) (f z) ≤ pathPrice m * D
  unfold pathPrice
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (hell_triangle (f x) (f y) (f z)) (μ.pos x).le,
    mul_nonneg (by positivity : 0 ≤ (25:ℝ)^m) hD]

lemma heavy_mean (ν : Mass (V → ℕ)) (hi : i ∈ s) (hx : x ∈ pin L s σ)
    (hf : ∀ x ∈ pin L s σ, 0 ≤ f x)
    (hB : 0 < t) (hy : ∃ y ∈ pin L {i} x, ν.w x ≤ t * ν.w y)
    (hh : Z ν (pin L s σ) * E ν (pin L s σ)
      (fun y => hell (f y) (E ν (pin L s σ) f)) ≤ K) :
    ν.w x * (hell (P ν L i f x) (E ν (pin L s σ) f) / t) ≤ K := by
  let z := E ν (pin L s σ) f
  let A := pin L {i} x
  have hA : A.Nonempty := pin_ne (mem_filter.mp hx).1 _
  have has : A ⊆ pin L s σ := by
    unfold A
    rw [← pin_fiber (singleton_subset_iff.mpr hi) hx]
    exact filter_subset _ _
  obtain ⟨y,hy,hxy⟩ := hy
  have hw : ν.w x / t ≤ Z ν A := by
    rw [div_le_iff₀ hB,mul_comm]
    exact hxy.trans (mul_le_mul_of_nonneg_left (weight_le_Z hy) hB.le)
  rw [← mul_div_assoc, mul_div_right_comm, hell_swap]
  refine (mul_le_mul_of_nonneg_right hw (hell_nn _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hell_mean ν hA (fun _ hy => hf _ (has hy))
    (E_nonneg ν _ hf)) (Z_nn ν A)).trans ?_
  apply le_trans _ hh
  rw [Z_mul_E,Z_mul_E]
  change ∑ y ∈ A, ν.w y * hell z (f y) ≤ ∑ y ∈ pin L s σ, ν.w y * hell (f y) z
  simp_rw [hell_swap z]
  exact sum_le_sum_of_subset_of_nonneg has fun y _ _ => mul_nonneg (ν.pos y).le (hell_nn _ _)
end Rising.Soft
end
end


/-! ## ColdAtom -/
section
open Rising.Low (atom_nn atomPrice meanPrice pathPrice path_pos)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma atom (H : SimpleGraph V) [DecidableRel H.Adj] (hB : ∀ e, 0 < B e)
    (h1 : ∀ e, B e ≤ 1) (hq : Spare G L) (hQ : 1 ≤ Q) (hs : s.card ≤ m) (hf : ∀ x ∈ pin L s σ, 0 ≤ f x)
    (hmean : 0 < E (law G hB) (pin L s σ) f) (hx : x ∈ pin L s σ)
    (hcard : ((pin L s σ).card : ℝ) ≤ (Q : ℝ)^m)
    {D' : ℝ} (hen : localEnergy H (law G hB) L f s σ ≤ D')
    (hhell : ∀ x ∈ pin L s σ, (law G hB).w x * hell (f x) (E (law G hB) (pin L s σ) f)
      ≤ meanPrice Q m * D') :
    (law G hB).w x * smallDiff (f x) (E (law G hB) (pin L s σ) f) ≤ atomPrice Q m * D' := by
  let ν := law G hB
  let T := pin L s σ
  let M := E ν T f
  let D := D'
  let N := (Q : ℝ)^m
  let hPrice := meanPrice Q m
  let d := Q*m
  have hD : 0 ≤ D := (energy_nn H ν hf).trans hen
  have hH : 0 ≤ hPrice := by unfold hPrice meanPrice pathPrice; positivity
  have hn : 1 ≤ N := le_trans (by exact_mod_cast
    (show 1 ≤ (pin L s σ).card from card_pos.mpr ⟨x,hx⟩)) hcard
  have hxw := (ν.pos x).le
  have hft := hf x hx
  have hl : ν.w x * hell (f x) M ≤ hPrice*D := hhell _ hx
  have hd' : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  let A := 20 + 4 * N
  have hA : 0 ≤ A := by unfold A; positivity
  have low (hle : smallDiff (f x) M ≤ A * hell (f x) M) :
      ν.w x * smallDiff (f x) M ≤ atomPrice Q m * D := by
    calc
      _ ≤ ν.w x * (A * hell (f x) M) := mul_le_mul_of_nonneg_left hle hxw
      _ ≤ A * (hPrice * D) := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hl hA
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (show 0 ≤ ((d : ℝ)+1)*(1+4*(N*hPrice)) by positivity)) hD
  by_cases hgood : Clean G s x
  · have hcap := cap_ratio (show 0 ≤ (1:ℝ) by norm_num) hx hf hcard
      (fun y hy => by rw [one_mul]; exact clean_max hB h1 hx hgood hy)
    rw [mul_one] at hcap
    exact low (diff_bounded hmean hft hn hcap)
  have hne : s.Nonempty := by
    by_contra h
    exact hgood (fun i hi => (h ⟨i,hi⟩).elim)
  obtain ⟨t,ht,ht',hmin,i,hi,y,hyx,hw⟩ := min_score hB h1 hq hx hne
  let a := P ν L i f x
  by_cases ha : 0 < a
  case neg =>
    have hfib : ∀ v ∈ pin L {i} x, 0 ≤ f v := by
      intro v hv
      rw [← pin_fiber (singleton_subset_iff.mpr hi) hx] at hv
      exact hf _ (mem_filter.mp hv).1
    have hx' := own (mem_filter.mp hx).1 {i}
    have hz : f x = 0 := hft.eq_or_lt.elim Eq.symm fun h' =>
      False.elim (ha (mean_pos ν _ ⟨x,hx'⟩ hfib ⟨x,hx',h'⟩))
    refine low (diff_bounded hmean hft hn ?_)
    rw [hz]
    exact mul_nonneg (zero_le_one.trans hn) hmean.le
  have hcap := cap_ratio (pow_nonneg ht.le d) hx hf hcard
    (fun z hz => weight_scale hB h1 hx hz ht.le ht' hmin (hs.trans (Nat.le_mul_of_pos_left m hQ)))
  have hrare := diff_rare hmean hft ha hn ht
    hcap
  have haH : ν.w x * (hell a M / t) ≤ N * (hPrice*D) :=
    heavy_mean ν hi hx hf ht ⟨y,hyx,hw⟩ (sum_cap hcard (mul_nonneg hH hD) hhell)
  have had : ν.w x * smallDiff (f x) a ≤ D := (single_point H ν hf hi hx).trans hen
  change ν.w x * smallDiff (f x) M ≤ (A*hPrice + ((d:ℝ)+1)*(1+4*(N*hPrice)))*D
  refine (mul_le_mul_of_nonneg_left hrare hxw).trans ?_
  change ν.w x * (A * hell (f x) M + ((d:ℝ)+1) * (smallDiff (f x) a + 4*(hell a M/t))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hA,
    mul_le_mul_of_nonneg_left had (by positivity : 0 ≤ (d:ℝ)+1),
    mul_le_mul_of_nonneg_left haH (by positivity : 0 ≤ (d:ℝ)+1)]

end Rising.Soft
end
end


/-! ## ColdBase -/
section
open Rising.Low (atom_nn atomPrice meanPrice pathPrice path_pos)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

theorem cold_base (hq : Spare G L) (htgt : Targets G H L)
    (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1) (hQ : 1 ≤ Q)
    (hlist : ∀ i ∈ s, (L i).card ≤ Q)
    (hσ : σ ∈ space L) (hs : s.card ≤ m) (hf : ∀ x ∈ space L, 0 ≤ f x) :
    cost (law G hB) (pin L s σ) f ≤
      (Q:ℝ)^m * atomPrice Q m * localEnergy H (law G hB) L f s σ := by
  let μ := law G hB
  let T := pin L s σ
  let D := localEnergy H μ L f s σ
  have hf' (x) (hx : x ∈ T) : 0 ≤ f x := hf x (mem_filter.mp hx).1
  have hD := energy_nn H μ hf'
  have ht := pin_ne hσ s
  have hcard := pin_size hQ hlist hσ hs
  change Z μ T * ent μ T f ≤ (Q:ℝ)^m * atomPrice Q m * D
  by_cases hp : ∃ x ∈ T, 0 < f x
  · obtain ⟨z,hz,h⟩ := anchors hq htgt hB h1 hσ hs hf'
    have hh := anchor_bound hf' hcard (mul_nonneg (path_pos m).le hD) z hz h
    simp only [← mul_assoc] at hh
    rw [← E_diff μ ht,mul_assoc]
    refine sum_cap hcard (mul_nonneg (atom_nn _ _) hD) fun x hx => ?_
    exact atom H hB h1 hq hQ hs hf' (mean_pos μ T ht hf' hp) hx hcard le_rfl hh
  · push Not at hp
    have hz (x) (hx : x ∈ T) := le_antisymm (hp x hx) (hf' x hx)
    have hzero : ent μ T f = 0 := by
      unfold ent
      rw [E_congr μ T (g := fun _ => Optimal.phi 0) (fun x hx => by rw [hz x hx]),
        E_congr μ T (g := fun _ => 0) hz,E_const μ T ht,E_const μ T ht,sub_self]
    rw [hzero,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (atom_nn _ _)) hD

end Rising.Soft
end
end


/-! ## Noncold -/
section
open Potts.Counting (mem_mono_mk)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

abbrev cold (G : SimpleGraph V) (B : Sym2 V → ℝ) (t : ℝ) := strong G B (1-t)

def warm (B : Sym2 V → ℝ) (t : ℝ) (e : Sym2 V) := if B e < t then 1 else B e

omit [Fintype V] [DecidableEq V] in
lemma warm_pos (hB : ∀ e, 0 < B e) (t : ℝ) (e : Sym2 V) : 0 < warm B t e := by
  unfold warm
  split
  · exact zero_lt_one
  · exact hB _

omit [Fintype V] [DecidableEq V] in
lemma warm_le (h1 : ∀ e, B e ≤ 1) (t : ℝ) (e : Sym2 V) : warm B t e ≤ 1 := by
  unfold warm
  split
  · exact le_rfl
  · exact h1 _

lemma split_law (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e)
    (t : ℝ) (x : V → ℕ) :
    (law G hB).w x = (law (cold G B t) hB).w x * (law G (warm_pos hB t)).w x := by
  have he : mono (cold G B t) x = (mono G x).filter (fun e => B e < t) := by
    ext e
    induction e using Sym2.ind with
    | h i j =>
      rw [mem_mono_mk,mem_filter,mem_mono_mk]
      change (G.Adj i j ∧ 1-t < 1-B s(i,j)) ∧ _ ↔ _
      rw [sub_lt_sub_iff_left]
      tauto
  change (∏ e ∈ mono G x, B e) =
    (∏ e ∈ mono (cold G B t) x, B e) * ∏ e ∈ mono G x, warm B t e
  rw [he,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  unfold warm
  split <;> simp

lemma edge_floor {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (ht : 0 < t)
    (a b : ℕ) : Real.exp (-(1-p)/t) ≤ edgeAt (if p < t then 1 else p) a b := by
  have hu : Real.exp (-(1-p)/t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h1)) ht.le)
  unfold edgeAt
  split
  · split
    · exact hu
    · rename_i h
      apply (Real.exp_le_exp.mpr (le_trans _ (Real.one_sub_inv_le_log_of_pos hp))).trans
        (Real.exp_log hp).le
      rw [show 1 - p⁻¹ = -(1-p)/p by field_simp; ring,neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr h1) ht (le_of_not_gt h)
  · exact hu

omit [DecidableEq V] in
lemma warm_floor (h : Slack G L B S) (hm : ∀ i, totalDeg G B i ≤ D)
    (ht : 0 < t) (i : V) (x : V → ℕ) (a : ℕ) :
    Real.exp (-D/t) ≤ score (warm B t) i (G.neighborFinset i) x a := by
  refine le_trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (hm i)) ht.le)) ?_
  rw [totalDeg,← sum_neg_distrib,sum_div,Real.exp_sum]
  exact prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ => edge_floor (h.low _) (h.high _) ht _ _)

end Rising.Soft
end
end


/-! ## RelativeCost -/
section
open Rising.Low (atom_nn atomPrice meanPrice pathPrice path_pos)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma warm_comparison (h : Slack G L B S) (hd : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D)
    (ht : 0 < t) (hσ : σ ∈ space L) (hs : s.card ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ pin L s σ,
      (law G h.low).w x ≤ C * (law (cold G B t) h.low).w x ∧
      (law (cold G B t) h.low).w x ≤ (Real.exp (-D/t)^m*C)⁻¹ * (law G h.low).w x := by
  let ω := law G (warm_pos h.low t)
  obtain ⟨z,hz,hu⟩ := exists_max_image (pin L s σ) ω.w (pin_ne hσ _)
  refine ⟨ω.w z,ω.pos z,fun x hx => ?_⟩
  have hb : Real.exp (-D/t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) ht.le)
  have hw : Real.exp (-D/t)^m * ω.w z ≤ ω.w x :=
    weight_scale (warm_pos h.low t) (warm_le h.high t) hx hz (Real.exp_pos _).le
      hb (fun i _ => warm_floor h hm ht i x _) hs
  let ν := law (cold G B t) h.low
  rw [split_law G h.low t x]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hu x hx) (ν.pos x).le
  · rw [← div_eq_inv_mul,le_div_iff₀ (mul_pos (pow_pos (Real.exp_pos _) _) (ω.pos z))]
    exact mul_le_mul_of_nonneg_left hw (ν.pos x).le

def baseCost (D t : ℝ) (Q m : ℕ) :=
  1 + (Q:ℝ)^m * atomPrice Q m / Real.exp (-D/t)^m

lemma base_unit (D t : ℝ) (Q m : ℕ) : 1 ≤ baseCost D t Q m := by
  unfold baseCost
  have := atom_nn Q m
  exact le_add_of_nonneg_right (by positivity)

lemma cold_compare (h : Slack G L B S) (hd : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D)
    (ht : 0 < t) (hq : Spare (cold G B t) L) (htgt : Targets (cold G B t) H L)
    (hQ : 1 ≤ Q) (hlist : ∀ i ∈ s, (L i).card ≤ Q)
    (hσ : σ ∈ space L) (hs : s.card ≤ m) (hf : ∀ x ∈ space L, 0 ≤ f x) :
    cost (law G h.low) (pin L s σ) f ≤
      baseCost D t Q m * localEnergy H (law G h.low) L f s σ := by
  let T := pin L s σ
  let μ := law G h.low
  have hf' (x) (hx : x ∈ T) := hf x (mem_filter.mp hx).1
  obtain ⟨C,hC,hw⟩ := warm_comparison h hd hm ht hσ hs
  have h₁ := cost_le (fun x hx => (hw x hx).1) hf'
  have h₂ := cold_base hq htgt h.low h.high hQ hlist hσ hs hf
  have h₃ := energy_le H hf' (fun x hx => (hw x hx).2)
  have ha := atom_nn Q m
  refine h₁.trans ((mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃
    (by positivity))) hC.le).trans ?_)
  let K := (Q:ℝ)^m * atomPrice Q m
  have he : 0 < Real.exp (-D/t)^m := by positivity
  calc
    _ = K / Real.exp (-D/t)^m * localEnergy H μ L f s σ := by unfold K μ; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (energy_nn H μ hf')

end Rising.Soft
end
end


/-! ## SmallExchange -/
section
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

def listLimit (D : ℝ) := ⌈4*D⌉₊+1

def finiteCost (r D t : ℝ) (m : ℕ) :=
  baseCost D t (listLimit D) m * (listCost r)^m

lemma finite_pos (r D t : ℝ) (m : ℕ) : 0 < finiteCost r D t m :=
  zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le (base_unit _ _ _ _)
    (one_le_pow₀ (list_cost_pos _)))

theorem small_exchange {U : Finset V}
    (h : Regular G L B S r) (hd : 0 ≤ D) (hm : ∀ i, totalDeg G B i ≤ D)
    (ht : 0 < t) (hq : Spare (cold G B t) L) (htgt : Targets (cold G B t) H L)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (hu : s ⊆ U) (hs : s.card ≤ m) (hσ : σ ∈ space L) :
    Pays (law G h.low) L f (charge U H (law G h.low) L f) s σ
      (fun _ => finiteCost r D t m) := by
  let μ := law G h.low
  let Q := listLimit D
  let K := baseCost D t Q m
  have hk : 1 ≤ K := base_unit _ _ _ _
  refine trim h hm hk hf (fun i x _ => charge_le U H μ hf i x) ?_ hu hs hσ
  intro u hu hs hlist x hx
  have hQ : 1 ≤ Q := Nat.succ_pos _
  have hlist' (i) (hi : i ∈ u) : (L i).card ≤ Q :=
    (Nat.cast_le.mp ((hlist i hi).trans (Nat.le_ceil _))).trans (Nat.le_succ _)
  have h₁ := cold_compare h.toSlack hd hm ht hq htgt hQ hlist' hx hs hf
  have h₂ := charge_energy H μ hf u hu x
  rw [Pays,← mul_sum]
  apply le_of_mul_le_mul_left _ (Z_pos μ _ (pin_ne hx u))
  rw [mul_left_comm]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hk))

def cutoff (r : ℝ) := (r-1) * ceilingScale r

lemma cutoff_nn (hr : 1 ≤ r) : 0 ≤ cutoff r :=
  mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _)

omit [DecidableEq V] in
lemma cutoff_le (h : Regular G L B S r) (hs : S ≤ ceilingScale r) (i : V) :
    totalDeg G B i ≤ cutoff r :=
  (h.scale i).trans (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.unit))

def scaleOf (hr : 1 ≤ r) : Scale r (cutoff r) := select hr (cutoff_nn hr)

def exchangeCost (hr : 1 ≤ r) (t : ℝ) :=
  let M := scaleOf hr
  max 1 (max (highCost r) (M.budget (finiteCost r (cutoff r) t M.k)))

lemma exchange_unit (hr : 1 ≤ r) (t : ℝ) : 1 ≤ exchangeCost hr t := le_max_left _ _

end Rising.Soft
end
end


/-! ## SoftExchange -/
section
/-! # Entropy with exchanges under arbitrary pinnings -/
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma high_bound (h : Regular G L B S r) (hl : ceilingScale r ≤ S)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (s : Finset V) (hσ : σ ∈ space L) (t : ℝ) :
    Pays (law G h.low) L f (oneSite (law G h.low) L f) s σ
      (fun _ => exchangeCost h.unit t) :=
  pay_mono (fun i x _ => one_nn _ hf i x) (high h hl hf s hσ)
    (fun _ _ => (le_max_left _ _).trans (le_max_right _ _))

theorem swap_entropy (h : Regular G L B S r)
    (ht : 0 < t) (hq : Spare (cold G B t) L) (htgt : Targets (cold G B t) H L)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (s : Finset V) (hσ : σ ∈ space L) :
    Pays (law G h.low) L f (charge s H (law G h.low) L f) s σ
      (fun _ => exchangeCost h.unit t) := by
  let μ := law G h.low
  let J := charge s H μ L f
  let C := exchangeCost h.unit t
  rcases le_total (ceilingScale r) S with hl | hl
  · apply (high_bound h hl hf s hσ t).trans
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (E_mono μ _ fun x _ => charge_le s H μ hf i x) (zero_le_one.trans (exchange_unit _ _))
  let M := scaleOf h.unit
  have hj (i x) (_ : x ∈ space L) : 0 ≤ J i x := charge_nn s H μ hf i x
  have hd := cutoff_nn h.unit
  have hm := cutoff_le h hl
  have he := Scale.bounded_to_global h hd hm (finite_pos r (cutoff r) t M.k) M hf hj
    (fun _ hu hs _ hx => small_exchange h hd hm ht hq htgt hf hu hs hx) s (Subset.refl s) hσ
  exact pay_mono hj he (fun _ _ => (le_max_right _ _).trans (le_max_right _ _))

end Rising.Soft
end
end


/-! ## SignedProduct -/
section
/-! # Product tensorization from the signed entropy comparison -/
open Finset Thermal
open Real (sqrt)
open Optimal (smallDiff)
noncomputable section
namespace Rising.Glue
variable {X Y : Type} {μ : Mass X} {T : Finset X} {f g u v : X → ℝ}
  {K D : ℝ}

lemma signed {t a b m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < t → 0 < a ∧ 0 < b) :
    m * smallDiff t m ≤ m * (smallDiff t a + smallDiff t b) + (a-m) * (b-m) := by
  rw [diff_eq,diff_eq,diff_eq]
  rcases ht.eq_or_lt with hh|hh
  · subst t
    nlinarith only [mul_nonneg ha hb]
  obtain ⟨ha',hb'⟩ := h hh
  have hv := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha' hb') (mul_pos hh hm))
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul ha'.ne' hb'.ne',
    Real.log_mul hh.ne' hm.ne'] at hv
  have hl := mul_le_mul_of_nonneg_right hv (mul_pos hh hm).le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (mul_pos hh hm).ne'] at hl
  linarith only [hl]

lemma product (ht : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x)
    (hu : Good μ T f u) (hv : Good μ T f v)
    (hcov : let m := E μ T f; E μ T (fun x => (u x - m) * (v x - m)) = 0) :
    ent μ T f ≤ loss μ T f u + loss μ T f v := by
  let m := E μ T f
  by_cases hp : ∃ x ∈ T, 0 < f x
  · have hm : 0 < m := mean_pos μ T ht hf hp
    have hs := E_mono μ T (fun x hx => signed (hf x hx) hm (hu.nn _ hx) (hv.nn _ hx)
      (fun h => ⟨hu.pos _ hx h,hv.pos _ hx h⟩))
    rw [E_smul,E_diff μ ht,E_add,E_smul,E_add,hcov,add_zero] at hs
    exact le_of_mul_le_mul_left hs hm
  · push Not at hp
    have heq (x) (hx : x ∈ T) := le_antisymm (hp x hx) (hf x hx)
    have hz : ent μ T f = 0 := by
      unfold ent
      rw [E_congr μ T (g := fun _ => Optimal.phi 0) (fun x hx => by rw [heq x hx]),
        E_congr μ T (g := fun _ => 0) heq,E_const _ _ ht,E_const _ _ ht,sub_self]
    rw [hz]
    exact add_nonneg
      ((E_nonneg _ _ fun _ _ => hell_nn _ _).trans hu.sqrt_le)
      ((E_nonneg _ _ fun _ _ => hell_nn _ _).trans hv.sqrt_le)

end Rising.Glue
end
end


/-! ## DoubleAverage -/
section
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma separated (hB : ∀ e, 0 < B e) (hn : ¬ G.Adj i j)
    (hx : x ∈ pin L {i,j} σ) (hy : y ∈ pin L {i,j} σ) (f : (V → ℕ) → ℝ) :
    P (law G hB) L i (P (law G hB) L j f) x =
    P (law G hB) L i (P (law G hB) L j f) y := by
  have he (k) (hk : k ∉ ({i,j} : Finset V)) : x k = y k :=
    ((mem_filter.mp hx).2 _ hk).trans ((mem_filter.mp hy).2 _ hk).symm
  have hc (a) : score B i (G.neighborFinset i) x a = score B i (G.neighborFinset i) y a := by
    refine prod_congr rfl fun k hk => ?_
    have h := (G.mem_neighborFinset _ _).mp hk
    have hs : k ∉ ({i,j} : Finset V) := by
      simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact h.ne rfl
      · exact hn h
    rw [he _ hs]
  have hg (a) (ha : a ∈ L i) :
      pin L {j} (update x i a) = pin L {j} (update y i a) := by
    apply pin_swap
    refine mem_filter.mpr ⟨(mem_filter.mp (change_mem (mem_insert_self i {j}) hx ha)).1,?_⟩
    intro k hk
    by_cases h : k = i
    · subst k; simp
    · rw [update_of_ne h,update_of_ne h]
      exact he k (by simp only [mem_insert,not_or]; exact ⟨h,hk⟩)
  rw [avg_eq G hB (mem_filter.mp hx).1,avg_eq G hB (mem_filter.mp hy).1]
  have hm : norm G L B x i = norm G L B y i := sum_congr rfl fun a _ => hc a
  rw [hm]
  refine congrArg (· / norm G L B y i) (sum_congr rfl fun a ha => ?_)
  rw [hc,P,P,hg a ha]

lemma independent (hB : ∀ e, 0 < B e) (hn : ¬ G.Adj i j)
    (hx : x ∈ pin L {i,j} σ) (f : (V → ℕ) → ℝ) :
    P (law G hB) L i (P (law G hB) L j f) x = E (law G hB) (pin L {i,j} σ) f := by
  let μ := law G hB
  let T := pin L {i,j} σ
  have hu : T.Nonempty := ⟨x,hx⟩
  calc
    _ = E μ T (fun _ => P μ L i (P μ L j f) x) := (E_const μ T hu _).symm
    _ = E μ T (P μ L i (P μ L j f)) :=
      E_congr μ T fun _ hy => separated hB hn hx hy f
    _ = _ := by
      unfold T
      rw [E_P μ (mem_insert_self i {j}),E_P μ (show j ∈ ({i,j} : Finset V) by simp)]

end Rising.Soft
end
end


/-! ## ProductCost -/
section
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

lemma decorrelated (hB : ∀ e, 0 < B e) (hn : ¬ G.Adj i j) (f : (V → ℕ) → ℝ)
    (hσ : σ ∈ space L) :
    let μ := law G hB
    let T := pin L {i,j} σ
    let A := given μ T (outside {i}) f
    let C := given μ T (outside {j}) f
    let m := E μ T f
    E μ T (fun x => (A x-m) * (C x-m)) = 0 := by
  intro μ T A C m
  have hi : ({i} : Finset V) ⊆ {i,j} := by simp
  have hj : ({j} : Finset V) ⊆ {i,j} := by simp
  rw [← E_given μ T (outside {i})]
  refine (E_congr μ T (g := fun _ => 0) ?_).trans (E_const μ T (pin_ne hσ _) _)
  intro x hx
  let F := T.filter (fun y => outside {i} y = outside {i} x)
  have hF : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hc : E μ F C = m := by
    refine (E_congr μ F (g := P μ L j f) (fun y hy => ?_)).trans ?_
    · unfold C given T
      rw [pin_fiber hj (mem_filter.mp hy).1]; rfl
    · unfold F T
      rw [pin_fiber hi hx]
      exact independent hB hn hx f
  refine (E_congr μ F (g := fun y => (A x-m)*(C y-m)) ?_).trans ?_
  · exact fun y hy => by simp only [A,given,(mem_filter.mp hy).2]
  · rw [E_smul,E_sub,E_const μ F hF,hc,sub_self,mul_zero]

theorem product_cost (hB : ∀ e, 0 < B e) (hn : ¬ G.Adj i j) (hσ : σ ∈ space L)
    (hf : ∀ x ∈ pin L {i,j} σ, 0 ≤ f x) :
    let μ := law G hB
    let T := pin L {i,j} σ
    cost μ T f ≤ localCost μ T (outside {i}) f + localCost μ T (outside {j}) f := by
  intro μ T
  have he := Glue.product (pin_ne hσ {i,j}) hf (Glue.given_good (outside {i}) μ hf)
    (Glue.given_good (outside {j}) μ hf) (decorrelated hB hn f hσ)
  rw [Glue.given_loss,Glue.given_loss] at he
  unfold cost localCost
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left he (Z_nn _ _)

end Rising.Soft
end
end


/-! ## RemoveEdge -/
section
open Potts.Counting (mem_mono_mk)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}

abbrev without (G : SimpleGraph V) (i j : V) := G.deleteEdges {s(i,j)}

lemma omit_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1) (i j : V) (x : V → ℕ) :
    let μ := law G hB
    let ν := law (without G i j) hB
    μ.w x ≤ 1 * ν.w x ∧ ν.w x ≤ (B s(i,j))⁻¹ * μ.w x := by
  intro μ ν
  have he : mono (without G i j) x = (mono G x).erase s(i,j) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mem_mono_mk,without,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,mem_erase]
      tauto
  have hu := h1 s(i,j)
  have hl := hB s(i,j)
  rw [one_mul,← div_eq_inv_mul,le_div_iff₀ hl,mul_comm]
  have hw := (ν.pos x).le
  by_cases h : s(i,j) ∈ mono G x
  · have ha : μ.w x = B s(i,j) * ν.w x := by
      change (∏ e ∈ mono G x, B e) = B s(i,j) * ∏ e ∈ mono (without G i j) x, B e
      rw [he,mul_prod_erase _ _ h]
    rw [ha]
    exact ⟨mul_le_of_le_one_left hw hu,le_rfl⟩
  · have ha : ν.w x = μ.w x := by
      change (∏ e ∈ mono (without G i j) x, B e) = ∏ e ∈ mono G x, B e
      rw [he,erase_eq_of_notMem h]
    rw [← ha]
    exact ⟨le_rfl,mul_le_of_le_one_left hw hu⟩

theorem edge_cost (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1) (hσ : σ ∈ space L)
    (hf : ∀ x ∈ pin L {i,j} σ, 0 ≤ f x) :
    let μ := law G hB
    let T := pin L {i,j} σ
    B s(i,j) * cost μ T f ≤ localCost μ T (outside {i}) f + localCost μ T (outside {j}) f := by
  intro μ T
  have hn : ¬ (without G i j).Adj i j := by simp [without]
  have he := product_cost hB hn hσ hf
  have hμ := cost_le (fun x _ => (omit_edge G hB h1 i j x).1) hf
  have hν (k : V) := local_le (fun x _ => (omit_edge G hB h1 i j x).2) hf (outside {k})
  rw [one_mul] at hμ
  have hu := hμ.trans (he.trans (add_le_add (hν i) (hν j)))
  rw [← mul_add,← div_eq_inv_mul,le_div_iff₀ (hB _),mul_comm] at hu
  exact hu
end Rising.Soft
end
end


/-! ## ListEvolution -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

section
variable (μ : Mass (V → ℕ)) (L : V → Finset ℕ)
def dist (f : (V → ℕ) → ℝ) := (1/2 : ℝ) * E μ (space L) (fun x => |f x - 1|)

def density (f : (V → ℕ) → ℝ) :=
  (∀ x ∈ space L, 0 ≤ f x) ∧ E μ (space L) f = 1

def initial (x z : V → ℕ) :=
  if x = z then Z μ (space L) / μ.w z else 0


end

lemma initial_density (μ : Mass (V → ℕ)) (hx : x ∈ space L) :
    density μ L (initial μ L x) := by
  have hp := Z_pos μ (space L) ⟨x,hx⟩
  refine ⟨fun z _ => ?_, ?_⟩
  · unfold initial
    split
    · exact div_nonneg hp.le (μ.pos _).le
    · exact le_rfl
  · simp only [E,initial,mul_ite,mul_zero,sum_ite_eq,if_pos hx,
      mul_div_cancel₀ _ (μ.pos x).ne',div_self hp.ne']


def refresh (ν : Mass (V → ℕ)) (L : V → Finset ℕ) (a : Finset V)
    (f : (V → ℕ) → ℝ) (x : V → ℕ) := E ν (pin L a x) f

lemma refresh_nn (ν : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (a : Finset V) (x : V → ℕ) : 0 ≤ refresh ν L a f x :=
  E_nonneg _ _ fun y hy => hf y (mem_filter.mp hy).1

lemma refresh_tower (ν : Mass (V → ℕ)) (ha : a ⊆ s) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) :
    refresh ν L s (refresh ν L a f) = refresh ν L s f := by
  funext x
  refine Eq.trans ?_ (E_given ν (pin L s x) (outside a) f)
  refine E_congr _ _ fun y hy => ?_
  rw [given, pin_fiber ha hy]
  rfl

lemma E_refresh (ν : Mass (V → ℕ)) (L : V → Finset ℕ) (a : Finset V) (f : (V → ℕ) → ℝ) :
    E ν (space L) (refresh ν L a f) = E ν (space L) f := by
  simpa only [refresh, pin_univ] using
    congrFun (refresh_tower ν (subset_univ a) L f) (fun _ => 0)

lemma refresh_density (hf : density ν L f) (a : Finset V) :
    density ν L (refresh ν L a f) :=
  ⟨fun x _ => refresh_nn ν hf.1 a x, (E_refresh _ _ _ _).trans hf.2⟩


lemma refresh_mono (μ : Mass (V → ℕ)) (a : Finset V)
    (h : ∀ x ∈ space L, f x ≤ g x) (x : V → ℕ) :
    refresh μ L a f x ≤ refresh μ L a g x :=
  E_mono μ _ fun y hy => h y (mem_filter.mp hy).1

lemma refresh_fixed (μ : Mass (V → ℕ)) (hy : y ∈ pin L a x)
    (f : (V → ℕ) → ℝ) :
    refresh μ L a f y = refresh μ L a f x := by rw [refresh,pin_swap hy]; rfl

lemma refresh_const (μ : Mass (V → ℕ)) (hx : x ∈ space L)
    (a : Finset V) (t : ℝ) : refresh μ L a (fun _ => t) x = t :=
  E_const _ _ (pin_ne hx a) _

lemma refresh_pull (μ : Mass (V → ℕ))
    (hf : ∀ y ∈ pin L a x, f y = f x) (g : (V → ℕ) → ℝ) :
    refresh μ L a (fun y => f y * g y) x = f x * refresh μ L a g x := by
  rw [refresh,refresh,← E_smul]
  exact E_congr _ _ fun y hy => by rw [hf y hy]

end Rising.Soft
end
end


/-! ## ConditionalLoss -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

def lossAt (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ)
    (s : Finset V) (x : V → ℕ) := ent μ (pin L s x) f

def loss (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ)
    (s : Finset V) := E μ (space L) (lossAt μ L f s)

lemma lossAt_nn (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (s : Finset V) (x : V → ℕ) : 0 ≤ lossAt μ L f s x :=
  ent_nonneg _ _ fun _ hx => hf _ (mem_filter.mp hx).1

lemma loss_nn (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (s : Finset V) : 0 ≤ loss μ L f s :=
  E_nonneg _ _ fun x _ => lossAt_nn μ hf s x

lemma loss_eq (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) (s : Finset V) :
    loss μ L f s = E μ (space L) (fun x => phi (f x)) -
      E μ (space L) (fun x => phi (refresh μ L s f x)) := by
  unfold loss lossAt ent
  rw [E_sub]
  exact congrArg (· - E μ (space L) (fun x => phi (refresh μ L s f x)))
    (E_refresh μ L s (fun x => phi (f x)))

lemma loss_le (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x) (ha : a ⊆ s) :
    loss μ L f a ≤ loss μ L f s := by
  have ht := loss_nn (L := L) μ (fun x _ => refresh_nn μ hf a x) s
  rw [loss_eq,refresh_tower μ ha] at ht
  rw [loss_eq,loss_eq]
  exact sub_le_sub_left (sub_nonneg.mp ht) _

lemma order_le (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (hn : (space L).Nonempty) (i j : V) :
    E μ (space L) (order μ L f i j) ≤ loss μ L f {i,j} := by
  apply le_of_mul_le_mul_left _ (Z_pos μ _ hn)
  have he := local_refine (A := swapTag i j) (B := outside {i,j}) μ hf
    (fun _ _ _ _ h => congrArg Prod.fst h)
  refine he.trans_eq ?_
  refine transfer μ _ _ fun x hx => ?_
  have hp := pin_fiber (subset_univ ({i,j} : Finset V)) (own hx univ)
  rw [pin_univ] at hp
  rw [hp]; rfl

lemma edge_loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (i j : V) :
    let μ := law G hB
    B s(i,j) * loss μ L f {i,j} ≤ loss μ L f {i} + loss μ L f {j} := by
  intro μ
  unfold loss
  rw [← E_smul,← E_refresh μ L {i,j} (lossAt μ L f {i}),
    ← E_refresh μ L {i,j} (lossAt μ L f {j}),← E_add]
  refine E_mono μ _ fun x hx => ?_
  let T := pin L {i,j} x
  have he (k : V) (hk : k ∈ ({i,j} : Finset V)) :
      localCost μ T (outside {k}) f = Z μ T * refresh μ L {i,j} (lossAt μ L f {k}) x :=
    transfer μ _ _ fun y hy => by rw [pin_fiber (singleton_subset_iff.mpr hk) hy]; rfl
  have hu := edge_cost (i := i) (j := j) G hB h1 hx (fun y hy => hf y (mem_filter.mp hy).1)
  dsimp only at hu
  rw [he i (by simp),he j (by simp),← mul_add,cost,mul_left_comm] at hu
  exact le_of_mul_le_mul_left hu (Z_pos μ T (pin_ne hx _))

end Rising.Soft
end
end


/-! ## TotalCharge -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

def singles (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) :=
  ∑ i, loss μ L f {i}

def pairs (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) :=
  ∑ i, ∑ j ∈ H.neighborFinset i, loss μ L f {i,j}

lemma singles_nn (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x) :
    0 ≤ singles μ L f := sum_nonneg fun _ _ => loss_nn μ hf _

lemma pairs_nn (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (hf : ∀ x ∈ space L, 0 ≤ f x) :
    0 ≤ pairs H μ L f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => loss_nn μ hf _

omit [DecidableEq V] in
lemma incident_sum (H : SimpleGraph V) [DecidableRel H.Adj] (hq : H.maxDegree ≤ Q)
    {F : V → ℝ} (hf : ∀ i, 0 ≤ F i) :
    (∑ i, ∑ j ∈ H.neighborFinset i, (F i + F j)) ≤ 2 * Q * ∑ i, F i := by
  have he : (∑ i, ∑ j ∈ H.neighborFinset i, F j) =
      ∑ i, ∑ _j ∈ H.neighborFinset i, F i := by
    have hn (i) : H.neighborFinset i = univ.filter (H.Adj i) := by ext; simp
    simp_rw [hn,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr (H.adj_comm _ _) rfl rfl
  simp_rw [sum_add_distrib]
  rw [he,← two_mul,mul_assoc,mul_sum univ F]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
  rw [sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((H.degree_le_maxDegree i).trans hq)) (hf i)

lemma pairs_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ e, 0 < B e) (h1 : ∀ e, B e ≤ 1) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (hq : H.maxDegree ≤ Q) (hb : ∀ i j, H.Adj i j → β ≤ B s(i,j)) :
    β * pairs H (law G hB) L f ≤ 2 * Q * singles (law G hB) L f := by
  let μ := law G hB
  refine le_trans ?_ (incident_sum H hq (F := fun i => loss μ L f {i}) (fun _ => loss_nn μ hf _))
  rw [pairs,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj => (mul_le_mul_of_nonneg_right (hb _ _
    ((H.mem_neighborFinset _ _).mp hj)) (loss_nn μ hf _)).trans (edge_loss G hB h1 hf i j)

end Rising.Soft
end
end


/-! ## TightGraph -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

def tightGraph (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ Root.Tight G L i ∧ Root.Tight G L j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance tightGraph_dec (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) :
    DecidableRel (tightGraph G L).Adj :=
  fun i j => inferInstanceAs
    (Decidable (G.Adj i j ∧ (L i).card = G.degree i + 1 ∧ (L j).card = G.degree j + 1))

abbrev exchanges (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (B : Sym2 V → ℝ)
    (t : ℝ) := tightGraph (cold G B t) L

omit [DecidableEq V] in
lemma targets (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) :
    Targets G (tightGraph G L) L := fun _ _ h hi hj => ⟨h,hi,hj⟩

def edgeCap (r t : ℝ) := ⌈cutoff r / (1-t)⌉₊

omit [DecidableEq V] in
lemma exchange_degree (h : Regular G L B S r) (ht : t < 1) (hs : S ≤ ceilingScale r) :
    (exchanges G L B t).maxDegree ≤ edgeCap r t :=
  (SimpleGraph.maxDegree_mono (G := exchanges G L B t) (H := cold G B t)
    (fun _ _ ha => ha.1)).trans (strong_degree h.toSlack (cutoff_le h hs) (sub_pos.mpr ht))

theorem total_exchanges (h : Regular G L B S r)
    (ht : 0 < t) (hq : Spare (cold G B t) L) (htgt : Targets (cold G B t) H L)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (hx : x ∈ space L) :
    let μ := law G h.low
    ent μ (space L) f ≤ exchangeCost h.unit t * (singles μ L f + pairs H μ L f) := by
  intro μ
  have he := swap_entropy h ht hq htgt hf univ hx
  rw [Pays,pin_univ,← mul_sum] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (exchange_unit _ _)))
  rw [singles,pairs,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have eq : univ.filter (H.Adj i) = H.neighborFinset i := by ext; simp
  unfold charge
  rw [eq,E_add,E_sum μ (space L) _ (fun j => order μ L f i j)]
  exact add_le_add le_rfl (sum_le_sum fun j _ => order_le μ hf ⟨x,hx⟩ i j)

theorem no_exchanges (h : Regular G L B S r)
    (ht : 0 < t) (hq : Spare (cold G B t) L)
    (hem : ∀ i j, ¬ (exchanges G L B t).Adj i j)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (hx : x ∈ space L) :
    let μ := law G h.low
    ent μ (space L) f ≤ exchangeCost h.unit t * singles μ L f := by
  intro μ
  have he := total_exchanges h ht hq (targets _ _) hf hx
  have hn (i) : (exchanges G L B t).neighborFinset i = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj => hem _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)
  simpa only [pairs,hn,sum_empty,sum_const_zero,add_zero] using he

end Rising.Soft
end
end


/-! ## BlockRates -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

def amount (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (f : (V → ℕ) → ℝ) :=
  draw H η fun e => loss μ L f (block e)

lemma amount_nn (H : SimpleGraph V) [DecidableRel H.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x) :
    0 ≤ amount H η μ L f :=
  sum_nonneg fun e _ => mul_nonneg (weight_nn H hη hu e) (loss_nn μ hf _)

lemma combine {I J : ℝ} (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hb : β ≤ 1) (hη : 0 ≤ η) (hu : η ≤ 1) (he : β * J ≤ 2 * Q * I) :
    (β + η) * (I + J) ≤ 2 * (Q + 1 : ℝ) * (I + η * J) := by
  have ha : 0 ≤ η * J := mul_nonneg hη hJ
  linarith only [he,mul_le_mul_of_nonneg_right hb hI,mul_le_mul_of_nonneg_right hu hI,
    ha,mul_nonneg (Nat.cast_nonneg Q) ha]

variable [Nonempty V]

lemma singles_amount (H : SimpleGraph V) [DecidableRel H.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x) :
    singles μ L f ≤ (Fintype.card V:ℝ) * amount H η μ L f := by
  apply (div_le_iff₀' (size_pos V)).mp
  rw [singles,← draw_site H η (fun i => loss μ L f {i})]
  exact draw_mono H hη hu fun _ => loss_le μ hf (by simp [block])

lemma pairs_amount (hη : 0 ≤ η) (hu : η ≤ 1) (hq : H.maxDegree ≤ Q)
    (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x) :
    singles μ L f + η * pairs H μ L f ≤
      (Fintype.card V:ℝ) * (((Q:ℝ)+1) * amount H η μ L f) := by
  have he := compare_cost (L := fun e => loss μ L f (block e)) (F := fun i => loss μ L f {i})
    hη hu hq (fun _ => loss_nn μ hf _) (fun _ => loss_le μ hf (by simp [block]))
  rw [sum_add_distrib,← mul_sum] at he
  exact (div_le_iff₀' (size_pos V)).mp he

end Rising.Soft
end
end


/-! ## MixedRates -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

def mixedCost (hr : 1 ≤ r) (t : ℝ) :=
  2 * exchangeCost hr t * ((edgeCap r t:ℝ) + 1)^2

lemma mixed_ge (hr : 1 ≤ r) (t : ℝ) : 2 * exchangeCost hr t ≤ mixedCost hr t :=
  le_mul_of_one_le_right (mul_nonneg (by norm_num) (zero_le_one.trans (exchange_unit _ _)))
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

lemma mixed_pos (hr : 1 ≤ r) (t : ℝ) : 0 < mixedCost hr t :=
  (mul_pos (by norm_num) (zero_lt_one.trans_le (exchange_unit _ _))).trans_le (mixed_ge hr t)

variable [Nonempty V]

theorem mixed_bound (h : Regular G L B S r) (ht : 0 < t) (ht' : t < 1)
    (hq : Spare (cold G B t) L) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hb : β ≤ 1) (he : ∀ i j, (exchanges G L B t).Adj i j → β ≤ B s(i,j))
    (hp : 0 < β + η)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (hx : x ∈ space L) :
    let μ := law G h.low
    let H := exchanges G L B t
    ent μ (space L) f ≤ mixedCost h.unit t / (β + η) * Fintype.card V * amount H η μ L f := by
  intro μ H
  let n := (Fintype.card V:ℝ)
  let C := exchangeCost h.unit t
  have hc : 0 ≤ C := zero_le_one.trans (exchange_unit _ _)
  have hi := singles_nn μ hf
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hl := amount_nn H hη hu μ hf
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' hp]
  rcases le_total (ceilingScale r) S with hs | hs
  · have hh := high_bound h hs hf univ hx t
    rw [Pays,pin_univ,← mul_sum] at hh
    have hI : ent μ (space L) f ≤ C * singles μ L f := hh
    calc
      _ ≤ (β + η) * (C * (n * amount H η μ L f)) := mul_le_mul_of_nonneg_left
        (hI.trans (mul_le_mul_of_nonneg_left (singles_amount H hη hu μ hf) hc)) hp.le
      _ ≤ 2 * (C * (n * amount H η μ L f)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * C * n * amount H η μ L f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mixed_ge _ _) hn) hl
  have hQ := exchange_degree h ht' hs
  have hJ := pairs_nn H μ hf
  have h₁ := combine hi hJ hb hη hu (pairs_le G h.low h.high hf hQ he)
  have h₂ := pairs_amount hη hu hQ μ hf
  refine (mul_le_mul_of_nonneg_left (total_exchanges h ht hq (targets _ _) hf hx) hp.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) hc).trans_eq ?_
  unfold mixedCost C H μ
  ring

end Rising.Soft
end
end


/-! ## Acceptance -/
section
/-! # Conditional resampling with an exterior-dependent acceptance rate

An accepted step is a block heat bath. Proposals will be represented by
a singleton block whose acceptance probability is the available mass
divided by the length of the list. -/
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

structure Accepts (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ) (κ : ℝ) : Prop where
  pos : 0 < κ
  unit : κ ≤ 1
  low : ∀ e, ∀ x ∈ space L, κ ≤ α e x
  high : ∀ e, ∀ x ∈ space L, α e x ≤ 1
  fixed : ∀ e, ∀ x ∈ space L, ∀ y ∈ pin L (block e) x, α e y = α e x

lemma Accepts.nn (ha : Accepts L α κ) (e : V × V) (hx : x ∈ space L) :
    0 ≤ α e x := ha.pos.le.trans (ha.low e x hx)

def attempt (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (e : V × V) (f g : (V → ℕ) → ℝ) (x : V → ℕ) :=
  (1 - α e x) * f x + α e x * refresh μ L (block e) g x

def run (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (f : (V → ℕ) → ℝ) (x : V → ℕ) :=
  draw H η fun e => attempt μ L α e f f x

def repeatRun (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (m : ℕ) := (run H η μ L α)^[m]

lemma repeat_succ (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (m : ℕ) (f : (V → ℕ) → ℝ) :
    repeatRun H η μ L α (m+1) f = run H η μ L α (repeatRun H η μ L α m f) :=
  iterate_succ_apply' _ _ _

lemma attempt_nn (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (hg : ∀ x ∈ space L, 0 ≤ g x) (hx : x ∈ space L) :
    0 ≤ attempt μ L α e f g x := add_nonneg
  (mul_nonneg (sub_nonneg.mpr (ha.high e x hx)) (hf _ hx))
  (mul_nonneg (ha.nn e hx) (refresh_nn μ hg _ _))

lemma attempt_le (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    {f' g' : (V → ℕ) → ℝ}
    (hf : ∀ x ∈ space L, f x ≤ f' x) (hg : ∀ x ∈ space L, g x ≤ g' x) (hx : x ∈ space L) :
    attempt μ L α e f g x ≤ attempt μ L α e f' g' x := add_le_add
  (mul_le_mul_of_nonneg_left (hf _ hx) (sub_nonneg.mpr (ha.high e x hx)))
  (mul_le_mul_of_nonneg_left (refresh_mono μ _ hg x) (ha.nn e hx))

lemma accept_mean (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    (g : (V → ℕ) → ℝ) :
    E μ (space L) (fun x => α e x * refresh μ L (block e) g x) =
    E μ (space L) (fun x => α e x * g x) := by
  rw [← E_refresh μ L (block e) (fun x => α e x * g x)]
  exact E_congr μ _ fun x hx => (refresh_pull μ (ha.fixed e x hx) g).symm

lemma attempt_mean (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    (f g : (V → ℕ) → ℝ) :
    E μ (space L) (attempt μ L α e f g) =
    E μ (space L) f + E μ (space L) (fun x => α e x * (g x - f x)) := by
  unfold attempt
  rw [E_add,accept_mean ha,← E_add,← E_add]
  exact E_congr _ _ fun _ _ => by ring

end Rising.Soft
end
end


/-! ## AcceptAdjoint -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

lemma accept_test (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    (g v : (V → ℕ) → ℝ) :
    E μ (space L) (fun x => α e x * refresh μ L (block e) g x * v x) =
    E μ (space L) (fun x => g x * (α e x * refresh μ L (block e) v x)) := by
  rw [← E_refresh μ L (block e),← E_refresh μ L (block e)
    (fun x => g x * (α e x * refresh μ L (block e) v x))]
  refine E_congr _ _ fun x hx => ?_
  rw [refresh_pull (f := fun z => α e z * refresh μ L (block e) g z) μ
    (fun y hy => by rw [ha.fixed e x hx y hy,refresh_fixed μ hy]) v]
  change _ = E μ (pin L (block e) x) _
  symm
  rw [mul_right_comm,show α e x * refresh μ L (block e) v x *
    refresh μ L (block e) g x = refresh μ L (block e) g x * (α e x * refresh μ L (block e) v x)
      from mul_comm _ _]
  refine (E_congr _ _ (g := fun y => g y * (α e x * refresh μ L (block e) v x)) ?_).trans
    (E_mul _ _ _ _)
  exact fun y hy => by rw [ha.fixed e x hx y hy,refresh_fixed μ hy]

lemma attempt_test (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    (f g v : (V → ℕ) → ℝ) :
    E μ (space L) (fun x => attempt μ L α e f g x * v x) =
    E μ (space L) (fun x => (1-α e x) * (f x * v x)) +
    E μ (space L) (fun x => g x * (α e x * refresh μ L (block e) v x)) := by
  simp only [attempt,add_mul,E_add,accept_test ha,mul_assoc (1-α e _)]

lemma attempt_pair (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    (f g : (V → ℕ) → ℝ) :
    E μ (space L) (fun x => attempt μ L α e f f x * g x) =
    E μ (space L) (fun x => f x * attempt μ L α e g g x) := by
  rw [attempt_test ha,← E_add]
  exact E_congr _ _ fun _ _ => by unfold attempt; ring

lemma run_pair (ha : Accepts L α κ) (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (f g : (V → ℕ) → ℝ) :
    E μ (space L) (fun x => run H η μ L α f x * g x) =
    E μ (space L) (fun x => f x * run H η μ L α g x) := by
  simp only [run,draw,sum_mul,mul_sum,mul_assoc,mul_left_comm (f _)]
  rw [E_sum μ _ _ (fun e x => Low.weight H η e * (attempt μ L α e f f x * g x)),
    E_sum μ _ _ (fun e x => Low.weight H η e * (f x * attempt μ L α e g g x))]
  exact sum_congr rfl fun e _ => by rw [E_smul,E_smul,attempt_pair ha]

end Rising.Soft
end
end


/-! ## AcceptedStep -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

lemma run_smul (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (c : ℝ) (f : (V → ℕ) → ℝ) :
    run H η μ L α (fun x => c * f x) = fun x => c * run H η μ L α f x := by
  funext x
  simp only [run,attempt,refresh,E_smul,mul_left_comm (1-α _ _) c,mul_left_comm (α _ _) c,
    ← mul_add,draw_smul]

lemma repeat_smul (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (c : ℝ) (f : (V → ℕ) → ℝ) (m : ℕ) :
    repeatRun H η μ L α m (fun x => c * f x) =
    fun x => c * repeatRun H η μ L α m f x := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [repeat_succ,ih,run_smul]

lemma repeat_le (H : SimpleGraph V) [DecidableRel H.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : Accepts L α κ) (μ : Mass (V → ℕ))
    (h : ∀ x ∈ space L, f x ≤ g x) (m : ℕ) :
    ∀ x ∈ space L, repeatRun H η μ L α m f x ≤ repeatRun H η μ L α m g x := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro x hx
    rw [repeat_succ,repeat_succ]
    exact draw_mono H hη hu fun e => attempt_le ha μ e ih ih hx

variable [Nonempty V]

lemma run_mean (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (f : (V → ℕ) → ℝ) :
    E μ (space L) (run H η μ L α f) = E μ (space L) f := by
  unfold run
  rw [draw_E H η μ _ (fun e => attempt μ L α e f f)]
  simp only [attempt_mean ha,sub_self,mul_zero,draw_const]
  simp [E]

lemma repeat_density (H : SimpleGraph V) [DecidableRel H.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : Accepts L α κ) (hf : density μ L f) (m : ℕ) :
    density μ L (repeatRun H η μ L α m f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [repeat_succ]
    refine ⟨fun x hx => sum_nonneg fun e _ =>
      mul_nonneg (weight_nn H hη hu e) (attempt_nn ha μ e ih.1 ih.1 hx),?_⟩
    rw [run_mean H η ha,ih.2]

end Rising.Soft
end
end


/-! ## AttemptEntropy -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

lemma attempt_convex (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (hx : x ∈ space L) :
    phi (attempt μ L α e f f x) ≤
      (1-α e x) * phi (f x) + α e x * phi (refresh μ L (block e) f x) :=
  Real.convexOn_mul_log.2 (hf _ hx) (refresh_nn μ hf _ _)
    (sub_nonneg.mpr (ha.high e _ hx)) (ha.nn e hx) (sub_add_cancel _ _)

lemma attempt_entropy (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (e : V × V)
    (hf : ∀ x ∈ space L, 0 ≤ f x) :
    κ * loss μ L f (block e) ≤ E μ (space L) (fun x => phi (f x)) -
      E μ (space L) (fun x => phi (attempt μ L α e f f x)) := by
  have hh := E_mono μ _ (fun _ hx => attempt_convex ha μ e hf hx)
  let g := fun x => phi (f x)
  let T := space L
  let l := lossAt μ L f (block e)
  have hl : κ * loss μ L f (block e) ≤ E μ T (fun x => α e x * l x) := by
    rw [loss,← E_smul]
    exact E_mono μ _ fun x hx => mul_le_mul_of_nonneg_right (ha.low e _ hx) (lossAt_nn μ hf _ _)
  have he : E μ T (fun x => α e x * l x) =
      E μ T (fun x => α e x * g x) -
      E μ T (fun x => α e x * phi (refresh μ L (block e) f x)) := by
    simp only [l,lossAt,ent,mul_sub,E_sub]
    exact congrArg (· - E μ T (fun x => α e x * phi (refresh μ L (block e) f x)))
      (accept_mean ha μ e g)
  rw [he] at hl
  refine hl.trans (le_trans ?_ (sub_le_sub_left hh _))
  simp only [T,g,sub_mul,one_mul,E_add,E_sub]
  linarith

variable [Nonempty V]

lemma entropy_drop (H : SimpleGraph V) [DecidableRel H.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : Accepts L α κ) (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space L, 0 ≤ f x) :
    κ * amount H η μ L f ≤ ent μ (space L) f - ent μ (space L) (run H η μ L α f) := by
  have hh := draw_mono H hη hu fun e => attempt_entropy ha μ e hf
  rw [draw_smul,draw_sub,draw_const,← draw_E H η μ _ (fun e x => phi (attempt μ L α e f f x))] at hh
  rw [ent,ent,run_mean H η ha,sub_sub_sub_cancel_right]
  exact hh.trans (sub_le_sub_left (E_mono μ _ fun x hx =>
    draw_phi H hη hu (fun e => attempt_nn ha μ e hf hf hx)) _)

end Rising.Soft
end
end


/-! ## RateControl -/
section
open Real
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

def Controls (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ) (μ : Mass (V → ℕ))
    (L : V → Finset ℕ) (A : ℝ) :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ space L, 0 ≤ f x) →
    ent μ (space L) f ≤ A * Fintype.card V * amount H η μ L f

def Dissipates (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ) (μ : Mass (V → ℕ))
    (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ) (A : ℝ) :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ space L, 0 ≤ f x) →
    ent μ (space L) f ≤ A * Fintype.card V *
      (ent μ (space L) f - ent μ (space L) (run H η μ L α f))

variable [Nonempty V]

lemma dissipates (hη : 0 ≤ η) (hu : η ≤ 1) (ha : Accepts L α κ)
    (hA : 0 < A) (hc : Controls H η μ L A) : Dissipates H η μ L α (A/κ) := by
  intro f hf
  refine (hc f hf).trans ?_
  have hk := ha.pos
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' hk,← mul_assoc,mul_comm κ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (entropy_drop H hη hu ha μ hf) (by positivity)

lemma step_decay (ha : Accepts L α κ) (hη : 0 ≤ η) (hu : η ≤ 1) (hr : 0 < r)
    (hat : Dissipates H η ν L α r) (hf : density ν L f) (t : ℕ) :
    ent ν (space L) (repeatRun H η ν L α t f) ≤
      exp (-(t : ℝ) / (r * Fintype.card V)) * ent ν (space L) f := by
  induction t with
  | zero => simp [repeatRun]
  | succ t ih =>
    have hd := repeat_density H hη hu ha hf t
    have hc := (div_le_iff₀' (mul_pos hr (size_pos V))).mpr (hat _ hd.1)
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp
      (-(1 / (r * Fintype.card V)))) (ent_nonneg ν _ hd.1)
    rw [add_comm, ← sub_eq_add_neg,sub_mul,one_mul,one_div_mul_eq_div] at hh
    rw [repeat_succ,Nat.cast_succ,neg_add,add_comm,add_div,exp_add,mul_assoc,neg_div]
    exact ((le_sub_comm.mp hc).trans hh).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

end Rising.Soft
end
end


/-! ## SmoothDensity -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

lemma dist_of_ent (ht : (space L).Nonempty) (hf : density μ L f)
    (ha : 0 < b₀) (he : ent μ (space L) f ≤ b₀ ^ 2) :
    dist μ L f ≤ b₀ := by
  have hh : E μ (space L) (fun x => hell (f x) 1) ≤ b₀ ^ 2 := by
    have h := E_mono μ (space L) (fun _ hx => diff_lower μ hf.1 hx)
    rw [E_diff μ ht, hf.2] at h
    exact h.trans he
  have h1 := E_mono μ (space L) (fun x hx => abs_hell ha (hf.1 x hx))
  rw [E_add,E_div,E_div,E_smul,E_add,E_const μ _ ht,hf.2] at h1
  have h2 := (div_le_iff₀ ha).mpr (show E μ (space L) (fun x => hell (f x) 1) ≤
    b₀ * b₀ from by simpa only [sq] using hh)
  unfold dist
  linarith

lemma ent_of_bound (hf : density μ L f) (ha : 0 < b₀)
    (h : ∀ x ∈ space L, f x ≤ b₀ ^ Fintype.card V) :
    ent μ (space L) f ≤ Fintype.card V * b₀ := by
  have hp : ∀ x ∈ space L, phi (f x) ≤ f x * (Fintype.card V * b₀) := by
    intro x hx
    unfold phi
    rcases (hf.1 x hx).eq_or_lt with hz|hz
    · simp [← hz]
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply (Real.log_le_log hz (h x hx)).trans
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos ha).trans
      (sub_le_self _ zero_le_one)) (Nat.cast_nonneg _)
  have hm := E_mono μ (space L) hp
  rw [E_mul,hf.2,one_mul] at hm
  rw [ent,hf.2,show phi 1 = 0 by simp [phi],sub_zero]
  exact hm


lemma dist_domination (ht : (space L).Nonempty)
    (hf : density μ L f) (hg : density μ L g)
    (hp : 0 ≤ c) (hu : c ≤ 1) (h : ∀ x ∈ space L, c * g x ≤ f x) :
    dist μ L f ≤ dist μ L g + (1-c) := by
  have he (x) (hx : x ∈ space L) :
      |f x - 1| ≤ |g x - 1| + ((f x - c * g x) + (1-c)) := by
    have hh := (abs_mul c (g x-1)).le.trans
      (by rw [abs_of_nonneg hp]; exact mul_le_of_le_one_left (abs_nonneg _) hu :
      |c| * |g x-1| ≤ |g x-1|)
    obtain ⟨h₁,h₂⟩ := abs_le.mp hh
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h x hx,hu]
  have hh := E_mono μ (space L) he
  rw [E_add,E_add,E_sub,E_smul,hf.2,hg.2,E_const _ _ ht] at hh
  unfold dist
  linarith only [hh]

lemma smooth_density (hf : density μ L f) (hg : ∀ x ∈ space L, 0 ≤ g x)
    (hle : ∀ x ∈ space L, g x ≤ f x) (hp : 1/2 ≤ E μ (space L) g)
    (hw : ∀ x ∈ space L, g x ≤ r ^ Fintype.card V)
    (hr : 1 ≤ r) [Nonempty V] :
    let p := E μ (space L) g
    0 < p ∧ p ≤ 1 ∧ density μ L (fun x => p⁻¹ * g x) ∧
    ent μ (space L) (fun x => p⁻¹ * g x) ≤ Fintype.card V * (2*r) := by
  intro p
  have h₀ : 0 < p := (by norm_num : (0:ℝ) < 1/2).trans_le hp
  have hd : density μ L (fun x => p⁻¹ * g x) :=
    ⟨fun x hx => mul_nonneg (inv_pos.mpr h₀).le (hg x hx), by
      rw [E_smul]; exact inv_mul_cancel₀ h₀.ne'⟩
  refine ⟨h₀,(E_mono _ _ hle).trans_eq hf.2,hd,ent_of_bound hd (by linarith) ?_⟩
  intro x hx
  rw [mul_pow]
  have h₂ : p⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h₀]; change 1/2 ≤ p at hp; linarith
  exact mul_le_mul (h₂.trans (le_self_pow₀ (by norm_num) Fintype.card_ne_zero))
    (hw _ hx) (hg _ hx) (by positivity)

end Rising.Soft
end
end


/-! ## TailStep -/
section
open Real
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}

variable [Nonempty V]

lemma smooth_tail (hη : 0 ≤ η) (hu : η ≤ 1) (ha : Accepts L α κ) (hA : 0 < A)
    (hat : Dissipates H η μ L α A)
    (ht : (space L).Nonempty) (hf : density μ L f) (hg : ∀ x ∈ space L, 0 ≤ g x)
    (hle : ∀ x ∈ space L, g x ≤ f x)
    (hr : 1 ≤ r) (hw : ∀ x ∈ space L, g x ≤ r ^ Fintype.card V)
    (hd : 0 < δ) (hd1 : δ ≤ 1/2) (he : 1 - E μ (space L) g ≤ δ/2)
    (m : ℕ) (hm : exp (-(m:ℝ)/(A * Fintype.card V)) * (Fintype.card V * (2*r)) ≤ (δ/2)^2) :
    dist μ L (repeatRun H η μ L α m f) ≤ δ := by
  let p := E μ (space L) g
  let v := fun x => p⁻¹ * g x
  have hp : 1/2 ≤ E μ (space L) g := by linarith
  obtain ⟨hp',hp1,hv,hv'⟩ := smooth_density hf hg hle hp hw hr
  have hu' : ∀ x ∈ space L, p * v x ≤ f x := fun x hx => by
    unfold v
    rw [mul_inv_cancel_left₀ hp'.ne']
    exact hle _ hx
  have hd' := repeat_le H hη hu ha μ hu' m
  rw [repeat_smul] at hd'
  have h₁ := dist_domination ht (repeat_density H hη hu ha hf m)
    (repeat_density H hη hu ha hv m) hp'.le hp1 hd'
  have h₂ := dist_of_ent ht (repeat_density H hη hu ha hv m) (half_pos hd)
    ((step_decay ha hη hu hA hat hv m).trans
      ((mul_le_mul_of_nonneg_left hv' (exp_pos _).le).trans hm))
  exact h₁.trans ((add_le_add h₂ he).trans_eq (add_halves _))

end Rising.Soft
end
end


/-! ## Coverage -/
section
/-! # A forward certificate of coverage

For each set of sites, retain the subdensity of paths on which they have
all been resampled. A single recurrence handles accepted proposals and
joint heat baths. -/
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

def advance (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (F : Finset V → (V → ℕ) → ℝ) (s : Finset V) (e : V × V) :=
  attempt μ L α e (F s) (F (s \ block e))

def sweep (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (F : Finset V → (V → ℕ) → ℝ) (s : Finset V) (x : V → ℕ) :=
  draw H η fun e => advance μ L α F s e x

structure Record (μ : Mass (V → ℕ)) (L : V → Finset ℕ)
    (W : Finset V → (V → ℕ) → (V → ℕ) → ℝ) (p : ℝ)
    (F : Finset V → (V → ℕ) → ℝ) : Prop where
  nn : ∀ s, ∀ x ∈ space L, 0 ≤ F s x
  anti : ∀ {s a}, a ⊆ s → ∀ x ∈ space L, F s x ≤ F a x
  miss : ∀ s, 1 - E μ (space L) (F s) ≤ s.card * p
  cap : ∀ s, ∀ z ∈ space L, E μ (space L) (fun x => F s x * W s z x) ≤ 1

structure Tests (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (W : Finset V → (V → ℕ) → (V → ℕ) → ℝ) : Prop where
  nn : ∀ s, ∀ z ∈ space L, ∀ x ∈ space L, 0 ≤ W s z x
  empty : ∀ z ∈ space L, ∀ x ∈ space L, W ∅ z x = 1
  fixed : ∀ s e, Disjoint s (block e) → ∀ z ∈ space L, ∀ x ∈ space L,
    refresh μ L (block e) (W s z) x = W s z x
  hit : ∀ s e, ¬ Disjoint s (block e) → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
    (∀ x ∈ space L, c ≤ α e x) ∧ ∀ z ∈ space L, ∀ x ∈ space L,
      α e x * refresh μ L (block e) (W s z) x ≤ c * W (s \ block e) z x

def start (f : (V → ℕ) → ℝ) (s : Finset V) (x : V → ℕ) := if s = ∅ then f x else 0

lemma start_record (hf : density μ L f) (hW : Tests μ L α W) :
    Record μ L W 1 (start f) := by
  constructor
  · exact fun _ _ hx => ite_nonneg (hf.1 _ hx) le_rfl
  · intro s a ha x hx
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [subset_empty.mp ha]
    · rw [start,if_neg hs.ne_empty]
      exact ite_nonneg (hf.1 _ hx) le_rfl
  · intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · change 1 - E μ (space L) f ≤ _
      simp [hf.2]
    · simp only [start,if_neg hs.ne_empty,E,mul_zero,sum_const_zero,zero_div,sub_zero,mul_one]
      exact_mod_cast card_pos.mpr hs
  · intro s z hz
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine le_of_eq ((E_congr μ _ (g := f) (fun x hx => ?_)).trans hf.2)
      rw [start,if_pos rfl,hW.empty _ hz _ hx,mul_one]
    · simp [start,hs.ne_empty,E]

end Rising.Soft
end
end


/-! ## CoverageTests -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

lemma advance_hit (ha : Accepts L α κ) (hW : Tests μ L α W) (hF : Record μ L W p F)
    (h : ¬ Disjoint s (block e)) (hz : z ∈ space L) :
    E μ (space L) (fun x => advance μ L α F s e x * W s z x) ≤ 1 := by
  obtain ⟨c,hc,hc',hl,hu⟩ := hW.hit _ _ h
  let a := s \ block e
  let T := space L
  have hh : E μ T (fun x => (1 - α e x) * (F s x * W s z x)) ≤
      (1-c) * E μ T (fun x => F s x * W s z x) := by
    rw [← E_smul]
    exact E_mono _ _ fun x hx => mul_le_mul_of_nonneg_right (sub_le_sub_left (hl x hx) _)
      (mul_nonneg (hF.nn _ _ hx) (hW.nn _ _ hz _ hx))
  have hk : E μ T (fun x => F a x * (α e x * refresh μ L (block e) (W s z) x)) ≤
      c * E μ T (fun x => F a x * W a z x) := by
    rw [← E_smul]
    exact E_mono _ _ fun x hx => (mul_le_mul_of_nonneg_left (hu z hz x hx)
      (hF.nn a _ hx)).trans_eq (mul_left_comm _ _ _)
  rw [advance,attempt_test ha]
  refine (add_le_add (hh.trans (mul_le_mul_of_nonneg_left (hF.cap _ _ hz) (sub_nonneg.mpr hc')))
    (hk.trans (mul_le_mul_of_nonneg_left (hF.cap _ _ hz) hc))).trans ?_
  simp

lemma advance_cap (ha : Accepts L α κ) (hW : Tests μ L α W) (hF : Record μ L W p F)
    (s : Finset V) (e : V × V) (hz : z ∈ space L) :
    E μ (space L) (fun x => advance μ L α F s e x * W s z x) ≤ 1 := by
  by_cases h : Disjoint s (block e)
  · have he : s \ block e = s := sdiff_eq_self_of_disjoint h
    unfold advance
    rw [he,attempt_pair ha]
    refine (E_congr _ _ (g := fun x => F s x * W s z x) ?_).le.trans (hF.cap _ _ hz)
    intro x hx
    rw [attempt,hW.fixed s e h z hz x hx]
    ring
  exact advance_hit ha hW hF h hz

lemma sweep_cap [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hη : 0 ≤ η) (hu : η ≤ 1) (ha : Accepts L α κ)
    (hW : Tests μ L α W) (hF : Record μ L W p F) (s : Finset V) (hz : z ∈ space L) :
    E μ (space L) (fun x => sweep H η μ L α F s x * W s z x) ≤ 1 := by
  simp only [sweep,draw,sum_mul,mul_assoc]
  rw [E_sum μ _ _ (fun e x => Low.weight H η e * (advance μ L α F s e x * W s z x))]
  simp only [E_smul]
  refine le_trans ?_ (draw_const H η 1).le
  exact draw_mono H hη hu fun e => advance_cap ha hW hF s e hz

end Rising.Soft
end
end


/-! ## CoverageMass -/
section
open Real
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

lemma advance_miss (ha : Accepts L α κ) (hF : Record μ L W p F)
    (hp : 0 ≤ p) (s : Finset V) (e : V × V) :
    1 - E μ (space L) (advance μ L α F s e) ≤
      (1-κ) * (s.card * p) + κ * ((s.erase e.1).card * p) := by
  let a := s \ block e
  let T := space L
  have hsub : a ⊆ s.erase e.1 := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    exact mem_erase.mpr ⟨fun he => h' (by simp [block,he]),h⟩
  have h₁ := hF.miss s
  have h₂ := (hF.miss a).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hp)
  have h₃ : κ * (E μ T (F a) - E μ T (F s)) ≤
      E μ T (fun x => α e x * (F a x - F s x)) := by
    rw [← E_sub,← E_smul]
    exact E_mono _ _ fun x hx => mul_le_mul_of_nonneg_right (ha.low e _ hx)
      (sub_nonneg.mpr (hF.anti sdiff_subset _ hx))
  rw [advance,attempt_mean ha]
  unfold T a at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha.unit),
    mul_le_mul_of_nonneg_left h₂ ha.pos.le]

def uncovered (V : Type) [Fintype V] (κ : ℝ) (u : ℕ) :=
  exp (-(u:ℝ)*κ / Fintype.card V)

variable [Nonempty V]

lemma coupon_average (κ : ℝ) (s : Finset V) (m : ℕ) :
    (∑ i, ((1-κ) * (s.card * uncovered V κ m) +
      κ * ((s.erase i).card * uncovered V κ m))) / (Fintype.card V:ℝ) ≤
    s.card * uncovered V κ (m+1) := by
  have hn := size_pos V
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul,sum_erase_card]
  unfold uncovered
  rw [Nat.cast_succ,neg_add,add_mul,add_div,add_div,exp_add,neg_one_mul,← mul_assoc (s.card:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-κ / Fintype.card V)) (by positivity))
  apply le_of_eq
  field_simp
  ring

lemma sweep_miss (H : SimpleGraph V) [DecidableRel H.Adj]
    (hη : 0 ≤ η) (hu : η ≤ 1) (ha : Accepts L α κ)
    (hF : Record μ L W (uncovered V κ m) F) (s : Finset V) :
    1 - E μ (space L) (sweep H η μ L α F s) ≤ s.card * uncovered V κ (m+1) := by
  apply le_trans _ (coupon_average κ s m)
  unfold sweep
  rw [draw_E H η μ _ (advance μ L α F s),← draw_site H η
    (fun i => (1-κ)*(s.card * uncovered V κ m)+κ*((s.erase i).card * uncovered V κ m))]
  have he := draw_mono H hη hu fun e => advance_miss ha hF (exp_pos _).le s e
  rwa [draw_sub,draw_const] at he

end Rising.Soft
end
end


/-! ## CoverageLaw -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

variable [Nonempty V]

lemma sweep_record (H : SimpleGraph V) [DecidableRel H.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : Accepts L α κ) (hW : Tests μ L α W) (hF : Record μ L W (uncovered V κ m) F) :
    Record μ L W (uncovered V κ (m+1)) (sweep H η μ L α F) := by
  refine ⟨?_,?_,sweep_miss H hη hu ha hF,fun s _ hz => sweep_cap H hη hu ha hW hF s hz⟩
  · exact fun s x hx => sum_nonneg fun e _ => mul_nonneg (weight_nn H hη hu e)
      (attempt_nn ha μ e (hF.nn s) (hF.nn _) hx)
  · exact fun {_ _} h x hx => draw_mono H hη hu fun e =>
      attempt_le ha μ e (hF.anti h) (hF.anti (sdiff_subset_sdiff_left _ h)) hx

omit [Nonempty V] in
lemma sweep_empty (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (μ : Mass (V → ℕ)) (L : V → Finset ℕ) (α : V × V → (V → ℕ) → ℝ)
    (F : Finset V → (V → ℕ) → ℝ) :
    sweep H η μ L α F ∅ = run H η μ L α (F ∅) := by
  funext x
  simp only [sweep,advance,empty_sdiff,run]

theorem coverage (H : SimpleGraph V) [DecidableRel H.Adj] (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : Accepts L α κ) (hW : Tests μ L α W) (hf : density μ L f) (m : ℕ) :
    ∃ g, (∀ x ∈ space L, 0 ≤ g x) ∧
      (∀ x ∈ space L, g x ≤ repeatRun H η μ L α m f x) ∧
      1 - E μ (space L) g ≤ Fintype.card V * uncovered V κ m ∧
      ∀ z ∈ space L, E μ (space L) (fun x => g x * W univ z x) ≤ 1 := by
  suffices h : ∃ F, Record μ L W (uncovered V κ m) F ∧ F ∅ = repeatRun H η μ L α m f by
    obtain ⟨F,hF,he⟩ := h
    refine ⟨F univ,hF.nn univ,?_,by simpa only [card_univ] using hF.miss univ,hF.cap univ⟩
    rw [← he]
    exact hF.anti (empty_subset _)
  induction m with
  | zero =>
    exact ⟨start f,by simpa [uncovered] using start_record hf hW,rfl⟩
  | succ m ih =>
    obtain ⟨F,hF,he⟩ := ih
    exact ⟨sweep H η μ L α F,sweep_record H hη hu ha hW hF,by rw [sweep_empty,he,repeat_succ]⟩

end Rising.Soft
end
end


/-! ## ListClock -/
section
open Real
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

variable {n : ℝ}

lemma real_clock (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1/2)
    {u : ℝ} (hu : 2 * n * log (n/δ) ≤ u) :
    n * exp (-u / n) ≤ δ/2 := by
  have hn' := zero_lt_one.trans_le hn
  have h2 : log 2 ≤ log (n/δ) :=
    log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have h' : 2 * log (n/δ) ≤ u / n := (le_div_iff₀ hn').mpr (by linarith)
  rw [← Real.log_le_log_iff (by positivity) (by positivity : 0 < δ / 2),
     log_mul hn'.ne' (exp_pos _).ne',log_exp,log_div hd.ne' (by norm_num),neg_div]
  rw [log_div hn'.ne' hd.ne'] at h' h2
  linarith


def timeCost (A r : ℝ) := 4*r + (4+2*(2*r))*(A / r⁻¹)

lemma list_clock (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1/2)
    (hr : 1 ≤ r) (ha : 0 < A) {k : ℕ} (ht : timeCost A r * n * log (n/δ) ≤ k) :
    ∃ u v : ℕ, k = v + u ∧ n * exp (-(u:ℝ)*r⁻¹/n) ≤ δ/2 ∧
      exp (-(v:ℝ)/((A/r⁻¹)*n)) * (n*(2*r)) ≤ (δ/2)^2 := by
  have hh := log_scale hn hd hd1
  have hr' := zero_lt_one.trans_le hr
  let u := ⌈2*r*n*log (n/δ)⌉₊
  have hL : 0 < log (n/δ) := by linarith [log_lower hn hd hd1]
  have hn' := zero_lt_one.trans_le hn
  have hu : (u:ℝ) ≤ 4*r*n*log (n/δ) := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 2*r*n*log (n/δ) by positivity)).le.trans
    linarith only [mul_le_mul_of_nonneg_left hh hr'.le,hr]
  have hc : n * exp (-(u:ℝ)*r⁻¹/n) ≤ δ/2 := by
    rw [neg_mul]
    apply real_clock hn hd hd1
    rw [← div_eq_mul_inv,le_div_iff₀ hr']
    exact le_trans (le_of_eq (by ring)) (show 2*r*n*log (n/δ) ≤ (u:ℝ) from Nat.le_ceil _)
  have hp : 0 ≤ (4+2*(2*r))*(A/r⁻¹)*n*log (n/δ) := by positivity
  unfold timeCost at ht
  have hut : u ≤ k := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  refine ⟨u,k-u,(Nat.sub_add_cancel hut).symm,hc,
    tail_clock hn hd hd1 (by positivity) (by positivity) ?_⟩
  rw [Nat.cast_sub hut]
  linarith

end Rising.Soft
end
end


/-! ## SmoothMixing -/
section
open Real
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

def Bounded (μ : Mass (V → ℕ)) (L : V → Finset ℕ)
    (W : Finset V → (V → ℕ) → (V → ℕ) → ℝ) (r : ℝ) :=
  ∀ g : (V → ℕ) → ℝ, (∀ x ∈ space L, 0 ≤ g x) →
    (∀ z ∈ space L, E μ (space L) (fun x => g x * W univ z x) ≤ 1) →
    ∀ z ∈ space L, g z ≤ r ^ Fintype.card V

theorem smooth_mixing [Nonempty V] (hη : 0 ≤ η) (hu : η ≤ 1)
    (hr : 1 ≤ r) (ha : Accepts L α r⁻¹) (hW : Tests μ L α W) (hw : Bounded μ L W r)
    (hA : 0 < A) (hc : Controls H η μ L A)
    (hn : (space L).Nonempty) (hf : density μ L f)
    (hd : 0 < δ) (hd1 : δ ≤ 1/2)
    (ht : timeCost A r * Fintype.card V * log (Fintype.card V / δ) ≤ m) :
    dist μ L (repeatRun H η μ L α m f) ≤ δ := by
  have hn' : (1:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  obtain ⟨u,v,rfl,hp,hv⟩ := list_clock hn' hd hd1 hr hA ht
  obtain ⟨g,hg,hgf,he,hg'⟩ := coverage H hη hu ha hW hf u
  have hat := dissipates hη hu ha hA hc
  have hh := smooth_tail hη hu ha (div_pos hA ha.pos) hat hn
    (repeat_density H hη hu ha hf u) hg hgf hr (hw g hg hg') hd hd1 (he.trans hp) v hv
  unfold repeatRun at *
  rwa [iterate_add_apply]

end Rising.Soft
end
end


/-! ## Reserve -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

def reserve (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (i : V) := ((L i).card:ℝ) - totalDeg G B i

omit [DecidableEq V] in
lemma reserve_pos (h : Slack G L B S) (i : V) : 0 < reserve G L B i :=
  h.pos.trans_le (h.bound i)

omit [DecidableEq V] in
lemma reserve_le (h : Slack G L B S) (i : V) : reserve G L B i ≤ (L i).card :=
  sub_le_self _ (sum_nonneg fun _ _ => sub_nonneg.mpr (h.high _))

omit [DecidableEq V] in
lemma card_pos' (h : Slack G L B S) (i : V) : (0:ℝ) < (L i).card :=
  (reserve_pos h i).trans_le (reserve_le h i)

omit [DecidableEq V] in
lemma reserve_ratio (h : Regular G L B S r) (i : V) :
    ((L i).card:ℝ) ≤ r * reserve G L B i := by
  have h₁ := (h.scale i).trans (mul_le_mul_of_nonneg_left (h.bound i) (sub_nonneg.mpr h.unit))
  unfold reserve
  linarith

omit [DecidableEq V] in
lemma reserve_norm (h : Slack G L B S) (i : V) (x : V → ℕ) :
    reserve G L B i ≤ norm G L B x i :=
  score_sum h.low h.high _ _ _ _

omit [DecidableEq V] in
lemma norm_le (h : Slack G L B S) (i : V) (x : V → ℕ) :
    norm G L B x i ≤ (L i).card :=
  (sum_le_sum (s := L i) (fun a _ => score_le h.low h.high i (G.neighborFinset i) x a)).trans_eq
    (by simp)

lemma Z_le_list (h : Regular G L B S r) :
    Z (law G h.low) (space L) ≤ r ^ Fintype.card V * ∏ i, reserve G L B i := by
  have he (x) (_ : x ∈ space L) : (law G h.low).w x ≤ 1 :=
    prod_le_one (fun e _ => (h.low e).le) (fun e _ => h.high e)
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,space,Fintype.card_piFinset,Nat.cast_prod]
  refine (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => reserve_ratio h i)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ]

end Rising.Soft
end
end


/-! ## Cylinder -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

def multiplier (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hB : ∀ e, 0 < B e) (s : Finset V) (z : V → ℕ) :=
  (∏ i ∈ s, reserve G L B i) / (law (inside G s) hB).w z

def cylinder (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hB : ∀ e, 0 < B e) (s : Finset V) (z x : V → ℕ) :=
  if ∀ i ∈ s, x i = z i then multiplier G L hB s z else 0

lemma multiplier_pos (h : Slack G L B S) (s : Finset V) (z : V → ℕ) :
    0 < multiplier G L h.low s z :=
  div_pos (prod_pos fun i _ => reserve_pos h i) ((law (inside G s) h.low).pos z)

lemma cylinder_nn (h : Slack G L B S) (s : Finset V) (z x : V → ℕ) :
    0 ≤ cylinder G L h.low s z x := ite_nonneg (multiplier_pos h _ _).le le_rfl

lemma cylinder_score (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e)
    (h1 : ∀ e, B e ≤ 1) (hx : x ∈ space L) (hy0 : y ∈ space L) (hi : i ∈ s)
    (hy : ∀ j ∈ s.erase i, y j = x j) :
    score B i (G.neighborFinset i) y (x i) * (law (inside G (s.erase i)) hB).w x ≤
      (law (inside G s) hB).w x := by
  have he : inside (inside G s) {i}ᶜ = inside G (s.erase i) := by
    ext j k
    change ((G.Adj j k ∧ j ∈ s ∧ k ∈ s) ∧ j ∈ ({i}ᶜ : Finset V) ∧ k ∈ ({i}ᶜ : Finset V)) ↔
      (G.Adj j k ∧ j ∈ s.erase i ∧ k ∈ s.erase i)
    simp only [mem_erase, mem_compl, mem_singleton]
    tauto
  have hn : (inside G s).neighborFinset i = s.filter (G.Adj i) := by
    ext j
    rw [SimpleGraph.mem_neighborFinset]
    change (G.Adj i j ∧ i ∈ s ∧ j ∈ s) ↔ _
    simp [hi,and_comm]
  have ha : score B i (s.filter (G.Adj i)) y (x i) = score B i (s.filter (G.Adj i)) x (x i) :=
    prod_congr rfl fun j hj => by
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      rw [hy j (mem_erase.mpr ⟨h.ne.symm,hj⟩)]
  have hy' : y ∈ pin L s y := own hy0 s
  have he' : mono (inside (inside G s) {i}ᶜ) x = mono (inside G (s.erase i)) x := by
    ext e
    induction e using Sym2.ind with
    | h j k => rw [Potts.Counting.mem_mono_mk,Potts.Counting.mem_mono_mk,he]
  have hg : (law (inside (inside G s) {i}ᶜ) hB).w x = (law (inside G (s.erase i)) hB).w x := by
    simp only [law,he']
  rw [factor_single (inside G s) hB (own hx {i}),hg,hn,
    score_split G B (x i) hi hy', ha, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (score_pos hB _ _ _ _).le (boundary_bound G hB h1 _ _ _ _).2)
    ((law (inside G (s.erase i)) hB).pos x).le

end Rising.Soft
end
end


/-! ## CylinderBound -/
section
open Potts.Counting (mem_mono_mk)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

lemma cylinder_empty (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hB : ∀ e, 0 < B e) (z x : V → ℕ) : cylinder G L hB ∅ z x = 1 := by
  have he : mono (inside G ∅) z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    induction e using Sym2.ind with
    | h i j => exact notMem_empty i (mem_mono_mk.mp h).1.2.1
  simp [cylinder,multiplier,law,he]

lemma cylinder_full (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hB : ∀ e, 0 < B e) (z x : V → ℕ) :
    cylinder G L hB univ z x =
      if x = z then (∏ i, reserve G L B i) / (law G hB).w z else 0 := by
  have he : mono (inside G univ) z = mono G z := by
    ext e
    induction e using Sym2.ind with
    | h i j =>
      rw [mem_mono_mk,mem_mono_mk]
      change (G.Adj i j ∧ i ∈ (univ : Finset V) ∧ j ∈ (univ : Finset V)) ∧ _ ↔ _
      simp
  have ht : (∀ i ∈ (univ : Finset V), x i = z i) ↔ x = z := by
    simp only [mem_univ,forall_const]; exact funext_iff.symm
  simp only [cylinder,ht,multiplier,law,he]

lemma cylinder_bound (h : Regular G L B S r) :
    Bounded (law G h.low) L (cylinder G L h.low) r := by
  intro g _ hw z hz
  let μ := law G h.low
  let R := ∏ i, reserve G L B i
  have hr : 0 < R := prod_pos fun i _ => reserve_pos h.toSlack _
  have he : E μ (space L) (fun x => g x * cylinder G L h.low univ z x) =
      g z * R / Z μ (space L) := by
    simp only [E,cylinder_full,mul_ite,mul_zero,sum_ite_eq',if_pos hz]
    unfold μ R
    rw [mul_left_comm,mul_div_cancel₀ _ ((law G h.low).pos z).ne']
  have hh := hw z hz
  rw [he,div_le_iff₀ (Z_pos μ _ ⟨z,hz⟩),one_mul] at hh
  exact le_of_mul_le_mul_right (hh.trans (Z_le_list h)) hr

lemma cylinder_fixed (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e)
    (ha : Disjoint s a) (z : V → ℕ) (hx : x ∈ space L) :
    refresh (law G hB) L a (cylinder G L hB s z) x = cylinder G L hB s z x := by
  refine (E_congr _ _ (g := fun _ => cylinder G L hB s z x) ?_).trans
    (E_const _ _ (pin_ne hx _) _)
  intro y hy
  have he : (∀ i ∈ s, y i = z i) ↔ (∀ i ∈ s, x i = z i) :=
    forall_congr' fun i => forall_congr' fun hi => by
      rw [(mem_filter.mp hy).2 i (disjoint_left.mp ha hi)]
  simp only [cylinder,he]

end Rising.Soft
end
end


/-! ## CylinderSingle -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

lemma cylinder_change (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (hB : ∀ e, 0 < B e) (hi : i ∈ s) (x z : V → ℕ) (c : ℕ) :
    cylinder G L hB s z (update x i c) =
      if c = z i then (if ∀ j ∈ s.erase i, x j = z j then multiplier G L hB s z else 0)
      else 0 := by
  have he : (∀ j ∈ s, update x i c j = z j) ↔
      c = z i ∧ ∀ j ∈ s.erase i, x j = z j := by
    refine ⟨fun h => ⟨by simpa using h i hi,fun j hj => ?_⟩,?_⟩
    · obtain ⟨hne,hj⟩ := mem_erase.mp hj
      simpa only [update_of_ne hne] using h j hj
    · rintro ⟨h,h'⟩ j hj
      by_cases he : j = i
      · subst j; simpa
      · rw [update_of_ne he,h' j (mem_erase.mpr ⟨he,hj⟩)]
  unfold cylinder
  rw [if_congr he rfl rfl]
  split_ifs <;> tauto

lemma cylinder_single (h : Slack G L B S) (hi : i ∈ s) (hz : z ∈ space L) (hx : x ∈ space L) :
    norm G L B x i * refresh (law G h.low) L {i} (cylinder G L h.low s z) x ≤
      reserve G L B i * cylinder G L h.low (s.erase i) z x := by
  have hn := h.pos.trans_le (norm_ge h x i)
  change norm G L B x i * P (law G h.low) L i (cylinder G L h.low s z) x ≤ _
  rw [avg_eq G h.low hx,mul_div_cancel₀ _ hn.ne']
  simp only [cylinder_change G L h.low hi x z,mul_ite,mul_zero,sum_ite_eq',if_pos (in_space.mp hz i)]
  by_cases he : ∀ j ∈ s.erase i, x j = z j
  · simp only [cylinder,if_pos he,multiplier]
    have hw := cylinder_score G h.low h.high hz hx hi he
    rw [← mul_prod_erase s _ hi]
    have hp := (law (inside G s) h.low).pos z
    have hk := (law (inside G (s.erase i)) h.low).pos z
    have ht := reserve_pos h i
    have ht' : 0 < ∏ j ∈ s.erase i, reserve G L B j := prod_pos fun _ _ => reserve_pos h _
    field_simp
    exact hw
  · simp only [cylinder,if_neg he,mul_zero,le_refl]

end Rising.Soft
end
end


/-! ## CylinderBlock -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

lemma cylinder_erase (h : Slack G L B S) (i : V) (s : Finset V)
    (hz : z ∈ space L) (hx : x ∈ space L) :
    refresh (law G h.low) L {i} (cylinder G L h.low s z) x ≤
      cylinder G L h.low (s.erase i) z x := by
  by_cases hi : i ∈ s
  · apply le_of_mul_le_mul_left _ (h.pos.trans_le (norm_ge h x i))
    exact (cylinder_single h hi hz hx).trans (mul_le_mul_of_nonneg_right
      (reserve_norm h _ _) (cylinder_nn h _ _ _))
  · rw [erase_eq_of_notMem hi,cylinder_fixed G h.low (by simpa using hi) z hx]

lemma cylinder_reduce (h : Slack G L B S) (s : Finset V) (hi : i ∈ a)
    (hz : z ∈ space L) (x : V → ℕ) :
    refresh (law G h.low) L a (cylinder G L h.low s z) x ≤
      refresh (law G h.low) L a (cylinder G L h.low (s.erase i) z) x := by
  have he := refresh_mono (law G h.low) a
    (fun _ hx => cylinder_erase h i s hz hx) x
  rwa [refresh_tower _ (singleton_subset_iff.mpr hi)] at he

lemma cylinder_block (h : Slack G L B S) (s : Finset V) (e : V × V)
    (hz : z ∈ space L) (hx : x ∈ space L) :
    refresh (law G h.low) L (block e) (cylinder G L h.low s z) x ≤
      cylinder G L h.low (s \ block e) z x := by
  have h₁ : e.1 ∈ block e := by simp [block]
  have h₂ : e.2 ∈ block e := by simp [block]
  have he : (s.erase e.1).erase e.2 = s \ block e := by
    ext i; simp only [mem_erase,mem_sdiff,block,mem_insert,mem_singleton]; tauto
  refine (cylinder_reduce h s h₁ hz x).trans
    ((cylinder_reduce h _ h₂ hz x).trans_eq ?_)
  rw [he,cylinder_fixed G h.low sdiff_disjoint z hx]

def heat (V : Type) (_ : V × V) (_ : V → ℕ) : ℝ := 1

lemma heat_accepts (L : V → Finset ℕ) (hr : 1 ≤ r) : Accepts L (heat V) r⁻¹ :=
  ⟨inv_pos.mpr (zero_lt_one.trans_le hr),inv_le_one_of_one_le₀ hr,
    fun _ _ _ => inv_le_one_of_one_le₀ hr,fun _ _ _ => le_rfl, fun _ _ _ _ _ => rfl⟩

lemma heat_tests (h : Slack G L B S) :
    Tests (law G h.low) L (heat V) (cylinder G L h.low) := by
  refine ⟨fun s z _ x _ => cylinder_nn h s z x,fun z _ x _ => cylinder_empty _ _ _ z x,
    fun _ _ he z _ _ hx => cylinder_fixed G h.low he z hx,?_⟩
  intro s e _
  exact ⟨1,zero_le_one,le_rfl,fun _ _ => le_rfl,
    fun _ hz _ hx => mul_le_mul_of_nonneg_left (cylinder_block h s e hz hx) zero_le_one⟩

end Rising.Soft
end
end


/-! ## SingleProposal -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

def proposal (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (B : Sym2 V → ℝ)
    (e : V × V) (x : V → ℕ) :=
  if e.1 = e.2 then norm G L B x e.1 / (L e.1).card else 1

omit [DecidableEq V] in
lemma reserve_accepts (h : Regular G L B S r) (x : V → ℕ) (i : V) :
    r⁻¹ ≤ norm G L B x i / (L i).card := by
  rw [le_div_iff₀ (card_pos' h.toSlack i),inv_mul_le_iff₀ (zero_lt_one.trans_le h.unit)]
  exact (reserve_ratio h i).trans (mul_le_mul_of_nonneg_left (reserve_norm h.toSlack i x)
    (zero_le_one.trans h.unit))

lemma norm_const (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (hy : y ∈ pin L {i} x) : norm G L B y i = norm G L B x i := by
  refine sum_congr rfl fun a _ => prod_congr rfl fun j hj => ?_
  have hn := ((G.mem_neighborFinset _ _).mp hj).ne.symm
  rw [(mem_filter.mp hy).2 j (by simpa using hn)]

lemma proposal_accepts (h : Regular G L B S r) :
    Accepts L (proposal G L B) r⁻¹ := by
  have hh := h.toSlack
  have hu := inv_le_one_of_one_le₀ h.unit
  refine ⟨inv_pos.mpr (zero_lt_one.trans_le h.unit),hu,?_,?_,?_⟩
  · intro e x _
    unfold proposal
    split
    · exact reserve_accepts h _ _
    · exact hu
  · intro e x _
    unfold proposal
    split
    · exact (div_le_one (card_pos' hh _)).mpr (norm_le hh _ _)
    · exact le_rfl
  · rintro ⟨i,j⟩ x _ y hy
    by_cases he : i = j
    · subst j
      simp only [block,insert_eq_of_mem (mem_singleton_self i)] at hy
      simp only [proposal,if_true,norm_const G B hy]
    · simp [proposal,he]

lemma proposal_hit (h : Slack G L B S) (hi : i ∈ s) (hz : z ∈ space L) (hx : x ∈ space L) :
    proposal G L B (i,i) x * refresh (law G h.low) L {i} (cylinder G L h.low s z) x ≤
      reserve G L B i / (L i).card * cylinder G L h.low (s.erase i) z x := by
  simp only [proposal,if_true,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (cylinder_single h hi hz hx) (Nat.cast_nonneg _)

end Rising.Soft
end
end


/-! ## ProposalTests -/
section
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}

lemma proposal_tests (h : Slack G L B S) :
    Tests (law G h.low) L (proposal G L B) (cylinder G L h.low) := by
  refine ⟨fun s z _ x _ => cylinder_nn h s z x,fun z _ x _ => cylinder_empty _ _ _ z x,
    fun _ _ he z _ _ hx => cylinder_fixed G h.low he z hx,?_⟩
  rintro s ⟨i,j⟩ hij
  by_cases he : i = j
  · subst j
    have he : block (i,i) = ({i} : Finset V) := by simp [block]
    have hs : i ∈ s := by simpa [he] using hij
    have hp := card_pos' h i
    refine ⟨reserve G L B i / (L i).card,div_nonneg (reserve_pos h i).le hp.le,
      (div_le_one hp).mpr (reserve_le h i),?_,?_⟩
    · intro x _
      simp only [proposal,if_true]
      exact div_le_div_of_nonneg_right (reserve_norm h i x) hp.le
    · intro z hz x hx
      rw [he,sdiff_singleton_eq_erase]
      exact proposal_hit h hs hz hx
  · have hh (x : V → ℕ) : proposal G L B (i,j) x = 1 := if_neg he
    refine ⟨1,zero_le_one,le_rfl,fun x _ => (hh x).ge,?_⟩
    intro z hz x hx
    rw [hh,one_mul,one_mul]
    exact cylinder_block h s _ hz hx

lemma all_controls [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hη : 0 ≤ η) (hu : η ≤ 1)
    (h : Regular G L B S r) (ht : 0 < t) (hq : Spare (cold G B t) L)
    (hem : ∀ i j, ¬ (exchanges G L B t).Adj i j)
    (hx : x ∈ space L) : Controls H η (law G h.low) L (exchangeCost h.unit t) := by
  intro f hf
  refine (no_exchanges h ht hq hem hf hx).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (singles_amount H hη hu _ hf)
    (zero_le_one.trans (exchange_unit _ _))

end Rising.Soft
end
end


/-! ## ListKernel -/
section
/-! # List Potts chains and the finite-state mixing statement

Conditioning uses the full list fibre. States with zero weight do not
contribute to its mass. The transition matrix and its powers are taken on
the positive support. -/
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}

def mass (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) (x : V → ℕ) :=
  ∏ e ∈ mono G x, B e

def support (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) := (space L).filter fun x => 0 < mass G B x

def prob (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (x : V → ℕ) :=
  mass G B x / ∑ y ∈ space L, mass G B y

def conditional (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (a : Finset V) (x y : V → ℕ) :=
  if y ∈ pin L a x then mass G B y / ∑ z ∈ pin L a x, mass G B z else 0

def kernel (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (α : V × V → (V → ℕ) → ℝ) (x y : V → ℕ) :=
  draw H η fun e => (1-α e x) * (if x = y then 1 else 0) +
    α e x * conditional G L B (block e) x y

def distance (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (K : (V → ℕ) → (V → ℕ) → ℝ) (k : ℕ) (x : V → ℕ) :=
  let T := support G L B
  (1/2 : ℝ) * ∑ y ∈ T, |markovPow T K k x y - prob G L B y|

def Fast (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (K : (V → ℕ) → (V → ℕ) → ℝ) (A : ℝ) :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ k : ℕ,
    A * Fintype.card V * Real.log (Fintype.card V / δ) ≤ k →
      ∀ x ∈ support G L B, distance G L B K k x ≤ δ

lemma support_pos (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hB : ∀ e, 0 < B e) : support G L B = space L :=
  filter_true_of_mem (fun x _ => (law G hB).pos x)

lemma kernel_pos (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hB : ∀ e, 0 < B e) (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (α : V × V → (V → ℕ) → ℝ) (x y : V → ℕ) :
    kernel G L B H η α x y =
    run H η (law G hB) L α (fun z => if z = y then 1 else 0) x := by
  simp only [kernel,run,attempt,conditional,refresh,E,mul_ite,mul_one,mul_zero,
    sum_ite_eq',ite_div,zero_div]
  rfl

end Rising.Soft
end
end


/-! ## ListForward -/
section
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}

lemma forward (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V) [DecidableRel H.Adj]
    (η : ℝ) (hB : ∀ e, 0 < B e) (ha : Accepts L α κ) (hy : y ∈ space L) (f : (V → ℕ) → ℝ) :
    (law G hB).w y * run H η (law G hB) L α f y / Z (law G hB) (space L) =
    ∑ z ∈ space L, ((law G hB).w z * f z / Z (law G hB) (space L)) * kernel G L B H η α z y := by
  have h := run_pair ha H η (law G hB) f (fun z => if z = y then 1 else 0)
  simp only [E,mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos hy] at h
  rw [h,sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [kernel_pos G L hB H η α,div_mul_eq_mul_div,mul_assoc]

lemma law_at (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V) [DecidableRel H.Adj]
    (η : ℝ) (hB : ∀ e, 0 < B e) (ha : Accepts L α κ) (hx : x ∈ space L) (hy : y ∈ space L) (t : ℕ) :
    markovPow (space L) (kernel G L B H η α) t x y =
      (law G hB).w y * repeatRun H η (law G hB) L α t (initial (law G hB) L x) y /
        Z (law G hB) (space L) := by
  induction t generalizing y with
  | zero =>
    have hp := Z_pos (law G hB) _ ⟨x,hx⟩
    simp only [markovPow,repeatRun,Function.iterate_zero_apply,initial,mul_ite,mul_zero,
      mul_div_cancel₀ _ ((law G hB).pos y).ne',ite_div,div_self hp.ne',zero_div]
  | succ t ih =>
    rw [markovPow_succ_right _ _ t x hx y hy,repeat_succ,forward G H η hB ha hy]
    exact sum_congr rfl fun z hz => congrArg (· * kernel G L B H η α z y) (ih hz)


lemma distance_pos (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V)
    [DecidableRel H.Adj] (η : ℝ) (hB : ∀ e, 0 < B e)
    (ha : Accepts L α κ) (hx : x ∈ space L) (k : ℕ) :
    distance G L B (kernel G L B H η α) k x = dist (law G hB) L
      (repeatRun H η (law G hB) L α k (initial (law G hB) L x)) := by
  have hp := Z_pos (law G hB) _ ⟨x,hx⟩
  rw [distance,support_pos G L hB,dist,E,sum_div]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  have hg : prob G L B y = (law G hB).w y / Z (law G hB) (space L) := rfl
  rw [law_at G H η hB ha hx hy,hg,← sub_div,abs_div,abs_of_pos hp,
    ← mul_sub_one, abs_mul, abs_of_pos ((law G hB).pos y)]

end Rising.Soft
end
end


/-! ## PositiveList -/
section
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}

def pairKernel (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (t η : ℝ) :=
  kernel G L B (exchanges G L B t) η (heat V)

def proposalKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (B : Sym2 V → ℝ) :=
  kernel G L B G 0 (proposal G L B)

def pairTime (hr : 1 ≤ r) (t : ℝ) :=
  8*r + (4+2*(2*r))*(mixedCost hr t / r⁻¹)

def proposalTime (hr : 1 ≤ r) (t : ℝ) := timeCost (exchangeCost hr t) r

lemma pairTime_pos (hr : 1 ≤ r) (t : ℝ) : 0 < pairTime hr t := by
  have := zero_lt_one.trans_le hr
  have := mixed_pos hr t
  unfold pairTime
  positivity

lemma proposalTime_pos (hr : 1 ≤ r) (t : ℝ) : 0 < proposalTime hr t := by
  have := zero_lt_one.trans_le hr
  have := zero_lt_one.trans_le (exchange_unit hr t)
  unfold proposalTime timeCost
  positivity

variable [Nonempty V]

lemma positive_fast (h : Regular G L B S r) (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : Accepts L α r⁻¹) (hw : Tests (law G h.low) L α (cylinder G L h.low))
    (hA : 0 < A) (hc : ∀ x ∈ space L, Controls H η (law G h.low) L A)
    (hK : timeCost A r ≤ K) : Fast G L B (kernel G L B H η α) K := by
  intro δ hd hd1 k hk x hx
  rw [support_pos G L h.low] at hx
  have hn : (1:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  rw [distance_pos G H η h.low ha hx]
  exact smooth_mixing hη hu h.unit ha hw (cylinder_bound h) hA (hc x hx) ⟨x,hx⟩
    (initial_density _ hx) hd hd1 ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (size_pos V).le)
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (log_lower hn hd hd1))).trans hk)

theorem positive_pair (h : Regular G L B S r) (ht : 0 < t) (ht' : t < 1)
    (hq : Spare (cold G B t) L) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hb : β ≤ 1) (he : ∀ i j, (exchanges G L B t).Adj i j → β ≤ B s(i,j))
    (hp : 0 < β + η) :
    Fast G L B (pairKernel G L B t η) (pairTime h.unit t / (β+η)) := by
  refine positive_fast h hη hu (heat_accepts L h.unit) (heat_tests h.toSlack)
    (div_pos (mixed_pos h.unit t) hp) (fun _ hx _ hf =>
      mixed_bound h ht ht' hq hη hu hb he hp hf hx) ?_
  rw [timeCost,pairTime,le_div_iff₀ hp,add_mul]
  exact add_le_add (by nlinarith [h.unit]) (le_of_eq (by field_simp))

theorem positive_proposal (h : Regular G L B S r)
    (ht : 0 < t) (hq : Spare (cold G B t) L)
    (hem : ∀ i j, ¬ (exchanges G L B t).Adj i j) :
    Fast G L B (proposalKernel G L B) (proposalTime h.unit t) :=
  positive_fast h le_rfl zero_le_one (proposal_accepts h) (proposal_tests h.toSlack)
    (zero_lt_one.trans_le (exchange_unit h.unit t))
    (fun _ hx => all_controls G le_rfl zero_le_one h ht hq hem hx) le_rfl

end Rising.Soft
end
end


/-! ## ListParameters -/
section
/-! # Arbitrary equality factors, including hard edges -/
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

structure Fits (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (S r : ℝ) : Prop where
  pos : 0 < S
  low : ∀ e, 0 ≤ B e
  high : ∀ e, B e ≤ 1
  bound : ∀ i, S ≤ (L i).card - totalDeg G B i
  unit : 1 ≤ r
  scale : ∀ i, totalDeg G B i ≤ (r-1)*S

lemma Fits.space_ne (h : Fits G L B S r) : (space L).Nonempty := by
  have hp (i) : (L i).Nonempty := by
    apply card_pos.mp
    apply Nat.cast_pos (α := ℝ) |>.mp
    have hD : 0 ≤ totalDeg G B i := sum_nonneg fun _ _ => sub_nonneg.mpr (h.high _)
    exact (h.pos.trans_le (h.bound i)).trans_le (sub_le_self _ hD)
  choose x hx using hp
  exact ⟨x,in_space.mpr hx⟩

omit [DecidableEq V] in
lemma mass_nn (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : ∀ e, 0 ≤ B e) (x : V → ℕ) : 0 ≤ mass G B x :=
  prod_nonneg fun e _ => hb e

lemma mass_illegal (hb : ∀ e, 0 ≤ B e) (hx : x ∈ space L) (hn : x ∉ support G L B) :
    mass G B x = 0 := (mass_nn G hb x).eq_or_lt.elim Eq.symm
      fun h => False.elim (hn (mem_filter.mpr ⟨hx,h⟩))

lemma support_ne (h : Fits G L B S r) (ht : 0 < t) (hq : Spare (cold G B t) L) :
    (support G L B).Nonempty := by
  obtain ⟨x,hx⟩ := h.space_ne
  obtain ⟨z,hz,hc,_,_⟩ := repair (B := fun _ => 1) (f := fun _ => 0) hq
    (fun _ => zero_lt_one) (fun _ => le_rfl) G (fun _ _ => le_rfl)
    (own hx univ) (Subset.refl _)
  refine ⟨z,mem_filter.mpr ⟨(mem_filter.mp hz).1,prod_pos fun e he => ?_⟩⟩
  induction e using Sym2.ind with
  | h i j =>
    obtain ⟨ha,hz'⟩ := Potts.Counting.mem_mono_mk.mp he
    by_contra! hl
    have he : (cold G B t).Adj i j := ⟨ha,sub_lt_sub_left (hl.trans_lt ht) _⟩
    exact hc i (mem_univ _) j he hz'.symm

lemma pin_mass_pos (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) (s : Finset V) :
    0 < ∑ y ∈ pin L s x, mass G B y :=
  sum_pos' (fun y _ => mass_nn G hb y)
    ⟨x,own (mem_filter.mp hx).1 s,(mem_filter.mp hx).2⟩

lemma total_mass_pos (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) :
    0 < ∑ y ∈ space L, mass G B y :=
  sum_pos' (fun y _ => mass_nn G hb y)
    ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

end Rising.Soft
end
end


/-! ## LiftWeights -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

def liftB (B : Sym2 V → ℝ) (d : ℝ) (e : Sym2 V) := max (B e) d

omit [Fintype V] [DecidableEq V] in
lemma lift_pos (B : Sym2 V → ℝ) (hd : 0 < d) (e : Sym2 V) :
    0 < liftB B d e := hd.trans_le (le_max_right _ _)

omit [DecidableEq V] in
lemma lift_regular (h : Fits G L B S r) (hd : 0 < d) (hd' : d ≤ 1) :
    Regular G L (liftB B d) S r := by
  have he (i) : totalDeg G (liftB B d) i ≤ totalDeg G B i :=
    sum_le_sum fun _ _ => sub_le_sub_left (le_max_left _ _) _
  exact ⟨⟨h.pos,lift_pos B hd,fun e => max_le (h.high e) hd',fun i =>
    (h.bound i).trans (sub_le_sub_left (he i) _)⟩,h.unit,fun i => (he i).trans (h.scale i)⟩

omit [Fintype V] [DecidableEq V] in
lemma cold_lift (G : SimpleGraph V) (B : Sym2 V → ℝ) (hd : d < t) :
    cold G (liftB B d) t = cold G B t := by
  ext i j
  change G.Adj i j ∧ 1-t < 1-max (B s(i,j)) d ↔ G.Adj i j ∧ 1-t < 1-B s(i,j)
  simp only [sub_lt_sub_iff_left,max_lt_iff,hd,and_true]

omit [DecidableEq V] in
lemma spare_eq {H : SimpleGraph V} [DecidableRel H.Adj] (he : H = G) (hq : Spare G L) :
    Spare H L := by
  subst H
  rename_i d₁ d₂
  have he := Subsingleton.elim d₁ d₂
  cases he
  exact hq

omit [DecidableEq V] in
lemma tight_eq {H : SimpleGraph V} [DecidableRel H.Adj] (L : V → Finset ℕ) (he : H = G) :
    tightGraph H L = tightGraph G L := by
  subst H
  rename_i d₁ d₂
  have he := Subsingleton.elim d₁ d₂
  cases he
  rfl

omit [DecidableEq V] in
lemma exchanges_lift (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (hd : d < t) :
    exchanges G L (liftB B d) t = exchanges G L B t :=
  tight_eq L (cold_lift G B hd)

lemma lift_support (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (hd : 0 < d) : support G L (liftB B d) = space L :=
  support_pos G L (lift_pos B hd)

lemma kernel_eq {H' : SimpleGraph V} [DecidableRel H'.Adj]
    (he : H' = H) (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (η : ℝ) (α : V × V → (V → ℕ) → ℝ) :
    kernel G L B H' η α = kernel G L B H η α := by
  subst H'
  congr 1

end Rising.Soft
end
end


/-! ## ListRows -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

lemma conditional_row (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) (s : Finset V) :
    ∑ y ∈ space L, conditional G L B s x y = 1 := by
  unfold conditional
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show pin L s x ⊆ space L from filter_subset _ _),
    ← sum_div,div_self (pin_mass_pos hb hx s).ne']

lemma kernel_off (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B)
    (hy : y ∉ support G L B) (H : SimpleGraph V) [DecidableRel H.Adj]
    (η : ℝ) (α : V × V → (V → ℕ) → ℝ) :
    kernel G L B H η α x y = 0 := by
  have hne : x ≠ y := fun he => hy (he ▸ hx)
  have hz (a) : conditional G L B a x y = 0 := by
    unfold conditional
    split
    · rename_i h
      rw [mass_illegal hb (mem_filter.mp h).1 hy,zero_div]
    · rfl
  simp only [kernel,draw,if_neg hne,hz,mul_zero,add_zero,sum_const_zero]

lemma kernel_nn (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hb : ∀ e, 0 ≤ B e) (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : ∀ e, 0 ≤ α e x ∧ α e x ≤ 1) (L : V → Finset ℕ) (y : V → ℕ) :
    0 ≤ kernel G L B H η α x y :=
  sum_nonneg fun e _ => mul_nonneg (weight_nn H hη hu e) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr (ha e).2) (ite_nonneg zero_le_one le_rfl))
    (mul_nonneg (ha e).1 (ite_nonneg (div_nonneg (mass_nn G hb y)
      (sum_nonneg fun _ _ => mass_nn G hb _)) le_rfl)))

variable [Nonempty V]

lemma kernel_row (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (α : V × V → (V → ℕ) → ℝ) (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) :
    ∑ y ∈ support G L B, kernel G L B H η α x y = 1 := by
  rw [sum_subset (show support G L B ⊆ space L from filter_subset _ _)
    (fun _ _ hy => kernel_off hb hx hy H η α)]
  unfold kernel
  rw [← Low.draw_sum H η _ (fun e y => (1-α e x) * (if x = y then 1 else 0) +
    α e x * conditional G L B (block e) x y)]
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,if_pos (mem_filter.mp hx).1,
    conditional_row hb hx,mul_one,sub_add_cancel,draw_const]

lemma kernel_bound (H : SimpleGraph V) [DecidableRel H.Adj] (hb : ∀ e, 0 ≤ B e)
    (hη : 0 ≤ η) (hu : η ≤ 1) (ha : Accepts L α κ)
    (hx : x ∈ support G L B) (hy : y ∈ support G L B) :
    ‖kernel G L B H η α x y‖ ≤ 1 := by
  have he (z) := kernel_nn G H hb hη hu (α := α)
    (fun e => ⟨ha.nn e (mem_filter.mp hx).1,ha.high e _ (mem_filter.mp hx).1⟩) L z
  rw [Real.norm_eq_abs,abs_of_nonneg (he y)]
  exact (single_le_sum (f := kernel G L B H η α x) (fun z _ => he z) hy).trans_eq
    (kernel_row H η α hb hx)

end Rising.Soft
end
end


/-! ## LiftLimits -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

omit [Fintype V] [DecidableEq V] in
lemma lift_limit (hb : ∀ e, 0 ≤ B e) (e : Sym2 V) :
    Tendsto (fun d => liftB B d e) (𝓝[>] (0:ℝ)) (𝓝 (B e)) := by
  have he := (tendsto_const_nhds : Tendsto (fun _ : ℝ => B e) (𝓝[>] 0) (𝓝 (B e))).max
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))
  rwa [max_eq_left (hb e)] at he

omit [DecidableEq V] in
lemma mass_limit (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e, 0 ≤ B e)
    (x : V → ℕ) :
    Tendsto (fun d => mass G (liftB B d) x) (𝓝[>] (0:ℝ)) (𝓝 (mass G B x)) :=
  tendsto_finsetProd _ fun e _ => lift_limit hb e

lemma prob_limit (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) (y : V → ℕ) :
    Tendsto (fun d => prob G L (liftB B d) y) (𝓝[>] (0:ℝ)) (𝓝 (prob G L B y)) :=
  (mass_limit G hb y).div (tendsto_finsetSum _ fun z _ => mass_limit G hb z)
    (total_mass_pos hb hx).ne'

lemma conditional_limit (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B)
    (a : Finset V) (y : V → ℕ) :
    Tendsto (fun d => conditional G L (liftB B d) a x y) (𝓝[>] (0:ℝ))
      (𝓝 (conditional G L B a x y)) := by
  by_cases h : y ∈ pin L a x
  · simp only [conditional,if_pos h]
    exact (mass_limit G hb y).div (tendsto_finsetSum _ fun z _ => mass_limit G hb z)
      (pin_mass_pos hb hx _).ne'
  · simp only [conditional,if_neg h]; exact tendsto_const_nhds

lemma proposal_limit (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hb : ∀ e, 0 ≤ B e) (e : V × V) (x : V → ℕ) :
    Tendsto (fun d => proposal G L (liftB B d) e x) (𝓝[>] (0:ℝ)) (𝓝 (proposal G L B e x)) := by
  by_cases h : e.1 = e.2
  · simp only [proposal,if_pos h,norm,score]
    refine Tendsto.div_const (tendsto_finsetSum _ fun c _ =>
      tendsto_finsetProd _ fun j _ => ?_) _
    by_cases he : c = x j
    · simp only [edgeAt,if_pos he]; exact lift_limit hb _
    · simp only [edgeAt,if_neg he]; exact tendsto_const_nhds
  · simp only [proposal,if_neg h]; exact tendsto_const_nhds

lemma kernel_limit (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) (y : V → ℕ)
    (ha : ∀ e x, Tendsto (fun d => α' d e x) (𝓝[>] (0:ℝ)) (𝓝 (α e x))) :
    Tendsto (fun d => kernel G L (liftB B d) H η (α' d) x y) (𝓝[>] (0:ℝ))
      (𝓝 (kernel G L B H η α x y)) :=
  tendsto_finsetSum _ fun e _ => Tendsto.const_mul _ (Tendsto.add
    ((tendsto_const_nhds.sub (ha e x)).mul_const _) ((ha e x).mul (conditional_limit hb hx _ y)))

end Rising.Soft
end
end


/-! ## SupportedLaw -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

def row (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ)
    (α : V × V → (V → ℕ) → ℝ) (k : ℕ) (x y : V → ℕ) :=
  if y ∈ support G L B then markovPow (support G L B) (kernel G L B H η α) k x y else 0

lemma row_zero (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ) (α : V × V → (V → ℕ) → ℝ)
    (hx : x ∈ support G L B) (y : V → ℕ) :
    row G L B H η α 0 x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y; simp [row,hx,markovPow]
  · simp [row,markovPow,h]

lemma row_next (H : SimpleGraph V) [DecidableRel H.Adj] (η : ℝ) (α : V × V → (V → ℕ) → ℝ)
    (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) (k : ℕ) (y : V → ℕ) :
    row G L B H η α (k+1) x y =
      ∑ z ∈ space L, row G L B H η α k x z * kernel G L B H η α z y := by
  rw [← sum_subset (show support G L B ⊆ space L from filter_subset _ _)
    (fun z _ hz => by rw [row,if_neg hz,zero_mul])]
  by_cases hy : y ∈ support G L B
  · rw [row,if_pos hy,markovPow_succ_right _ _ k x hx y hy]
    exact sum_congr rfl fun z hz => by rw [row,if_pos hz]
  · rw [row,if_neg hy]
    exact (sum_eq_zero fun z hz => by rw [kernel_off hb hz hy,mul_zero]).symm

lemma row_limit [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hb : ∀ e, 0 ≤ B e) (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : ∀ e x, Tendsto (fun d => α' d e x) (𝓝[>] (0:ℝ)) (𝓝 (α e x)))
    (har : ∀ d, 0 < d → d < 1 → Accepts L (α' d) κ)
    (hx : x ∈ support G L B) (k : ℕ) (hy : y ∈ space L) :
    Tendsto (fun d => row G L (liftB B d) H η (α' d) k x y) (𝓝[>] (0:ℝ))
      (𝓝 (row G L B H η α k x y)) := by
  have hp (d : ℝ) (hd : 0 < d) : x ∈ support G L (liftB B d) := by
    rw [lift_support _ _ _ hd]; exact (mem_filter.mp hx).1
  induction k generalizing y with
  | zero =>
    rw [row_zero _ _ _ hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (row_zero _ _ _ (hp d hd) y).symm
  | succ k ih =>
    rw [row_next _ _ _ hb hx k]
    have he (z) (hz : z ∈ space L) :
        Tendsto (fun d => row G L (liftB B d) H η (α' d) k x z *
          kernel G L (liftB B d) H η (α' d) z y) (𝓝[>] (0:ℝ))
          (𝓝 (row G L B H η α k x z * kernel G L B H η α z y)) := by
      by_cases hs : z ∈ support G L B
      · exact (ih hz).mul (kernel_limit H η hb hs y ha)
      have hl : row G L B H η α k x z = 0 := if_neg hs
      have ht := ih hz
      rw [hl] at ht
      rw [hl,zero_mul]
      refine ht.zero_mul_isBoundedUnder_le ⟨1,?_⟩
      change ∀ᶠ d : ℝ in 𝓝[>] 0, ‖kernel G L (liftB B d) H η (α' d) z y‖ ≤ 1
      have h1 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin,h1] with d hd hd1
      have hb' : ∀ e, 0 ≤ liftB B d e := fun e => (lift_pos B (show 0 < d from hd) e).le
      exact kernel_bound H hb' hη hu (har d hd hd1)
        (x := z) (y := y) (by rwa [lift_support _ _ _ hd]) (by rwa [lift_support _ _ _ hd])
    refine (tendsto_finsetSum _ he).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (row_next H η (α' d) (fun e => (lift_pos B hd e).le) (hp d hd) k y).symm

end Rising.Soft
end
end


/-! ## ClosedList -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

variable [Nonempty V]

set_option maxHeartbeats 600000 in
lemma closed_fast (hb : ∀ e, 0 ≤ B e) (hη : 0 ≤ η) (hu : η ≤ 1)
    (ha : ∀ e x, Tendsto (fun d => α' d e x) (𝓝[>] (0:ℝ)) (𝓝 (α e x)))
    (har : ∀ d, 0 < d → d < 1 → Accepts L (α' d) κ)
    (ht : 0 < t)
    (hf : ∀ d, 0 < d → d < 1 → d < t →
      Fast G L (liftB B d) (kernel G L (liftB B d) H η (α' d)) A) :
    Fast G L B (kernel G L B H η α) A := by
  intro δ hd hd1 k hk x hx
  let T := support G L B
  let F (b : Sym2 V → ℝ) (a : V × V → (V → ℕ) → ℝ) (y : V → ℕ) :=
    |row G L b H η a k x y - prob G L b y|
  have he (b a) : distance G L b (kernel G L b H η a) k x =
      (1/2 : ℝ) * ∑ y ∈ support G L b, F b a y :=
    congrArg ((1/2 : ℝ) * ·) (sum_congr rfl fun y hy => by simp only [F,row,if_pos hy])
  have hl : Tendsto (fun d => (1/2 : ℝ) * ∑ y ∈ T, F (liftB B d) (α' d) y)
      (𝓝[>] (0:ℝ)) (𝓝 ((1/2 : ℝ) * ∑ y ∈ T, F B α y)) :=
    (tendsto_finsetSum T fun y hy =>
      ((row_limit (y := y) H hb hη hu ha har hx k (mem_filter.mp hy).1).sub (prob_limit hb hx y)).abs).const_mul _
  rw [he]
  apply le_of_tendsto hl
  have he1 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have het : ∀ᶠ d : ℝ in 𝓝[>] 0, d < t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  filter_upwards [self_mem_nhdsWithin,he1,het] with d hd' h1 htd
  have hs : T ⊆ support G L (liftB B d) := by
    rw [lift_support _ _ _ hd']; exact filter_subset _ _
  have hh := hf d hd' h1 htd δ hd hd1 k hk x (hs hx)
  rw [he] at hh
  exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 1/2)).trans hh

/-- Heat bath on a singleton or a uniformly chosen neighboring tight cold edge. -/
theorem pair_mixing (h : Fits G L B S r) (ht : 0 < t) (ht' : t < 1)
    (hq : Spare (cold G B t) L) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hb : β ≤ 1) (he : ∀ i j, (exchanges G L B t).Adj i j → β ≤ B s(i,j))
    (hp : 0 < β + η) :
    Fast G L B (pairKernel G L B t η) (pairTime h.unit t / (β+η)) := by
  refine closed_fast (α' := fun _ => heat V) h.low hη hu (fun _ _ => tendsto_const_nhds)
    (fun _ _ _ => heat_accepts L h.unit) ht ?_
  intro d hd hd1 htd
  have hh := lift_regular h hd hd1.le
  have hq' := spare_eq (cold_lift G B htd) hq
  have he' (i j) (ha : (exchanges G L (liftB B d) t).Adj i j) : β ≤ liftB B d s(i,j) := by
    rw [exchanges_lift G L B htd] at ha
    exact (he i j ha).trans (le_max_left _ _)
  have hm := positive_pair hh ht ht' hq' hη hu hb he' hp
  unfold pairKernel at hm
  rwa [kernel_eq (exchanges_lift G L B htd)] at hm

/-- Uniform list proposals with the exact probability of accepting a candidate. -/
theorem proposal_mixing (h : Fits G L B S r)
    (ht : 0 < t) (hq : Spare (cold G B t) L)
    (hem : ∀ i j, ¬ (exchanges G L B t).Adj i j) :
    Fast G L B (proposalKernel G L B) (proposalTime h.unit t) := by
  refine closed_fast (α' := fun d => proposal G L (liftB B d)) h.low le_rfl zero_le_one
    (proposal_limit G L h.low)
    (fun _ hd hd' => proposal_accepts (lift_regular h hd hd'.le)) ht ?_
  intro d hd hd1 htd
  exact positive_proposal (lift_regular h hd hd1.le) ht (spare_eq (cold_lift G B htd) hq)
    (by rw [exchanges_lift G L B htd]; exact hem)

end Rising.Soft
end
end


/-! ## DefaultCold -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

def coldLevel (r : ℝ) := 1/(2*r)

lemma cold_pos (hr : 1 ≤ r) : 0 < coldLevel r := by
  have := zero_lt_one.trans_le hr
  unfold coldLevel
  positivity

lemma cold_half (hr : 1 ≤ r) : coldLevel r ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma cold_lt (hr : 1 ≤ r) : coldLevel r < 1 :=
  (cold_half hr).trans_lt (by norm_num)

omit [DecidableEq V] in
lemma cold_degree (h : Fits G L B S r) (t : ℝ) (i : V) :
    ((cold G B t).degree i:ℝ) * (1-t) ≤ totalDeg G B i := by
  let H := cold G B t
  have hsub : H.neighborFinset i ⊆ G.neighborFinset i :=
    fun j hj => (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hj).1
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← nsmul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum (fun j hj => ((H.mem_neighborFinset i j).mp hj).2.le))
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sub_nonneg.mpr (h.high _)))

omit [DecidableEq V] in
lemma integral_slack (h : Fits G L B S r) (i : V) :
    S/2 < ((L i).card:ℝ) - (cold G B (coldLevel r)).degree i := by
  let k := ((cold G B (coldLevel r)).degree i:ℝ)
  have hr : 0 < 2*r := by linarith [h.unit]
  have hd : k*(2*r-1) ≤ 2*r * totalDeg G B i := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cold_degree h (coldLevel r) i) hr.le)
    change k * (2*r-1) = 2*r * (k*(1-1/(2*r)))
    have hh := zero_lt_one.trans_le h.unit
    field_simp
  have hu : 0 < 2*r-1 := by linarith [h.unit]
  apply lt_of_mul_lt_mul_left _ hu.le
  change (2*r-1)*(S/2) < (2*r-1) * (((L i).card:ℝ)-k)
  linarith only [hd,h.scale i,h.pos,mul_le_mul_of_nonneg_left (h.bound i) hu.le]

omit [DecidableEq V] in
lemma default_spare (h : Fits G L B S r) : Spare (cold G B (coldLevel r)) L := by
  intro i
  exact Nat.cast_lt (α := ℝ) |>.mp (sub_pos.mp ((half_pos h.pos).trans (integral_slack h i)))

omit [DecidableEq V] in
lemma no_tight (h : Fits G L B S r) (hs : 2 ≤ S) :
    ∀ i j, ¬ (exchanges G L B (coldLevel r)).Adj i j := by
  intro i j hij
  have he := integral_slack h i
  rw [show (L i).card = _ from hij.2.1,Nat.cast_add,Nat.cast_one] at he
  linarith

end Rising.Soft
end
end


/-! ## MinEdge -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

def edgeMinimum (H : SimpleGraph V) [DecidableRel H.Adj] (B : Sym2 V → ℝ) :=
  (insert (1:ℝ) (H.edgeFinset.image B)).min' (insert_nonempty _ _)

omit [DecidableEq V] in
lemma edgeMinimum_le (H : SimpleGraph V) [DecidableRel H.Adj] (B : Sym2 V → ℝ) :
    edgeMinimum H B ≤ 1 :=
  min'_le _ _ (mem_insert_self _ _)

omit [DecidableEq V] in
lemma edgeMinimum_bound (B : Sym2 V → ℝ) (he : H.Adj i j) : edgeMinimum H B ≤ B s(i,j) :=
  min'_le _ _ (mem_insert_of_mem
    (mem_image_of_mem B (SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr he))))

omit [DecidableEq V] in
lemma edgeMinimum_nn (H : SimpleGraph V) [DecidableRel H.Adj] (hb : ∀ e, 0 ≤ B e) :
    0 ≤ edgeMinimum H B := by
  apply le_min'
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact zero_le_one
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    exact hb e

omit [DecidableEq V] in
lemma edgeMinimum_empty (B : Sym2 V → ℝ) (he : ∀ i j, ¬ H.Adj i j) :
    edgeMinimum H B = 1 := by
  have hn : H.edgeFinset = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    induction e using Sym2.ind with
    | h i j => exact he i j (H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp h))
  simp [edgeMinimum,hn]

variable [Nonempty V]

/-- Optimal time with a temperature and list dependent exchange graph. -/
theorem unequal_temperatures (h : Fits G L B S r)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hq : Spare (cold G B t) L)
    (hη : 0 ≤ η) (hu : η ≤ 1) (hp : 0 < edgeMinimum (exchanges G L B t) B + η) :
    Fast G L B (pairKernel G L B t η)
      (pairTime h.unit t / (edgeMinimum (exchanges G L B t) B + η)) :=
  pair_mixing h ht (ht'.trans_lt (by norm_num)) hq hη hu (edgeMinimum_le _ _)
    (fun _ _ he => edgeMinimum_bound B he) hp

theorem default_pair (h : Fits G L B S r) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hp : 0 < edgeMinimum (exchanges G L B (coldLevel r)) B + η) :
    Fast G L B (pairKernel G L B (coldLevel r) η)
      (pairTime h.unit (coldLevel r) / (edgeMinimum (exchanges G L B (coldLevel r)) B + η)) :=
  unequal_temperatures h (cold_pos h.unit) (cold_half h.unit) (default_spare h) hη hu hp

theorem two_slack_proposals (h : Fits G L B S r) (hs : 2 ≤ S) :
    Fast G L B (proposalKernel G L B) (proposalTime h.unit (coldLevel r)) :=
  proposal_mixing h (cold_pos h.unit) (default_spare h) (no_tight h hs)

end Rising.Soft
end
end


/-! ## ConditionalFormula -/
section
open Potts
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

lemma mass_factor (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (hx : x ∈ pin L s σ) :
    mass G B x = (∏ e ∈ mono (inside G sᶜ) σ, B e) *
      ((∏ e ∈ mono (inside G s) x, B e) * ∏ i ∈ s, boundary G B s σ i (x i)) := by
  change (∏ e ∈ mono G x, B e) = _
  rw [product_split G B s,external_eq G hx]
  have he : (∏ i ∈ s, boundary G B s σ i (x i)) = ∏ i ∈ s, ∏ j ∈ crosses G s x i, B s(i,j) := by
    refine prod_congr rfl fun i hi => ?_
    rw [boundary,if_pos hi,score,crosses,prod_filter]
    refine prod_congr rfl fun j hj => ?_
    rw [edgeAt,(mem_filter.mp hx).2 j (mem_sdiff.mp hj).2]
  rw [he]
  ring


lemma mass_factor_single (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (hy : y ∈ pin L {i} x) :
    mass G B y = mass (inside G {i}ᶜ) B x * score B i (G.neighborFinset i) x (y i) := by
  have hh : G.neighborFinset i \ {i} = G.neighborFinset i := by
    ext j
    exact ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,fun hji =>
      ((G.mem_neighborFinset _ _).mp h).ne (mem_singleton.mp hji).symm⟩⟩
  rw [mass_factor G B hy, single_mono, prod_empty, one_mul, prod_singleton, boundary,
    if_pos (mem_singleton_self i), hh]
  rfl


lemma fiber_mass (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (hx : x ∈ space L) (i : V) :
    ∑ y ∈ pin L {i} x, mass G B y =
    mass (inside G {i}ᶜ) B x * norm G L B x i := by
  rw [change_sum hx,norm,mul_sum]
  exact sum_congr rfl fun a ha => by
    rw [mass_factor_single G B (change_mem (mem_singleton_self i) (own hx _) ha),update_self]

lemma accept_formula (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) (i : V) (y : V → ℕ) :
    proposal G L B (i,i) x * conditional G L B {i} x y =
      if y ∈ pin L {i} x then score B i (G.neighborFinset i) x (y i) / (L i).card else 0 := by
  have hx' := (mem_filter.mp hx).1
  have h₀ := (pin_mass_pos hb hx {i}).ne'
  rw [fiber_mass G B hx'] at h₀
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  have h₃ : ((L i).card:ℝ) ≠ 0 := by
    exact (Nat.cast_pos.mpr (card_pos.mpr ⟨x i,in_space.mp hx' i⟩)).ne'
  simp only [proposal,if_true,conditional,fiber_mass G B hx']
  split
  · rename_i hy
    rw [mass_factor_single G B hy]
    field_simp
  · exact mul_zero _

end Rising.Soft
end
end


/-! ## ProposalLaw -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}

def proposeAt (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (B : Sym2 V → ℝ) (i : V) (x y : V → ℕ) :=
  (∑ a ∈ L i, ((1-score B i (G.neighborFinset i) x a) * (if x = y then 1 else 0) +
    score B i (G.neighborFinset i) x a * (if update x i a = y then 1 else 0))) / (L i).card

lemma accept_sum (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (hx : x ∈ space L) (i : V) (y : V → ℕ) :
    (∑ a ∈ L i, score B i (G.neighborFinset i) x a * (if update x i a = y then 1 else 0)) =
    if y ∈ pin L {i} x then score B i (G.neighborFinset i) x (y i) else 0 := by
  have he := change_sum hx i (fun v =>
    score B i (G.neighborFinset i) x (v i) * (if v = y then 1 else 0))
  simp only [update_self,mul_ite,mul_one,mul_zero,sum_ite_eq'] at he
  simpa only [mul_ite,mul_one,mul_zero] using he.symm

lemma proposal_at (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) (i : V) (y : V → ℕ) :
    (1-proposal G L B (i,i) x) * (if x = y then 1 else 0) +
    proposal G L B (i,i) x * conditional G L B (block (i,i)) x y =
      proposeAt G L B i x y := by
  have hx' := (mem_filter.mp hx).1
  have h₃ : ((L i).card:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_pos.mpr ⟨x i,in_space.mp hx' i⟩)).ne'
  rw [show block (i,i) = ({i} : Finset V) by simp [block],accept_formula hb hx,
    proposeAt,sum_add_distrib,accept_sum G B hx',← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_one,add_div,ite_div,zero_div]
  refine congrArg (· + _) ?_
  rw [mul_div_right_comm,sub_div,div_self h₃]
  simp [proposal,norm]

theorem proposal_law (hb : ∀ e, 0 ≤ B e) (hx : x ∈ support G L B) (y : V → ℕ) :
    proposalKernel G L B x y = (∑ i, proposeAt G L B i x y) / Fintype.card V := by
  rw [proposalKernel,kernel,draw_rows]
  refine congrArg (· / (Fintype.card V:ℝ)) (sum_congr rfl fun i _ => ?_)
  simp only [chance,sub_zero,zero_div,ite_self,add_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq',if_pos (mem_univ _),proposal_at hb hx]

end Rising.Soft
end
end


/-! ## OnSupport -/
section
/-! # Entropy on fibres that lose states in the hard limit

All sums for the limiting law are restricted to the positive support.
A placeholder weight outside that support allows reuse of the positive
mass API without dividing by zero. -/
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

def supported (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (T : Finset (V → ℕ)) := T.filter (fun x => 0 < mass G B x)

def onSupport (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ) :
    Mass (V → ℕ) where
  w x := if 0 < mass G B x then mass G B x else 1
  pos x := by split <;> first | assumption | exact zero_lt_one

lemma onSupport_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hB : ∀ e, 0 < B e) :
    onSupport G B = law G hB := by
  rw [onSupport,law,Mass.mk.injEq]
  exact funext fun x => if_pos ((law G hB).pos x)

lemma supported_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ∀ e, 0 < B e) (T : Finset (V → ℕ)) : supported G B T = T :=
  filter_true_of_mem fun x _ => (law G hB).pos x

lemma support_sum (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e, 0 ≤ B e)
    (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) :
    ∑ x ∈ supported G B T, (onSupport G B).w x * f x =
    ∑ x ∈ T, mass G B x * f x := by
  rw [supported,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : 0 < mass G B x
  · rw [if_pos h,onSupport]; simp only [if_pos h]
  · rw [if_neg h,(mass_nn G hb x).antisymm' (not_lt.mp h),zero_mul]

lemma supported_Z (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e, 0 ≤ B e)
    (T : Finset (V → ℕ)) :
    Z (onSupport G B) (supported G B T) = ∑ x ∈ T, mass G B x := by
  simpa only [Z,mul_one] using support_sum G hb T (fun _ => 1)

lemma supported_E (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e, 0 ≤ B e)
    (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) :
    E (onSupport G B) (supported G B T) f =
      (∑ x ∈ T, mass G B x * f x) / ∑ x ∈ T, mass G B x := by
  rw [E,support_sum G hb,supported_Z G hb]

end Rising.Soft
end
end


/-! ## EntropyLimit -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

def total (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) :=
  cost (onSupport G B) (supported G B T) f

lemma Z_limit (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e, 0 ≤ B e)
    (T : Finset (V → ℕ)) :
    Tendsto (fun d => Z (onSupport G (liftB B d)) (supported G (liftB B d) T))
      (𝓝[>] (0:ℝ)) (𝓝 (Z (onSupport G B) (supported G B T))) := by
  have hz (d : ℝ) : ∀ e, 0 ≤ liftB B d e := fun e => (hb e).trans (le_max_left _ _)
  simp only [supported_Z G hb,supported_Z G (hz _)]
  exact tendsto_finsetSum T fun x _ => mass_limit G hb x

lemma mean_limit (hb : ∀ e, 0 ≤ B e) (hn : (supported G B T).Nonempty)
    (f : (V → ℕ) → ℝ) :
    Tendsto (fun d => E (onSupport G (liftB B d)) (supported G (liftB B d) T) f)
      (𝓝[>] (0:ℝ)) (𝓝 (E (onSupport G B) (supported G B T) f)) := by
  have hz (d : ℝ) : ∀ e, 0 ≤ liftB B d e := fun e => (hb e).trans (le_max_left _ _)
  have hp := Z_pos (onSupport G B) _ hn
  rw [supported_Z G hb] at hp
  simp only [supported_E G hb,supported_E G (hz _)]
  exact (tendsto_finsetSum T fun x _ => (mass_limit G hb x).mul_const (f x)).div
    (tendsto_finsetSum T fun x _ => mass_limit G hb x) hp.ne'

lemma total_zero_limit (hb : ∀ e, 0 ≤ B e) (he : supported G B T = ∅)
    (hf : ∀ x ∈ T, 0 ≤ f x) :
    Tendsto (fun d => total G (liftB B d) T f) (𝓝[>] (0:ℝ)) (𝓝 (total G B T f)) := by
  let g := fun x => smallDiff (f x) (E (onSupport G B) T f)
  have hz : ∑ x ∈ T, mass G B x * g x = 0 := by
    rw [← support_sum G hb,he,sum_empty]
  have hl := tendsto_finsetSum T fun x _ => (mass_limit G hb x).mul_const (g x)
  rw [hz] at hl
  have hz' : total G B T f = 0 := by simp only [total,he,cost,Z,sum_empty,zero_mul]
  rw [hz']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · exact Eventually.of_forall fun _ => cost_nonneg _ fun _ hx => hf _ (mem_filter.mp hx).1
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hp := lift_pos B (show 0 < d from hd)
  rw [total,onSupport_eq G hp,supported_eq G hp]
  exact use_mean (law G hp) hf (onSupport G B)

lemma total_limit (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e, 0 ≤ B e)
    (hf : ∀ x ∈ T, 0 ≤ f x) :
    Tendsto (fun d => total G (liftB B d) T f) (𝓝[>] (0:ℝ)) (𝓝 (total G B T f)) := by
  rcases (supported G B T).eq_empty_or_nonempty with h | h
  · exact total_zero_limit hb h hf
  exact (Z_limit G hb T).mul ((mean_limit hb h (fun x => phi (f x))).sub
    (Real.continuous_mul_log.continuousAt.tendsto.comp (mean_limit hb h f)))

end Rising.Soft
end
end


/-! ## FiberLimit -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

section
omit [DecidableEq V]
variable {Y : Type} [DecidableEq Y]

def conditionalCost (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (T : Finset (V → ℕ)) (tag : (V → ℕ) → Y) (f : (V → ℕ) → ℝ) :=
  localCost (onSupport G B) (supported G B T) tag f

lemma conditional_fibers (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Sym2 V → ℝ) (T : Finset (V → ℕ)) (tag : (V → ℕ) → Y)
    (f : (V → ℕ) → ℝ) :
    conditionalCost G B T tag f =
    ∑ b ∈ T.image tag, total G B (T.filter (fun x => tag x = b)) f := by
  rw [conditionalCost,localCost,Z_mul_E,
    ← sum_fiberwise_of_maps_to (s := supported G B T) (g := tag) (t := T.image tag)
      (fun x hx => mem_image_of_mem tag (mem_filter.mp hx).1)]
  refine sum_congr rfl fun b _ => ?_
  have he : supported G B (T.filter (fun x => tag x = b)) =
      (supported G B T).filter (fun x => tag x = b) := by
    ext x; simp only [supported,mem_filter]; tauto
  rw [total,he,cost,Z,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma conditional_cost_limit (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : ∀ e, 0 ≤ B e) (hf : ∀ x ∈ T, 0 ≤ f x) (tag : (V → ℕ) → Y) :
    Tendsto (fun d => conditionalCost G (liftB B d) T tag f) (𝓝[>] (0:ℝ))
      (𝓝 (conditionalCost G B T tag f)) := by
  simp only [conditional_fibers]
  exact tendsto_finsetSum _ fun _ _ => total_limit G hb (fun _ hx => hf _ (mem_filter.mp hx).1)

end

def paid (G : SimpleGraph V) [DecidableRel G.Adj] (B : Sym2 V → ℝ)
    (T : Finset (V → ℕ)) (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : Finset V) (f : (V → ℕ) → ℝ) :=
  ∑ i ∈ s, (conditionalCost G B T (outside {i}) f +
    ∑ j ∈ s.filter (H.Adj i), conditionalCost G B T (swapTag i j) f)

lemma paid_limit (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e, 0 ≤ B e)
    (hf : ∀ x ∈ T, 0 ≤ f x) (H : SimpleGraph V) [DecidableRel H.Adj] (s : Finset V) :
    Tendsto (fun d => paid G (liftB B d) T H s f) (𝓝[>] (0:ℝ)) (𝓝 (paid G B T H s f)) :=
  tendsto_finsetSum _ fun i _ => (conditional_cost_limit G hb hf (outside {i})).add
    (tendsto_finsetSum _ fun j _ => conditional_cost_limit G hb hf (swapTag i j))

end Rising.Soft
end
end


/-! ## PinnedExchange -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

lemma charge_sum (H : SimpleGraph V) [DecidableRel H.Adj] (μ : Mass (V → ℕ))
    (L : V → Finset ℕ) (s : Finset V) (σ : V → ℕ) (f : (V → ℕ) → ℝ) :
    localEnergy H μ L f s σ = Z μ (pin L s σ) * ∑ i ∈ s, E μ (pin L s σ) (charge s H μ L f i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  unfold charge
  rw [E_add,E_sum μ (pin L s σ) _ (fun j => order μ L f i j),mul_add,mul_sum]
  refine congrArg₂ (· + ·) (transfer μ _ _ (fun x hx => by
    rw [pin_fiber (singleton_subset_iff.mpr hi) hx]; rfl)) ?_
  exact sum_congr rfl fun j hj => transfer μ _ _ (fun x hx => by
    rw [order_pin hi (mem_filter.mp hj).1 hx]; rfl)

lemma positive_paid (h : Regular G L B S r) (ht : 0 < t)
    (hq : Spare (cold G B t) L) (htgt : Targets (cold G B t) H L)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (s : Finset V) (hσ : σ ∈ space L) :
    total G B (pin L s σ) f ≤ exchangeCost h.unit t * paid G B (pin L s σ) H s f := by
  have he := swap_entropy h ht hq htgt hf s hσ
  rw [Pays,← mul_sum] at he
  simp only [total,paid,conditionalCost,onSupport_eq G h.low,supported_eq G h.low]
  change cost (law G h.low) (pin L s σ) f ≤ exchangeCost h.unit t *
    localEnergy H (law G h.low) L f s σ
  rw [charge_sum,mul_left_comm,cost]
  exact mul_le_mul_of_nonneg_left he (Z_nn _ _)

theorem pinned_exchange (h : Fits G L B S r) (ht : 0 < t) (hq : Spare (cold G B t) L)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (s : Finset V) (hσ : σ ∈ space L) :
    total G B (pin L s σ) f ≤
      exchangeCost h.unit t * paid G B (pin L s σ) (exchanges G L B t) s f := by
  have hf' (x) (hx : x ∈ pin L s σ) := hf _ (mem_filter.mp hx).1
  apply le_of_tendsto_of_tendsto (total_limit G h.low hf')
    ((paid_limit G h.low hf' (exchanges G L B t) s).const_mul (exchangeCost h.unit t))
  have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have ht' : ∀ᶠ d : ℝ in 𝓝[>] 0, d < t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  filter_upwards [self_mem_nhdsWithin,h₁,ht'] with d hd hd1 hdt
  have he : Targets (cold G (liftB B d) t) (exchanges G L B t) L := by
    intro i j hij hi hj
    rw [← exchanges_lift G L B hdt]
    exact ⟨hij,hi,hj⟩
  exact positive_paid (lift_regular h hd hd1.le) ht (spare_eq (cold_lift G B hdt) hq)
    he hf s hσ

end Rising.Soft
end
end


/-! ## ExchangeTheorem -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

def expected (μ : Mass (V → ℕ)) (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ)
    {Y : Type} [DecidableEq Y] (tag : (V → ℕ) → Y) :=
  E μ T (fun x => ent μ (T.filter (fun y => tag y = tag x)) f)

/-- Entropy with exchanges for arbitrary lists and equality factors in [0,1].
The sum uses oriented edges, so each unordered pair occurs twice. Only
free endpoints are included. The pin may be any feasible boundary. -/
theorem entropy_with_exchanges (h : Fits G L B S r) (ht : 0 < t)
    (hq : Spare (cold G B t) L) (hf : ∀ x ∈ space L, 0 ≤ f x)
    (s : Finset V) (hσ : σ ∈ space L) (hn : (supported G B (pin L s σ)).Nonempty) :
    let μ := onSupport G B
    let T := supported G B (pin L s σ)
    let H := exchanges G L B t
    ent μ T f ≤ exchangeCost h.unit t *
      ∑ i ∈ s, (expected μ T f (outside {i}) +
        ∑ j ∈ s.filter (H.Adj i), expected μ T f (swapTag i j)) := by
  intro μ T H
  apply le_of_mul_le_mul_left _ (Z_pos μ T hn)
  rw [mul_left_comm,mul_sum]
  simp only [mul_add,mul_sum]
  have he := pinned_exchange h ht hq hf s hσ
  simp only [paid,conditionalCost,localCost,mul_add,mul_sum] at he
  exact he

theorem pinned_one_site (h : Fits G L B S r) (ht : 0 < t)
    (hq : Spare (cold G B t) L) (hem : ∀ i j, ¬ (exchanges G L B t).Adj i j)
    (hf : ∀ x ∈ space L, 0 ≤ f x) (s : Finset V) (hσ : σ ∈ space L)
    (hn : (supported G B (pin L s σ)).Nonempty) :
    let μ := onSupport G B
    let T := supported G B (pin L s σ)
    ent μ T f ≤ exchangeCost h.unit t * ∑ i ∈ s, expected μ T f (outside {i}) := by
  have he (i) : s.filter ((exchanges G L B t).Adj i) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj => hem i j (mem_filter.mp hj).2
  simpa only [he,sum_empty,add_zero] using entropy_with_exchanges h ht hq hf s hσ hn

end Rising.Soft
end
end


/-! ## SupportedAcceptance -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

lemma proposal_accepts_all (h : Fits G L B S r) :
    Accepts L (proposal G L B) r⁻¹ := by
  have hh := zero_lt_one.trans_le h.unit
  have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hu (e : V × V) (x) (hx : x ∈ space L) :
      ∀ᶠ d : ℝ in 𝓝[>] 0, r⁻¹ ≤ proposal G L (liftB B d) e x ∧
        proposal G L (liftB B d) e x ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,h₁] with d hd hd1
    have ha := proposal_accepts (lift_regular h hd hd1.le)
    exact ⟨ha.low _ _ hx,ha.high _ _ hx⟩
  refine ⟨inv_pos.mpr hh,inv_le_one_of_one_le₀ h.unit,fun e x hx =>
    ge_of_tendsto (proposal_limit G L h.low e x) ((hu e x hx).mono fun _ he => he.1),
    fun e x hx => le_of_tendsto (proposal_limit G L h.low e x) ((hu e x hx).mono fun _ he => he.2),?_⟩
  rintro ⟨i,j⟩ x _ y hy
  by_cases he : i = j
  · subst j
    simp only [block,insert_eq_of_mem (mem_singleton_self i)] at hy
    simp only [proposal,if_true,norm_const G B hy]
  · simp [proposal,he]

lemma accepted_balance (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Sym2 V → ℝ) (ha : Accepts L α κ)
    (hx : x ∈ space L) (hy : y ∈ space L) (e : V × V) :
    mass G B x * (α e x * conditional G L B (block e) x y) =
      mass G B y * (α e y * conditional G L B (block e) y x) := by
  have he : y ∈ pin L (block e) x ↔ x ∈ pin L (block e) y :=
    ⟨fun h => mem_filter.mpr ⟨hx,fun i hi => ((mem_filter.mp h).2 i hi).symm⟩,
     fun h => mem_filter.mpr ⟨hy,fun i hi => ((mem_filter.mp h).2 i hi).symm⟩⟩
  by_cases h : y ∈ pin L (block e) x
  · rw [conditional,if_pos h,conditional,if_pos (he.mp h),pin_swap h,ha.fixed e _ hx _ h]
    ring
  · rw [conditional,if_neg h,conditional,if_neg (mt he.mpr h)]
    simp

lemma supported_balance [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hb : ∀ e, 0 ≤ B e) (hη : 0 ≤ η) (hu : η ≤ 1) (ha : Accepts L α κ) :
    Slow.Balance (support G L B) (mass G B) (kernel G L B H η α) := by
  refine ⟨⟨fun x hx y _ => kernel_nn G H hb hη hu
    (fun e => ⟨ha.nn e (mem_filter.mp hx).1,ha.high e _ (mem_filter.mp hx).1⟩) L y,
    fun _ hx => kernel_row H η α hb hx⟩,fun _ hx => (mem_filter.mp hx).2,?_⟩
  intro x hx y hy
  by_cases he : x = y
  · rw [he]
  simp only [kernel,draw,if_neg he,if_neg (Ne.symm he),mul_zero,zero_add,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_left_comm,accepted_balance G B ha (mem_filter.mp hx).1 (mem_filter.mp hy).1 e,mul_left_comm]

end Rising.Soft
end
end


/-! ## ListStationary -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

structure Reversible (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (B : Sym2 V → ℝ) (P : (V → ℕ) → (V → ℕ) → ℝ) : Prop where
  nonempty : (support G L B).Nonempty
  detailed : Slow.Balance (support G L B) (mass G B) P
  sum : ∑ x ∈ support G L B, prob G L B x = 1
  stationary : ∀ y ∈ support G L B, ∑ x ∈ support G L B, prob G L B x * P x y = prob G L B y

lemma balanced_chain (h : Fits G L B S r) {P : (V → ℕ) → (V → ℕ) → ℝ}
    (hd : Slow.Balance (support G L B) (mass G B) P) :
    Reversible G L B P := by
  have hn := support_ne h (cold_pos h.unit) (default_spare h)
  refine ⟨hn,hd,?_,?_⟩
  · obtain ⟨x,hx⟩ := hn
    unfold prob
    rw [← sum_div,sum_subset (show support G L B ⊆ space L from filter_subset _ _)
      (fun y hy hz => mass_illegal h.low hy hz),div_self (total_mass_pos h.low hx).ne']
  · intro y hy
    rw [show prob G L B y = _ from (mul_one (prob G L B y)).symm,
        ← hd.row y hy,mul_sum]
    exact sum_congr rfl fun x hx => by
      rw [prob,prob,div_mul_eq_mul_div,div_mul_eq_mul_div,hd.symm x hx y hy]

variable [Nonempty V]

theorem pair_reversible (h : Fits G L B S r) (t : ℝ) (hη : 0 ≤ η) (hu : η ≤ 1) :
    Reversible G L B (pairKernel G L B t η) :=
  balanced_chain h (supported_balance _ h.low hη hu (heat_accepts _ h.unit))

theorem proposal_reversible (h : Fits G L B S r) :
    Reversible G L B (proposalKernel G L B) :=
  balanced_chain h (supported_balance _ h.low le_rfl zero_le_one (proposal_accepts_all h))

end Rising.Soft
end
end


/-! ## EdgePrice -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

lemma price_on_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : ∀ e, 0 ≤ B e) (h1 : ∀ e, B e ≤ 1)
    (hσ : σ ∈ space L) (hf : ∀ x ∈ pin L {i,j} σ, 0 ≤ f x) :
    let T := pin L {i,j} σ
    B s(i,j) * total G B T f ≤
      conditionalCost G B T (outside {i}) f + conditionalCost G B T (outside {j}) f := by
  intro T
  apply le_of_tendsto_of_tendsto ((lift_limit hb s(i,j)).mul (total_limit G hb hf))
    ((conditional_cost_limit G hb hf (outside {i})).add
      (conditional_cost_limit G hb hf (outside {j})))
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,he] with d hd hd1
  have hp := lift_pos B (show 0 < d from hd)
  simp only [total,conditionalCost,supported_eq G hp,onSupport_eq G hp]
  exact edge_cost G hp (fun e => max_le (h1 e) hd1.le) hσ hf

lemma conditional_slice {Y : Type} [DecidableEq Y] {tag : (V → ℕ) → Y}
    (μ : Mass (V → ℕ)) (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ)
    (hs : ∀ x y, tag x = tag y → outside a x = outside a y) :
    localCost μ T tag f =
      ∑ b ∈ T.image (outside a), localCost μ (T.filter fun x => outside a x = b) tag f := by
  rw [localCost,Z_mul_E,← sum_fiberwise_of_maps_to (g := outside a) (t := T.image (outside a))
    (fun x hx => mem_image_of_mem _ hx)]
  refine sum_congr rfl fun b _ => ?_
  rw [localCost,Z_mul_E]
  refine sum_congr rfl fun x hx => ?_
  have he : ((T.filter fun y => outside a y = b).filter fun y => tag y = tag x) =
      T.filter fun y => tag y = tag x := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,(hs y x h.2).trans (mem_filter.mp hx).2⟩,h.2⟩⟩
  rw [he]

omit [Fintype V] [DecidableEq V] in
lemma outside_mono (ha : a ⊆ s) (x y : V → ℕ) (he : outside a x = outside a y) :
    outside s x = outside s y := funext fun k => congrFun he ⟨k,fun h => k.2 (ha h)⟩

end Rising.Soft
end
end


/-! ## ExpectedEdge -/
section
open Filter Topology
open ColoringFiveQuarters (markovPow markovPow_succ_right)
open Rising.Low (block chance chance_nn draw draw_const draw_E draw_site draw_mono draw_rows
  draw_sub draw_smul weight_nn draw_phi compare_cost)
open Optimal (phi)
open Rising.Compare
open Optimal (smallDiff)
open Optimal.Split (outside)
open Finset Function Thermal
open Potts (mono)
noncomputable section
namespace Rising.Soft
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {B : Sym2 V → ℝ} {q m : ℕ}
  {s a b u : Finset V} {σ x y z : V → ℕ} {i j : V} {S D r η : ℝ}
  {f : (V → ℕ) → ℝ} {ν : Mass (V → ℕ)}
variable {C : Finset V → V → ℝ} {J : V → (V → ℕ) → ℝ} {μ : Mass (V → ℕ)}
  {K c t : ℝ}
variable {v : (V → ℕ) → ℝ}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {A b₀ β : ℝ} {Q : ℕ}
variable {e : V × V} {g : (V → ℕ) → ℝ} {α : V × V → (V → ℕ) → ℝ}
  {ρ : V × V → ℝ} {δ κ : ℝ}
variable {F : Finset V → (V → ℕ) → ℝ}
  {W : Finset V → (V → ℕ) → (V → ℕ) → ℝ}
  {p : ℝ}
variable {hB : ∀ e, 0 < B e} {k : ℕ}
variable {d : ℝ} {B' : Sym2 V → ℝ}
  {α' : ℝ → V × V → (V → ℕ) → ℝ}
variable {T : Finset (V → ℕ)}

lemma expected_edge (hb : ∀ e, 0 ≤ B e) (h1 : ∀ e, B e ≤ 1)
    (hi : i ∈ s) (hj : j ∈ s)
    (hf : ∀ x ∈ pin L s σ, 0 ≤ f x) (hn : (supported G B (pin L s σ)).Nonempty) :
    let T := supported G B (pin L s σ)
    let μ := onSupport G B
    expected μ T f (swapTag i j) ≤ expected μ T f (outside {i,j}) ∧
    B s(i,j) * expected μ T f (outside {i,j}) ≤
      expected μ T f (outside {i}) + expected μ T f (outside {j}) := by
  intro T μ
  have ha : ({i,j} : Finset V) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have hz := Z_pos μ T hn
  constructor
  · apply le_of_mul_le_mul_left _ hz
    exact local_refine (A := swapTag i j) (B := outside {i,j}) μ
      (T := T) (fun _ hx => hf _ (mem_filter.mp hx).1)
      (fun _ _ _ _ h => congrArg Prod.fst h)
  apply le_of_mul_le_mul_left _ hz
  rw [mul_left_comm,mul_add]
  change B s(i,j) * localCost μ T (outside {i,j}) f ≤
    localCost μ T (outside {i}) f + localCost μ T (outside {j}) f
  rw [local_sum,mul_sum,conditional_slice μ T f
      (outside_mono (show ({i}:Finset V) ⊆ {i,j} by simp)),
    conditional_slice μ T f (outside_mono (show ({j}:Finset V) ⊆ {i,j} by simp)),← sum_add_distrib]
  refine sum_le_sum fun b hb' => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
  have hx' := (mem_filter.mp hx).1
  have he : T.filter (fun y => outside {i,j} y = outside {i,j} x) =
      supported G B (pin L {i,j} x) := by
    rw [← pin_fiber ha hx']
    ext y
    simp only [T,supported,mem_filter]; tauto
  rw [he]
  exact price_on_two G hb h1 (mem_filter.mp hx').1
    (fun y hy => by rw [← pin_fiber ha hx'] at hy; exact hf _ (mem_filter.mp hy).1)

end Rising.Soft
end
end


/-! ## Words -/
section
/-! # Finite regular bipartite graphs with prescribed tree neighborhoods

Use permutations of bounded words. Each generator adds a letter or
removes its matching first letter. At the boundary unused points are
fixed. A parity bit makes the graph bipartite. -/
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {A : Type} [DecidableEq A] {w w' : List A}

def allowed (i : A) (w : List A) := w.head? ≠ some i

def bounded (A : Type) (m : ℕ) := {w : List A // w.length ≤ m}

instance [Fintype A] (m : ℕ) : Fintype (bounded A m) := (List.finite_length_le A m).fintype

instance (m : ℕ) : DecidableEq (bounded A m) :=
  inferInstanceAs (DecidableEq {w : List A // w.length ≤ m})

def root (A : Type) (m : ℕ) : bounded A m := ⟨[],Nat.zero_le _⟩

instance (m : ℕ) : Inhabited (bounded A m) := ⟨root A m⟩

instance (i : A) (w : List A) : Decidable (allowed i w) :=
  inferInstanceAs (Decidable (w.head? ≠ some i))

def toggle (m : ℕ) (i : A) (w : List A) : List A :=
  if allowed i w then
    if w.length < m then i :: w else w
  else if allowed i w.tail then w.tail else w

lemma toggle_prepend (i : A) (ha : allowed i w) (hm : w.length < m) :
    toggle m i w = i :: w := by simp [toggle,ha,hm]

lemma toggle_pop (m : ℕ) (i : A) (ha : allowed i w) :
    toggle m i (i :: w) = w := by
  have he : ¬ allowed i (i :: w) := by simp [allowed]
  simp [toggle,he,ha]

lemma toggle_length (i : A) (hm : w.length ≤ m) : (toggle m i w).length ≤ m := by
  unfold toggle
  split_ifs <;> simp_all only [List.length_cons,List.length_tail] <;> omega

lemma toggle_twice (i : A) (hm : w.length ≤ m) : toggle m i (toggle m i w) = w := by
  by_cases h : allowed i w
  · by_cases hk : w.length < m
    · rw [toggle_prepend i h hk,toggle_pop _ _ h]
    · simp only [show toggle m i w = w by simp [toggle,h,hk]]
  · cases w with
    | nil => simp [allowed] at h
    | cons j w =>
      have he : j = i := by simpa [allowed] using h
      subst j
      by_cases ha : allowed i w
      · rw [toggle_pop _ _ ha,toggle_prepend _ ha (by simp only [List.length_cons] at hm; omega)]
      · simp only [show toggle m i (i :: w) = i :: w by simp [toggle,h,ha]]

def letter (m : ℕ) (i : A) : Equiv.Perm (bounded A m) :=
  Involutive.toPerm (fun w => ⟨toggle m i w.val,toggle_length i w.property⟩)
    (fun w => Subtype.ext (toggle_twice i w.property))

end Rising.Sharp
end
end


/-! ## PermutationGraph -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {A : Type} [DecidableEq A] {w w' : List A}

abbrev Node (d m : ℕ) := Equiv.Perm (bounded (Fin d) m) × Bool

def step (v : Node d m) (i : Fin d) : Node d m := (letter m i * v.1, !v.2)

lemma step_twice (v : Node d m) (i : Fin d) : step (step v i) i = v := by
  apply Prod.ext
  · ext w
    exact Subtype.ext (toggle_twice i (v.1 w).property)
  · simp [step]

def graph (d m : ℕ) : SimpleGraph (Node d m) where
  Adj v w := ∃ i : Fin d, step v i = w
  symm := by
    constructor
    rintro v _ ⟨i,rfl⟩
    exact ⟨i,step_twice v i⟩
  loopless := by
    constructor
    rintro v ⟨i,h⟩
    have hh := congrArg Prod.snd h
    change (!v.2) = v.2 at hh
    cases v.2 <;> simp_all

instance (d m : ℕ) : DecidableRel (graph d m).Adj :=
  fun v w => inferInstanceAs (Decidable (∃ i : Fin d, step v i = w))

def label (v w : Node d m) : List (Fin d) :=
  (w.1 (v.1.symm (root (Fin d) m))).val

lemma label_base (v : Node d m) : label v v = [] := by
  unfold label
  rw [Equiv.apply_symm_apply]
  rfl

lemma label_step (v u : Node d m) (i : Fin d)
    (hi : allowed i (label v u)) (hm : (label v u).length < m) :
    label v (step u i) = i :: label v u :=
  toggle_prepend i hi hm

lemma step_inj (hm : 0 < m) (v : Node d m) : Injective (step v) := by
  have h (i : Fin d) : label v (step v i) = [i] := by
    rw [label_step,label_base]
    · simp [label_base,allowed]
    · simpa [label_base] using hm
  intro i j he
  exact (List.cons.inj ((h i).symm.trans ((congrArg (label v) he).trans (h j)))).1

lemma graph_degree (d : ℕ) (hm : 0 < m) (v : Node d m) : (graph d m).degree v = d := by
  have he : (graph d m).neighborFinset v = univ.image (step v) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset,mem_image]
    simp only [mem_univ,true_and]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,card_image_of_injective _ (step_inj hm v),
    card_univ,Fintype.card_fin]

def Sides (G : SimpleGraph V) (s : V → Bool) := ∀ i j, G.Adj i j → s j = !s i

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Sides.bipartite {p : V → Bool} (h : Sides G p) : G.IsBipartite := by
  apply SimpleGraph.IsBipartiteWith.isBipartite (s := {i | p i = true}) (t := {i | p i = false})
  constructor
  · rw [Set.disjoint_left]
    intro i hi hj
    exact (by decide : true ≠ false) ((show p i = true from hi).symm.trans hj)
  intro i j hij
  simp only [Set.mem_ofPred_eq,h i j hij]
  cases p i <;> simp

lemma graph_sides (d m : ℕ) : Sides (graph d m) Prod.snd := by
  rintro v _ ⟨i,rfl⟩
  rfl

end Rising.Sharp
end
end


/-! ## Cones -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}

def children (w : List (Fin d)) := univ.filter (fun i => allowed i w)

lemma children_root (d : ℕ) : (children ([] : List (Fin d))).card = d := by
  simp [children,allowed]

lemma children_card {w : List (Fin d)} (hw : w ≠ []) :
    (children w).card = d-1 := by
  cases w with
  | nil => contradiction
  | cons i w =>
    have he : children (i :: w) = univ.erase i := by
      ext j; simp [children,allowed,ne_comm]
    rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

def cone (v : Node d m) (w : List (Fin d)) (U : Finset (Node d m)) :=
  U.filter (fun u => w <:+ label v u)

lemma cone_base (v : Node d m) (U : Finset (Node d m)) : cone v [] U = U :=
  filter_true_of_mem fun _ _ => List.nil_suffix

lemma cone_member (v u : Node d m) {U : Finset (Node d m)} (hu : u ∈ U) :
    u ∈ cone v (label v u) U := mem_filter.mpr ⟨hu,List.suffix_refl _⟩

lemma cone_disjoint (v : Node d m) (w : List (Fin d)) (U : Finset (Node d m)) :
    (↑(children w) : Set (Fin d)).PairwiseDisjoint (fun i => cone v (i :: w) U) := by
  intro i _ j _ hij
  refine disjoint_left.mpr fun u hu hv => ?_
  have h₁ := (mem_filter.mp hu).2
  have h₂ := (mem_filter.mp hv).2
  have he : i :: w = j :: w :=
    (List.suffix_of_suffix_length_le h₁ h₂ le_rfl).eq_of_length rfl
  exact hij (List.cons.inj he).1

lemma cone_split (v u : Node d m) {U : Finset (Node d m)} (hu : u ∈ U) :
    let w := label v u
    1 + ∑ i ∈ children w, ((cone v (i :: w) U).card:ℝ) ≤ (cone v w U).card := by
  intro w
  let W := (children w).biUnion (fun i => cone v (i :: w) U)
  have hw : W ⊆ (cone v w U).erase u := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨hz,he⟩ := mem_filter.mp h
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hz,(List.suffix_cons i w).trans he⟩⟩
    intro h'
    subst z
    have hh : w.length+1 ≤ w.length := he.length_le
    omega
  have hc := card_le_card hw
  have hu' := card_erase_add_one (show u ∈ cone v w U from cone_member v u hu)
  have ht : 1 + W.card ≤ (cone v w U).card := by omega
  unfold W at ht
  rw [card_biUnion (cone_disjoint v w U)] at ht
  exact_mod_cast ht

end Rising.Sharp
end
end


/-! ## Orientation -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

def fav (p : V → Bool) (i : V) := (p i).toNat
def opp (p : V → Bool) (i : V) := (!p i).toNat

omit [Fintype V] [DecidableEq V] in
lemma colors (p : V → Bool) (i : V) : (fav p i = 0 ∧ opp p i = 1) ∨
    (fav p i = 1 ∧ opp p i = 0) := by
  unfold fav opp
  cases p i <;> simp

omit [Fintype V] [DecidableEq V] in
lemma fav_ne (p : V → Bool) (i : V) : fav p i ≠ opp p i := by
  rcases colors p i with h|h <;> omega

omit [Fintype V] [DecidableEq V] in
lemma fav_mem (hq : 2 ≤ q) (p : V → Bool) (i : V) : fav p i ∈ range q := by
  rw [mem_range]; rcases colors p i with h|h <;> omega

omit [Fintype V] [DecidableEq V] in
lemma opp_mem (hq : 2 ≤ q) (p : V → Bool) (i : V) : opp p i ∈ range q := by
  rw [mem_range]; rcases colors p i with h|h <;> omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma cross (h : Sides G p) (he : G.Adj i j) :
    fav p j = opp p i ∧ opp p j = fav p i := by simp [fav,opp,h i j he]

lemma favorite_legal (h : Sides G p) (hq : 2 ≤ q) :
    fav p ∈ Ω G (unifList q) := by
  refine (mem_Ω_iff ..).mpr ⟨fav_mem hq p,fun i j he => ?_⟩
  rw [(cross h he).1]
  exact fav_ne p i

lemma orientation (hp : Sides G p) (hx : x ∈ Ω G (unifList q))
    (hj : j ∈ kempeCluster G x i c) :
    (p j = p i ∧ x j = x i) ∨ (p j = !p i ∧ x j = c) := by
  have he := (SimpleGraph.reachable_iff_reflTransGen ..).mp
    ((mem_kempeCluster_iff ..).mp hj)
  clear hj
  induction he with
  | refl => exact Or.inl ⟨rfl,rfl⟩
  | @tail u v _ h ih =>
    have hn := ((mem_Ω_iff ..).mp hx).2 _ _ h.1
    rw [hp _ _ h.1]
    obtain ⟨ha,hb⟩|⟨ha,hb⟩ := ih
    · exact Or.inr ⟨by rw [ha],h.2.2.resolve_left (fun he => hn (hb.trans he.symm))⟩
    · exact Or.inl ⟨by simp [ha],h.2.2.resolve_right (fun he => hn (hb.trans he.symm))⟩

def pinned (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (p : V → Bool) (s : Finset V) :=
  (Ω G (unifList q)).filter fun x => ∀ i ∈ s, x i = fav p i

lemma pin_avoid (hp : Sides G p) (hx : x ∈ pinned G q p s) (hi : x i ≠ fav p i)
    (hj : j ∈ s) : j ∉ kempeCluster G x i (fav p i) := by
  intro h
  obtain ⟨hx,h'⟩ := mem_filter.mp hx
  have he := h' j hj
  rcases orientation hp hx h with ⟨ha,hb⟩|⟨ha,hb⟩
  · apply hi; rw [← hb,he,fav,ha]; rfl
  · apply fav_ne p i; rw [← hb,he,fav,ha]; rfl

end Rising.Sharp
end
end


/-! ## FavoritePins -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

def byColor (T : Finset (V → ℕ)) (i : V) (c : ℕ) := T.filter (fun x => x i = c)

lemma byColor_mono (hp : Sides G p) (hq : 2 ≤ q) (s : Finset V) (i : V) (c : ℕ) :
    (byColor (pinned G q p s) i c).card ≤
    (byColor (pinned G q p s) i (fav p i)).card := by
  by_cases h : c = fav p i
  · rw [h]
  refine card_le_card_of_injOn (fun x => kempeFlip G x i (fav p i)) ?_ ?_
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨kempeFlip_mem_Ω (mem_filter.mp hx).1 i (fav_mem hq p i),?_⟩,
      kempeFlip_self ..⟩
    intro j hj
    change kempeFlip G x i (fav p i) j = fav p j
    rw [kempeFlip,if_neg (pin_avoid hp hx (by rw [he]; exact h) hj)]
    exact (mem_filter.mp hx).2 _ hj
  · intro x hx y hy he
    have h₁ := kempeFlip_invol G x i (fav p i)
    have h₂ := kempeFlip_invol G y i (fav p i)
    rw [(mem_filter.mp hx).2] at h₁
    rw [(mem_filter.mp hy).2] at h₂
    exact h₁.symm.trans ((congrArg (fun z => kempeFlip G z i c) he).trans h₂)

lemma pin_more (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (p : V → Bool) (s : Finset V) (i : V) :
    pinned G q p (insert i s) = byColor (pinned G q p s) i (fav p i) := by
  ext x
  simp only [byColor,pinned,mem_filter,forall_mem_insert]
  tauto

lemma pin_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (p : V → Bool) (s : Finset V) (i : V) :
    pinned G q p (insert i s) ⊆ pinned G q p s := by
  rw [pin_more]
  exact filter_subset _ _

lemma pin_growth (hp : Sides G p) (hq : 2 ≤ q) (hi : i ∈ s) (had : G.Adj i j) :
    (pinned G q p s).card ≤ (q-1) * (pinned G q p (insert j s)).card := by
  let T := pinned G q p s
  let A := (range q).erase (fav p i)
  have hm (x) (hx : x ∈ T) : x j ∈ A := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hc,hg⟩ := (mem_Ω_iff ..).mp hx
    exact mem_erase.mpr ⟨fun h => hg i j had ((he i hi).trans h.symm),hc j⟩
  have he : ∑ c ∈ A, (byColor T j c).card = T.card := by
    rw [show ∑ c ∈ A, (byColor T j c).card = _ from
      sum_card_fiberwise_eq_card_filter T A (fun x => x j),filter_true_of_mem hm]
  have ha : A.card = q-1 := by rw [card_erase_of_mem (fav_mem hq _ _),card_range]
  rw [pin_more]
  calc
    _ = _ := he.symm
    _ ≤ ∑ _c ∈ A, (byColor T j (fav p j)).card :=
      sum_le_sum fun _ _ => byColor_mono hp hq s j _
    _ = _ := by rw [sum_const,ha,smul_eq_mul]

end Rising.Sharp
end
end


/-! ## ColorSymmetry -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

lemma byColor_sum (G : SimpleGraph V) [DecidableRel G.Adj] (i : V)
    (hc : c ∈ range q) (hc' : c' ∈ range q) (f : (V → ℕ) → ℝ) :
    ∑ x ∈ byColor (Ω G (unifList q)) i c, f (kempeFlip G x i c') =
    ∑ x ∈ byColor (Ω G (unifList q)) i c', f x := by
  refine sum_bij' (fun x _ => kempeFlip G x i c') (fun x _ => kempeFlip G x i c)
    (fun x hx => mem_filter.mpr ⟨kempeFlip_mem_Ω (mem_filter.mp hx).1 i hc',kempeFlip_self ..⟩)
    (fun x hx => mem_filter.mpr ⟨kempeFlip_mem_Ω (mem_filter.mp hx).1 i hc,kempeFlip_self ..⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simpa only [(mem_filter.mp hx).2] using kempeFlip_invol G x i c'
  · intro x hx
    simpa only [(mem_filter.mp hx).2] using kempeFlip_invol G x i c

lemma byColor_card (G : SimpleGraph V) [DecidableRel G.Adj] (i : V)
    (hc : c ∈ range q) :
    q * (byColor (Ω G (unifList q)) i c).card = (Ω G (unifList q)).card := by
  let T := Ω G (unifList q)
  have he (a) (ha : a ∈ range q) : (byColor T i c).card = (byColor T i a).card := by
    have h := byColor_sum G i hc ha (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj] at h
    exact h
  have ht (x) (hx : x ∈ T) : x i ∈ range q := ((mem_Ω_iff ..).mp hx).1 i
  calc
    _ = ∑ _a ∈ range q, (byColor T i c).card := by rw [sum_const,card_range,smul_eq_mul]
    _ = ∑ a ∈ range q, (byColor T i a).card := sum_congr rfl he
    _ = _ := by
      rw [show ∑ a ∈ range q, (byColor T i a).card = _ from
        sum_card_fiberwise_eq_card_filter T (range q) (fun x => x i),filter_true_of_mem ht]

lemma single_pin (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (p : V → Bool) (i : V) :
    pinned G q p {i} = byColor (Ω G (unifList q)) i (fav p i) := by
  ext x; simp [pinned,byColor]

lemma first_pin (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 2 ≤ q)
    (p : V → Bool) (i : V) :
    (q:ℝ) * (pinned G q p {i}).card = (Ω G (unifList q)).card := by
  rw [single_pin]
  exact_mod_cast byColor_card G i (fav_mem hq p i)

end Rising.Sharp
end
end


/-! ## Contrast -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

def sign (p : V → Bool) (i : V) (x : V → ℕ) : ℝ :=
  (if x i = fav p i then 1 else 0) - (if x i = opp p i then 1 else 0)

def signal (p : V → Bool) (x : V → ℕ) := ∑ i, sign p i x

omit [Fintype V] [DecidableEq V] in
lemma sign_bound (p : V → Bool) (i : V) (x : V → ℕ) : |sign p i x| ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma sign_fav (h : x i = fav p i) : sign p i x = 1 := by simp [sign,h,fav_ne]

omit [Fintype V] [DecidableEq V] in
lemma sign_opp (h : x i = opp p i) : sign p i x = -1 := by
  simp [sign,h,(fav_ne p i).symm]

omit [Fintype V] [DecidableEq V] in
lemma sign_off (p : V → Bool) (h : x i ≠ 0) (h' : x i ≠ 1) : sign p i x = 0 := by
  rcases colors p i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [sign,ha,hb,h,h']

omit [Fintype V] [DecidableEq V] in
lemma sign_sum (p : V → Bool) (i : V) (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) :
    (∑ x ∈ T, sign p i x * f x) =
      (∑ x ∈ byColor T i (fav p i), f x) - ∑ x ∈ byColor T i (opp p i), f x := by
  simp only [sign,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,byColor,sum_filter]

lemma sign_center (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 2 ≤ q)
    (p : V → Bool) (i : V) : ∑ x ∈ Ω G (unifList q), sign p i x = 0 := by
  have he := sign_sum p i (Ω G (unifList q)) (fun _ => 1)
  simp only [mul_one] at he
  rw [he,← byColor_sum G i (fav_mem hq p i) (opp_mem hq p i),sub_self]

lemma centered (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 2 ≤ q)
    (p : V → Bool) : ∑ x ∈ Ω G (unifList q), signal p x = 0 := by
  unfold signal
  rw [sum_comm]
  exact sum_eq_zero fun i _ => sign_center G hq p i

lemma aligned (hp : Sides G p) (hx : x ∈ Ω G (unifList q))
    (hi : x i = fav p i) (hj : j ∈ kempeCluster G x i (opp p i)) :
    x j = fav p j ∧ kempeFlip G x i (opp p i) j = opp p j := by
  rw [kempeFlip,if_pos hj]
  rcases orientation hp hx hj with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [if_pos hb,hb,hi]
    simp only [fav,opp,ha,and_self]
  · have hh : x j ≠ x i := by rw [hi,hb]; exact (fav_ne _ _).symm
    rw [if_neg hh,hb,hi]
    simp [fav,opp,ha]

end Rising.Sharp
end
end


/-! ## SignalVolume -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

abbrev active (G : SimpleGraph V) (p : V → Bool) (i : V) (x : V → ℕ) :=
  kempeCluster G x i (opp p i)

lemma signal_jump (hp : Sides G p) (hx : x ∈ Ω G (unifList q)) (hi : x i = fav p i) :
    signal p x - signal p (kempeFlip G x i (opp p i)) = 2 * (active G p i x).card := by
  let U := active G p i x
  have he (j : V) : sign p j x - sign p j (kempeFlip G x i (opp p i)) =
      if j ∈ U then 2 else 0 := by
    by_cases h : j ∈ U
    · obtain ⟨h₁,h₂⟩ := aligned hp hx hi h
      rw [if_pos h,sign_fav h₁,sign_opp h₂]; norm_num
    · change j ∉ kempeCluster G x i (opp p i) at h
      simp only [U,active,if_neg h,sign,kempeFlip,sub_self]
  rw [signal,signal,← sum_sub_distrib]
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

lemma signal_root (hp : Sides G p) (hq : 2 ≤ q) (i : V) :
    ∑ x ∈ Ω G (unifList q), sign p i x * signal p x =
      2 * ∑ x ∈ pinned G q p {i}, ((active G p i x).card:ℝ) := by
  rw [sign_sum,← byColor_sum G i (fav_mem hq p i) (opp_mem hq p i),
    ← sum_sub_distrib,single_pin,mul_sum]
  exact sum_congr rfl fun x hx =>
    signal_jump hp (mem_filter.mp hx).1 (mem_filter.mp hx).2

theorem variance_identity (hp : Sides G p) (hq : 2 ≤ q) :
    ∑ x ∈ Ω G (unifList q), (signal p x)^2 =
      2 * ∑ i, ∑ x ∈ pinned G q p {i}, ((active G p i x).card:ℝ) := by
  simp only [sq]
  calc
    _ = ∑ x ∈ Ω G (unifList q), ∑ i, sign p i x * signal p x :=
      sum_congr rfl fun x _ => sum_mul _ (fun i => sign p i x) _
    _ = _ := by rw [sum_comm,mul_sum]; exact sum_congr rfl fun i _ => signal_root hp hq i

def Reached (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (p : V → Bool)
    (v u : V) (s : Finset V) :=
  v ∈ s ∧ u ∈ s ∧ ∀ x ∈ pinned G q p s, u ∈ active G p v x

lemma extend_pin (h : Reached G q p v i s) (had : G.Adj i j) :
    Reached G q p v j (insert j s) := by
  refine ⟨mem_insert_of_mem h.1,mem_insert_self _ _,?_⟩
  intro x hx
  have hu := h.2.2 x (pin_subset _ _ _ _ _ hx)
  have hj := (mem_filter.mp hx).2 j (mem_insert_self _ _)
  have hv := (mem_filter.mp hx).2 v (mem_insert_of_mem h.1)
  by_contra hn
  have he := kempeCluster_boundary G x v (opp p v) hu hn had
  rw [hj,hv] at he
  rcases colors p j with h|h <;> rcases colors p v with h'|h' <;> omega

end Rising.Sharp
end
end


/-! ## BranchMass -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}
variable {v₀ v₁ : Node d m} {P : Finset (Node d m)}

def branchMass (q : ℕ) (v : Node d m) (w : List (Fin d)) (P : Finset (Node d m)) :=
  ∑ x ∈ pinned (graph d m) q Prod.snd P,
    ((cone v w (active (graph d m) Prod.snd v x)).card:ℝ)

def massAt (q : ℕ) (P : Finset (Node d m)) := ((pinned (graph d m) q Prod.snd P).card:ℝ)

lemma branch_split (h : Reached (graph d m) q Prod.snd v₀ v₁ P) :
    let w := label v₀ v₁
    massAt q P + ∑ i ∈ children w, branchMass q v₀ (i :: w) P ≤
      branchMass q v₀ w P := by
  intro w
  unfold massAt branchMass
  rw [sum_comm (s := children w),← Nat.smul_one_eq_cast,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun x hx => cone_split v₀ v₁ (h.2.2 x hx)

lemma branch_mono (q : ℕ) (v : Node d m) (w : List (Fin d)) (P : Finset (Node d m))
    (u : Node d m) : branchMass q v w (insert u P) ≤ branchMass q v w P :=
  sum_le_sum_of_subset_of_nonneg (pin_subset _ _ _ _ _) (fun _ _ _ => Nat.cast_nonneg _)

lemma mass_step (hq : 2 ≤ q) (h : Reached (graph d m) q Prod.snd v₀ v₁ P)
    (i : Fin d) :
    massAt q P / ((q:ℝ)-1) ≤ massAt q (insert (step v₁ i) P) := by
  have hg : (graph d m).Adj v₁ (step v₁ i) := ⟨i,rfl⟩
  have hh := pin_growth (graph_sides _ _) hq h.2.1 hg
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀' (by linarith : 0 < (q:ℝ)-1)]
  unfold massAt
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ q)]
  exact_mod_cast hh

lemma branch_start (h : Reached (graph d m) q Prod.snd v₀ v₁ P) :
    massAt q P ≤ branchMass q v₀ (label v₀ v₁) P :=
  le_trans (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)) (branch_split h)

end Rising.Sharp
end
end


/-! ## BranchGrowth -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}
variable {v₀ v₁ : Node d m} {P : Finset (Node d m)}

def factor (d q : ℕ) : ℝ := ((d-1:ℕ):ℝ) / ((q:ℝ)-1)

def geometric (d q k : ℕ) : ℝ := ∑ j ∈ range k, factor d q ^ j

def treeMass (d q k : ℕ) : ℝ := 1 + d / ((q:ℝ)-1) * geometric d q k

lemma geo_succ (d q k : ℕ) :
    geometric d q (k+1) = 1 + factor d q * geometric d q k := by
  unfold geometric
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [pow_succ',pow_zero]

lemma geo_nn (hq : 2 ≤ q) (d k : ℕ) : 0 ≤ geometric d q k := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  exact sum_nonneg fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) _

lemma branch_growth (hq : 2 ≤ q) (h : Reached (graph d m) q Prod.snd v₀ v₁ P)
    (hk : (label v₀ v₁).length + k ≤ m) :
    let w := label v₀ v₁
    (1 + (children w).card / ((q:ℝ)-1) * geometric d q k) * massAt q P ≤
      branchMass q v₀ w P := by
  induction k generalizing v₁ P with
  | zero =>
    simpa only [geometric,range_zero,sum_empty,mul_zero,add_zero,one_mul] using branch_start h
  | succ k ih =>
    intro w
    have h₁ (i) (hi : i ∈ children w) :
        geometric d q (k+1) * (massAt q P / ((q:ℝ)-1)) ≤ branchMass q v₀ (i :: w) P := by
      let u := step v₁ i
      have ha : (graph d m).Adj v₁ u := ⟨i,rfl⟩
      have he : label v₀ u = i :: w :=
        label_step v₀ v₁ i (mem_filter.mp hi).2 (by omega)
      have hu : (label v₀ u).length + k ≤ m := by
        rw [he,List.length_cons]
        change (label v₀ v₁).length + 1 + k ≤ m
        omega
      have ht := ih (extend_pin h ha) hu
      dsimp only at ht
      rw [he,children_card (List.cons_ne_nil _ _)] at ht
      rw [geo_succ]
      refine le_trans ?_ (ht.trans (branch_mono _ _ _ _ _))
      exact mul_le_mul_of_nonneg_left (mass_step hq h i) (by rw [← geo_succ]; exact geo_nn hq _ _)
    refine le_trans ?_ ((add_le_add le_rfl (sum_le_sum h₁)).trans (branch_split h))
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

lemma tree_mass (hq : 2 ≤ q) (v : Node d m) :
    treeMass d q m * massAt q {v} ≤
      ∑ x ∈ pinned (graph d m) q Prod.snd {v}, ((active (graph d m) Prod.snd v x).card:ℝ) := by
  have h : Reached (graph d m) q Prod.snd v v {v} :=
    ⟨mem_singleton_self _,mem_singleton_self _,fun x _ => self_mem_kempeCluster ..⟩
  simpa only [treeMass,label_base,children_root,branchMass,cone_base] using
    branch_growth (k := m) hq h (by simp [label_base])

end Rising.Sharp
end
end


/-! ## SharpWitness -/
section
open Filter Topology
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}
variable {v₀ v₁ : Node d m} {P : Finset (Node d m)}

def surplus (d q : ℕ) : ℝ := q / ((q:ℝ)-d)

lemma surplus_pos (hd : d < q) : 0 < surplus d q := by
  have h : (d:ℝ) < q := by exact_mod_cast hd
  exact div_pos ((Nat.cast_nonneg _).trans_lt h) (sub_pos.mpr h)

lemma tree_mass_limit (hd : 2 ≤ d) (hq : d < q) :
    Tendsto (treeMass d q) atTop (𝓝 (surplus d q)) := by
  have hq' : (d:ℝ) < q := by exact_mod_cast hq
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : 0 < (q:ℝ)-1 := by linarith
  have hs : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  have hp : 0 ≤ factor d q := div_nonneg (Nat.cast_nonneg _) h₀.le
  have hu : factor d q < 1 := (div_lt_one h₀).mpr (by rw [hs]; linarith)
  have he : 1 + (d:ℝ) / ((q:ℝ)-1) * (1-factor d q)⁻¹ = surplus d q := by
    have hh : 0 < (q:ℝ)-d := sub_pos.mpr hq'
    rw [factor,hs,show 1-((d:ℝ)-1)/(q-1) = ((q:ℝ)-d)/(q-1) by field_simp; ring,surplus]
    field_simp
    ring
  rw [← he]
  exact tendsto_const_nhds.add (((hasSum_geometric_of_lt_one hp hu).tendsto_sum_nat).const_mul _)

def Witness (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Bool) (q : ℕ) (R : ℝ) :=
  2 * R * (Fintype.card V:ℝ) * (Ω G (unifList q)).card ≤
    q * ∑ x ∈ Ω G (unifList q), (signal p x)^2

lemma ball_witness (d m : ℕ) (hq : 2 ≤ q) :
    Witness (graph d m) Prod.snd q (treeMass d q m) := by
  let G := graph d m
  let T := Ω G (unifList q)
  have h (i : Node d m) : treeMass d q m * (T.card:ℝ) ≤
      q * ∑ x ∈ pinned G q Prod.snd {i}, ((active G Prod.snd i x).card:ℝ) := by
    have he : (T.card:ℝ) = q * massAt q {i} := (first_pin G hq Prod.snd i).symm
    rw [he,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tree_mass hq i) (Nat.cast_nonneg _)
  unfold Witness
  rw [variance_identity (graph_sides _ _) hq]
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hs
  change 2 * treeMass d q m * (Fintype.card (Node d m):ℝ) * T.card ≤ _
  rw [mul_left_comm (q:ℝ),mul_assoc 2,mul_assoc 2,mul_comm (treeMass d q m) _,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

end Rising.Sharp
end
end


/-! ## SignalTest -/
section
open Filter Topology
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

lemma Witness.mono {R' : ℝ} (h : Witness G p q R) (hl : R' ≤ R) : Witness G p q R' := by
  unfold Witness at *
  exact le_trans (by gcongr) h

lemma arbitrarily_close (hd : 2 ≤ d) (hq : d < q) (hR : R < surplus d q) :
    ∃ m, 0 < m ∧ Witness (graph d m) Prod.snd q R := by
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop 0).and
    ((tree_mass_limit hd hq).eventually (lt_mem_nhds hR))).exists
  exact ⟨m, hm, (ball_witness d m (by omega : 2 ≤ q)).mono h.le⟩

def special (c : ℕ) : ℝ := (if c = 0 then 1 else 0) + (if c = 1 then 1 else 0)

lemma special_nonneg (c : ℕ) : 0 ≤ special c := by unfold special; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma sign_squared (p : V → Bool) (i : V) (x : V → ℕ) :
    (sign p i x)^2 = special (x i) := by
  rcases colors p i with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    simp only [sign,ha,hb,special] <;> split_ifs <;> first | norm_num1; done | omega

lemma color_mass (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 2 ≤ q) (i : V) :
    (q:ℝ) * ∑ x ∈ Ω G (unifList q), special (x i) = 2 * (Ω G (unifList q)).card := by
  let T := Ω G (unifList q)
  have e (c : ℕ) (hc : c < q) :
      (q:ℝ) * (∑ x ∈ T, if x i = c then (1:ℝ) else 0) = T.card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast byColor_card G i (mem_range.mpr hc)
  unfold special
  rw [sum_add_distrib,mul_add,e 0 (by omega),e 1 (by omega),two_mul]

omit [Fintype V] [DecidableEq V] in
lemma variance_formula (T : Finset (V → ℕ)) (f : (V → ℕ) → ℝ) :
    finVar T f = (∑ x ∈ T, (f x - finE T f)^2)/(T.card:ℝ) := by
  simp only [finVar,finNormSq,finInner,sq,finE]

lemma sign_variance (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 2 ≤ q)
    (p : V → Bool) (i : V) :
    finVar (Ω G (unifList q)) (sign p i) =
      (∑ x ∈ Ω G (unifList q), special (x i)) / (Ω G (unifList q)).card := by
  simp only [variance_formula,finE,sign_center G hq,zero_div,sub_zero,sign_squared]

end Rising.Sharp
end
end


/-! ## VarianceUpper -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

def VarianceBound (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (R : ℝ) :=
  ∀ u : V → ℕ → ℝ, finVar (Ω G (unifList q)) (fun x => ∑ i, u i (x i)) ≤
    R * ∑ i, finVar (Ω G (unifList q)) (fun x => u i (x i))

lemma centered_upper (hq : d < q) (hd : ∀ i, G.degree i = d)
    (hT : (Ω G (unifList q)).Nonempty) (u : V → ℕ → ℝ)
    (hu : ∀ i, (∑ x ∈ Ω G (unifList q), u i (x i)) = 0) :
    (∑ x ∈ Ω G (unifList q), (∑ i, u i (x i))^2) ≤
      surplus d q * ∑ i, ∑ x ∈ Ω G (unifList q), (u i (x i))^2 := by
  have hq' : (d:ℝ) < q := by exact_mod_cast hq
  have h₀ := (Nat.cast_nonneg _).trans_lt hq'
  let ρ := ((q:ℝ)-d)/q
  have hr : 0 < ρ := div_pos (sub_pos.mpr hq') h₀
  have h := Optimal.Field.listFieldSI (q := q) (h := fun _ _ => 1) (ρ := fun _ => ρ)
    (u := u) (fun _ => Subset.rfl) hT (fun _ _ _ => ⟨one_pos,le_rfl⟩) (fun i => by
      refine ⟨hr,?_⟩
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one,hd]
      exact (div_mul_cancel₀ _ h₀.ne').le)
  have hs : (∑ x ∈ Ω G (unifList q), ∑ i, u i (x i)) = 0 := by
    rw [sum_comm]; simp only [hu,sum_const_zero]
  have he (z : ℝ) : z / ρ = surplus d q * z := by
    rw [div_eq_mul_inv,show ρ⁻¹ = surplus d q from inv_div ..,mul_comm]
  unfold unifList at hs
  simp only [Optimal.wt,prod_const_one,one_mul,sum_const,nsmul_eq_mul,mul_one,
    he,← mul_sum] at h
  rw [hs,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  have hp : 0 < ((Ω G (unifList q)).card:ℝ) := by exact_mod_cast card_pos.mpr hT
  rw [sum_comm (s := univ)]
  exact le_of_mul_le_mul_right h hp

theorem variance_upper (hq : d < q) (hd : ∀ i, G.degree i = d)
    (hT : (Ω G (unifList q)).Nonempty) : VarianceBound G q (surplus d q) := by
  intro u
  let T := Ω G (unifList q)
  let a (i : V) := finE T (fun x => u i (x i))
  let g (i : V) (c : ℕ) := u i c - a i
  have hp : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  have hu (i) : (∑ x ∈ T, g i (x i)) = 0 := by
    simp only [g,a,finE,sum_sub_distrib,sum_const,nsmul_eq_mul,
      mul_div_cancel₀ _ hp.ne',sub_self]
  have he : finE T (fun x => ∑ i, u i (x i)) = ∑ i, a i := finE_sum T univ _
  change finVar T _ ≤ _ * ∑ i, finVar T _
  simp only [variance_formula, he, ← sum_sub_distrib, ← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (centered_upper hq hd hT g hu) hp.le

end Rising.Sharp
end
end


/-! ## SharpVariance -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

lemma Witness.test [Nonempty V] {R' : ℝ} (hw : Witness G p q R) (hp : Sides G p)
    (hq : 2 ≤ q) (h : VarianceBound G q R') : R ≤ R' := by
  let T := Ω G (unifList q)
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by unfold N; positivity
  have hT : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,favorite_legal hp hq⟩
  have hv : finVar T (signal p) ≤ R' * ∑ i, finVar T (sign p i) :=
    h (fun i c => (if c = fav p i then 1 else 0) - (if c = opp p i then 1 else 0))
  simp only [T,variance_formula,finE,centered G hq,sign_center G hq,
    zero_div,sub_zero,sign_squared,← sum_div,← mul_div_assoc] at hv
  have hh := (div_le_div_iff_of_pos_right hT).mp hv
  have hq' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  rw [mul_left_comm (q:ℝ) R',mul_sum (s := univ) (a := (q:ℝ))] at hq'
  simp only [color_mass G hq,sum_const,card_univ,nsmul_eq_mul] at hq'
  have hf : 2 * R * N * T.card ≤ R' * (N * (2 * T.card)) := hw.trans hq'
  apply le_of_mul_le_mul_right _ (show 0 < 2*N*T.card by positivity)
  linarith only [hf]

/-- The exact uniform variance constant, with both directions quantified over finite graphs. -/
theorem sharp_variance (hd : 2 ≤ d) (hq : d < q) (R : ℝ) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → (∀ i, G.degree i = d) → VarianceBound G q R) ↔ surplus d q ≤ R := by
  constructor
  · intro h
    by_contra! hr
    obtain ⟨y,h₁,h₂⟩ := exists_between hr
    obtain ⟨m,hm,hw⟩ := arbitrarily_close hd hq h₂
    have hp := graph_sides d m
    exact h₁.not_ge (hw.test hp (by omega) (h _ _ hp.bipartite (graph_degree d hm)))
  · intro h V _ _ G _ _ hdeg u
    by_cases ht : (Ω G (unifList q)).Nonempty
    · apply (variance_upper hq hdeg ht u).trans
      refine mul_le_mul_of_nonneg_right h (sum_nonneg fun i _ => ?_)
      rw [variance_formula]
      positivity
    · simp [not_nonempty_iff_eq_empty.mp ht,variance_formula]

end Rising.Sharp
end
end


/-! ## SignalCost -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

open Slow
variable {X : Type} {U : Finset X} {K : X → X → ℝ} {f : X → ℝ} {a : ℝ}

def cost (U : Finset X) (K : X → X → ℝ) (f : X → ℝ) :=
  ∑ x ∈ U, ∑ y ∈ U, K x y * (f x - f y)^2

lemma balance (h : Rev U K) : Balance U (fun _ => 1) K :=
  ⟨⟨h.nonneg,h.row⟩,fun _ _ => zero_lt_one,fun x hx y hy => by simpa using h.symm x hx y hy⟩

lemma cost_identity (h : Rev U K) (f : X → ℝ) :
    cost U K f = 2 * ((∑ x ∈ U, (f x)^2) - dot U (fun _ => 1) f (markovApply U K f)) := by
  have he : (∑ x ∈ U, ∑ y ∈ U, K x y * (f y)^2) = ∑ x ∈ U, (f x)^2 := by
    simpa only [total,one_mul,markovApply] using
      remains (balance h) (fun x => (f x)^2)
  have hd (x) (hx : x ∈ U) :
      (∑ y ∈ U, K x y * (f x-f y)^2) =
        (f x)^2 + (∑ y ∈ U, K x y * (f y)^2) - 2 * (f x * markovApply U K f x) := by
    conv_rhs => lhs; lhs; rw [← one_mul ((f x)^2),← h.row x hx,sum_mul]
    rw [markovApply,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [cost,sum_congr rfl hd,sum_sub_distrib,sum_add_distrib,he,← mul_sum]
  simp only [dot,total,one_mul]
  ring

lemma mode_of_cost (h : Rev U K) (hz : ∑ x ∈ U, f x = 0)
    (hn : ∃ x ∈ U, f x ≠ 0) (hc : cost U K f ≤ 2*a * ∑ x ∈ U, (f x)^2) :
    ∃ r : ℝ, 1-r ≤ a ∧ |r| ≤ 1 ∧ ∃ g : X → ℝ, Mode U K r g := by
  have hb := balance h
  have ht : total U (fun _ => 1) f = 0 := by simpa [total] using hz
  obtain ⟨u,hu,_⟩ := Slow.normalize ht hn
  obtain ⟨g,hg,hm⟩ := maximize hb hu
  have he := eigeneq hb hg hm
  refine ⟨_,?_,norm_eigen hb.toLaw hg he,g,he,fun x _ => hg.1 x,spread hb hg⟩
  have hm' := extreme hb hm ht
  rw [dot_residual,sub_nonpos] at hm'
  rw [cost_identity h f] at hc
  have hh : dot U (fun _ => 1) f f = ∑ x ∈ U, (f x)^2 := by simp [dot,total,sq]
  apply le_of_mul_le_mul_right _ (dot_positive hb hn)
  rw [hh] at hm' ⊢
  linarith only [hm',hc]

end Rising.Sharp
end
end


/-! ## SignalMode -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

open Slow
variable {K : (V → ℕ) → (V → ℕ) → ℝ} {C : ℝ}

def Limited (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (p : V → Bool)
    (K : (V → ℕ) → (V → ℕ) → ℝ) (C : ℝ) :=
  (q:ℝ) * cost (Ω G (unifList q)) K (signal p) ≤ 4*C * (Ω G (unifList q)).card

lemma signal_mode [Nonempty V] (hp : Sides G p) (hq : 2 ≤ q)
    (h : Rev (Ω G (unifList q)) K) (hw : Witness G p q R) (hR : 0 < R)
    (hc : Limited G q p K C) (hC : 0 < C) :
    ∃ r : ℝ, 1-r ≤ (C/R) / Fintype.card V ∧ |r| ≤ 1 ∧
      ∃ g, Mode (Ω G (unifList q)) K r g := by
  have he : signal p (fav p) = (Fintype.card V:ℝ) := by
    simp [signal,sign,fav_ne]
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  refine mode_of_cost h (centered G hq p) ⟨_,favorite_legal hp hq,he.trans_ne hn.ne'⟩ ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by positivity)
  apply le_trans hc
  calc
    _ = 2 * (C/R / Fintype.card V) *
        (2 * R * (Fintype.card V:ℝ) * (Ω G (unifList q)).card) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_left_comm (q:ℝ)]
      exact mul_le_mul_of_nonneg_left hw (by positivity)

end Rising.Sharp
end
end


/-! ## SharpClock -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

open Slow
variable {K : (V → ℕ) → (V → ℕ) → ℝ} {C δ : ℝ} {t : ℕ}

def Needs {X : Type} [DecidableEq X] (U : Finset X) (P : X → X → ℝ) (n : ℕ) (a : ℝ) :=
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1/4 → ∀ t : ℕ,
    (∀ x ∈ U, tvDist U (markovPow U P t x) ≤ δ) → a * n * Real.log (n/δ) ≤ t

lemma clock [Nonempty V] {X : Type} [DecidableEq X] {U : Finset X} {P : X → X → ℝ}
    {v : Fin m → X → (V → ℕ)}
    (hp : Sides G p) (hq : 2 ≤ q) (h : Rev (Ω G (unifList q)) K)
    (hw : Witness G p q R) (hR : 0 < R) (hc : Limited G q p K C) (hC : 0 < C)
    (hP : Rev U P) (hv : Factors U P (Ω G (unifList q)) K (1/(m:ℝ)) v)
    (hm : 256 * Fintype.card V ≤ m) :
    Needs U P (m * Fintype.card V) (R/(10*C)) := by
  have hN := (Fintype.card_pos (α := V))
  have hm' : 0 < m := by omega
  have hm4 : 4 ≤ (m:ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
  have hm0 : 0 < (m:ℝ) := by positivity
  obtain ⟨r,hr,hr',g,hg⟩ := signal_mode hp hq h hw hR hc hC
  have h₁ : 1/2 ≤ 1 - 1/(m:ℝ)*(1-r) := by
    have hh : 1/(m:ℝ)*(1-r) ≤ 1/2 := by
      rw [one_div,inv_mul_eq_div,div_le_iff₀ hm0]
      linarith [(abs_le.mp hr').1]
    linarith
  have h₂ : 1/(m:ℝ)*(1-r) ≤ (C/R) / ((m * Fintype.card V : ℕ):ℝ) := by
    rw [Nat.cast_mul,mul_comm (m:ℝ),div_mul_eq_div_div,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hr hm0.le
  have h₃ : 256 * (((m * Fintype.card V : ℕ)):ℝ) ≤ (m:ℝ)^2 := by
    rw [Nat.cast_mul,mul_left_comm,sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hm0.le
  intro δ hd hu t ht
  have hh := obstruction (t := t) (balance hP).toLaw hv hg h₁ (by positivity) h₂
    (by positivity) hm' h₃ hd hu (fun _ => 1/(U.card:ℝ)) ht
  exact le_trans (le_of_eq (by field_simp)) hh

end Rising.Sharp
end
end


/-! ## LimitedMove -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

open Serial
variable {w : Finset V → ℝ}

structure Cap (w : Finset V → ℝ) (l : ℕ) : Prop where
  bounds : ∀ U, 0 ≤ w U ∧ w U ≤ 1
  size : ∀ U, l < U.card → w U = 0

theorem Cap.reversible [Nonempty V] (hw : Cap w l) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hq : 0 < q) :
    Rev (Ω G (unifList q)) (kernel G (unifList q) q w) := by
  have hn (x y : V → ℕ) (i : V) (c : ℕ) : 0 ≤ trial G (unifList q) w x i c y := by
    have hc : (1:ℝ) ≤ (kempeCluster G x i c).card := by
      exact_mod_cast (show 1 ≤ (kempeCluster G x i c).card from kempeCluster_card_pos ..)
    have ha : 0 ≤ accept G (unifList q) w x i c ∧ accept G (unifList q) w x i c ≤ 1 := by
      unfold accept
      split
      · exact ⟨div_nonneg (hw.bounds _).1 (by positivity),
          (div_le_one (by positivity)).mpr ((hw.bounds _).2.trans hc)⟩
      · norm_num
    unfold trial
    split_ifs <;> linarith
  refine ⟨fun x _ y _ => div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hn _ _ _ _) (by positivity), ?_,
    fun _ hx _ hy => symmetric (fun _ => Subset.rfl) hx hy w⟩
  intro x hx
  unfold kernel
  rw [← sum_div,sum_comm]
  simp_rw [sum_comm (s := Ω G (unifList q)) (t := range q),trial_row hx]
  simp [Fintype.card_pos.ne',hq.ne']

omit [DecidableRel G.Adj] in
lemma flip_delta (G : SimpleGraph V) (p : V → Bool) (x : V → ℕ) (i : V) (c : ℕ) :
    |signal p x - signal p (kempeFlip G x i c)| ≤ 2 * (kempeCluster G x i c).card := by
  let f (j : V) := sign p j x - sign p j (kempeFlip G x i c)
  let S := kempeCluster G x i c
  rw [signal,signal,← sum_sub_distrib]
  have he : ∑ j, f j = ∑ j ∈ S, f j := by
    refine (sum_subset (subset_univ S) (fun j _ hj => ?_)).symm
    simp [f,sign,kempeFlip,show j ∉ kempeCluster G x i c from hj]
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  have hh (j : V) (_ : j ∈ S) : |f j| ≤ 2 :=
    (abs_sub ..).trans ((add_le_add (sign_bound ..) (sign_bound ..)).trans (by norm_num))
  exact (sum_le_sum hh).trans_eq (by simp [S,mul_comm])

omit [DecidableRel G.Adj] in
lemma flip_off (G : SimpleGraph V) (p : V → Bool)
    (ha : x i ≠ 0) (hb : x i ≠ 1) (hc : c ≠ 0) (hd : c ≠ 1) :
    signal p x = signal p (kempeFlip G x i c) := by
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ kempeCluster G x i c
  · have e := kempeCluster_color G x i c hj
    rw [sign_off p (by omega : x j ≠ 0) (by omega)]
    symm
    apply sign_off <;> simp only [kempeFlip,if_pos hj] <;> split <;> assumption
  · simp [sign,kempeFlip,hj]

end Rising.Sharp
end
end


/-! ## FlipCost -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

open Serial
variable {w : Finset V → ℝ}

lemma special_one (c : ℕ) (hc : c = 0 ∨ c = 1) : special c = 1 := by
  rcases hc with h|h <;> simp [special,h]

lemma special_range (hq : 2 ≤ q) : (∑ c ∈ range q, special c) = 2 := by
  simp only [special,sum_add_distrib,sum_ite_eq',if_pos (show 0 ∈ range q from
    mem_range.mpr (by omega)),if_pos (show 1 ∈ range q from mem_range.mpr (by omega))]
  norm_num

lemma cap_charge {m l : ℕ} {b f t : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hc : l < m → b = 0)
    (hm : 0 < m) (hf : |f| ≤ 2 * (m:ℝ)) (ht : 0 ≤ t) (ha : 1 ≤ t ∨ f = 0) :
    b / (m:ℝ) * f^2 ≤ 4 * l * t := by
  rcases ha with hh|he
  · by_cases he : l < m
    · rw [hc he,zero_div,zero_mul]; positivity
    have hl : (m:ℝ) ≤ l := by exact_mod_cast le_of_not_gt he
    calc
      _ ≤ 1 / (m:ℝ) * (2 * (m:ℝ))^2 :=
        mul_le_mul (div_le_div_of_nonneg_right hb.2 (by positivity)) (sq_le_sq.mpr
          (hf.trans (le_abs_self _))) (sq_nonneg _) (by positivity)
      _ = 4 * (m:ℝ) := by field_simp; ring
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left hl (by norm_num))
        (le_mul_of_one_le_right (by positivity) hh)
  · rw [he]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity

lemma trial_energy (hw : Cap w l) (p : V → Bool) (hx : x ∈ Ω G (unifList q)) (i : V)
    (hc : c ∈ range q) :
    (∑ y ∈ Ω G (unifList q), trial G (unifList q) w x i c y * (signal p x - signal p y)^2)
     ≤ 4 * l * (special (x i) + special c) := by
  have he := kempeFlip_mem_Ω hx i hc
  have ht := add_nonneg (special_nonneg (x i)) (special_nonneg c)
  simp only [trial,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,
    if_pos hx,if_pos he,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,zero_add]
  unfold accept
  split
  · refine cap_charge (hw.bounds _) (hw.size _) (kempeCluster_card_pos ..)
      (flip_delta ..) ht ?_
    by_cases a : x i = 0 ∨ x i = 1
    · left; rw [special_one _ a]; exact le_add_of_nonneg_right (special_nonneg _)
    by_cases b : c = 0 ∨ c = 1
    · left; rw [special_one _ b]; exact le_add_of_nonneg_left (special_nonneg _)
    right; exact sub_eq_zero.mpr (flip_off G p (by omega) (by omega) (by omega) (by omega))
  · rw [zero_mul]; positivity

end Rising.Sharp
end
end


/-! ## SerialLimit -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

open Serial
variable {w : Finset V → ℝ}

lemma total_trials (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 2 ≤ q) (l : ℕ) :
    (∑ x ∈ Ω G (unifList q), ∑ i, ∑ c ∈ range q, 4 * (l:ℝ) * (special (x i) + special c)) =
      4 * (4 * (l:ℝ)) * (Ω G (unifList q)).card * Fintype.card V := by
  rw [sum_comm]
  have he (i : V) :
      (∑ x ∈ Ω G (unifList q), ∑ c ∈ range q, (special (x i) + special c)) =
      4 * (Ω G (unifList q)).card := by
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,special_range hq,← mul_sum]
    rw [color_mass G hq]
    ring
  simp only [← mul_sum,he,sum_const,card_univ,nsmul_eq_mul]
  ring

lemma Cap.limited [Nonempty V] (hw : Cap w l) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hq : 2 ≤ q) (p : V → Bool) :
    Limited G q p (kernel G (unifList q) q w) (4*l) := by
  let T := Ω G (unifList q)
  have hq' : 0 < (q:ℝ) := by positivity
  have hN : 0 < (Fintype.card V:ℝ) := by positivity
  have hb (x) (hx : x ∈ T) :
      (∑ y ∈ T, (∑ i, ∑ c ∈ range q, trial G (unifList q) w x i c y) *
        (signal p x - signal p y)^2) ≤ ∑ i, ∑ c ∈ range q,
          4 * (l:ℝ) * (special (x i) + special c) := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun c hc => trial_energy hw p hx i hc
  have h := sum_le_sum hb
  rw [show T = Ω G (unifList q) from rfl,total_trials G hq] at h
  unfold Limited cost kernel
  simp only [div_mul_eq_mul_div,← sum_div,← mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left h hq'.le)
  exact le_of_eq (by ring)

end Rising.Sharp
end
end


/-! ## Replica -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}

/-- The disjoint union of identical graphs. -/
def copies (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Fin m × V) where
  Adj a b := a.1 = b.1 ∧ G.Adj a.2 b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

instance (m : ℕ) : DecidableRel (copies G m).Adj :=
  fun a b => inferInstanceAs (Decidable (a.1 = b.1 ∧ G.Adj a.2 b.2))

def view (A : Fin m) (X : Fin m × V → ℕ) (i : V) := X (A,i)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma copies_sides (hp : Sides G p) (m : ℕ) :
    Sides (copies G m) (fun i => p i.2) := fun _ _ h => hp _ _ h.2

omit [Fintype V] [DecidableEq V] in
lemma inject (A : Fin m) : Injective (Prod.mk A : V → Fin m × V) :=
  fun _ _ h => (Prod.mk.inj h).2

lemma copies_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (A : Fin m) (i : V) :
    (copies G m).neighborFinset (A,i) = (G.neighborFinset i).image (Prod.mk A) := by
  ext ⟨B,j⟩
  rw [SimpleGraph.mem_neighborFinset,mem_image]
  constructor
  · intro h; exact ⟨j,(SimpleGraph.mem_neighborFinset ..).mpr h.2,congrArg (·,j) h.1⟩
  · rintro ⟨k,hk,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl,(SimpleGraph.mem_neighborFinset ..).mp hk⟩

lemma copies_regular (hd : ∀ i, G.degree i = d) (m : ℕ) :
    ∀ j, (copies G m).degree j = d := by
  rintro ⟨A,i⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,copies_neighbors,
    card_image_of_injective _ (inject A),SimpleGraph.card_neighborFinset_eq_degree,hd]

lemma view_legal (hX : X ∈ Ω (copies G m) (unifList q)) (A : Fin m) :
    view A X ∈ Ω G (unifList q) := by
  have h := (mem_Ω_iff ..).mp hX
  exact (mem_Ω_iff ..).mpr ⟨fun i => h.1 (A,i),fun i j he => h.2 (A,i) (A,j) ⟨rfl,he⟩⟩

lemma repeated (m : ℕ) (hx : x ∈ Ω G (unifList q)) :
    ∃ X ∈ Ω (copies G m) (unifList q), ∀ A, view A X = x := by
  have h := (mem_Ω_iff ..).mp hx
  refine ⟨fun i => x i.2, (mem_Ω_iff ..).mpr ⟨fun i => h.1 i.2,
    fun i j he => h.2 _ _ he.2⟩,fun _ => rfl⟩

end Rising.Sharp
end
end


/-! ## ReplicaFlip -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma cluster_in (he : j ∈ kempeCluster G (view A X) i c) :
    (A,j) ∈ kempeCluster (copies G m) X (A,i) c := by
  rw [mem_kempeCluster_iff,SimpleGraph.reachable_iff_reflTransGen] at he ⊢
  induction he with
  | refl => exact .refl
  | @tail u v _ h ih => exact .tail ih ⟨⟨rfl,h.1⟩,h.2⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma cluster_out {a : Fin m × V} (he : a ∈ kempeCluster (copies G m) X (A,i) c) :
    A = a.1 ∧ a.2 ∈ kempeCluster G (view A X) i c := by
  rw [mem_kempeCluster_iff,SimpleGraph.reachable_iff_reflTransGen] at he ⊢
  induction he with
  | refl => exact ⟨rfl,.refl⟩
  | @tail u v _ h ih =>
    have h1 : A = u.1 := ih.1
    have h2 : A = v.1 := h1.trans h.1.1
    have uv : (view A X u.2 = X (A,i) ∨ view A X u.2 = c) ∧
        (view A X v.2 = X (A,i) ∨ view A X v.2 = c) := by
      rw [show view A X u.2 = X u by simp [view,h1],show view A X v.2 = X v by simp [view,h2]]
      exact h.2
    exact ⟨h2,.tail ih.2 ⟨h.1.2,uv⟩⟩

omit [DecidableRel G.Adj] in
lemma copies_cluster (G : SimpleGraph V) (X : Fin m × V → ℕ) (A : Fin m) (i : V) (c : ℕ) :
    kempeCluster (copies G m) X (A,i) c =
      (kempeCluster G (view A X) i c).image (Prod.mk A) := by
  ext a
  rw [mem_image]
  constructor
  · intro h
    have e := cluster_out h
    exact ⟨a.2,e.2,Prod.ext e.1 rfl⟩
  · rintro ⟨j,h,rfl⟩; exact cluster_in h

omit [DecidableRel G.Adj] in
lemma copies_flip (G : SimpleGraph V) (X : Fin m × V → ℕ) (A : Fin m) (i : V) (c : ℕ) :
    view A (kempeFlip (copies G m) X (A,i) c) = kempeFlip G (view A X) i c := by
  funext j
  have eq : (A,j) ∈ kempeCluster (copies G m) X (A,i) c ↔
      j ∈ kempeCluster G (view A X) i c := ⟨fun h => (cluster_out h).2,cluster_in⟩
  simp only [view,kempeFlip,eq]
  rfl

omit [DecidableRel G.Adj] in
lemma copies_idle (G : SimpleGraph V) (X : Fin m × V → ℕ) (hne : A ≠ B) (i : V) (c : ℕ) :
    view B (kempeFlip (copies G m) X (A,i) c) = view B X := by
  funext j
  have h : (B,j) ∉ kempeCluster (copies G m) X (A,i) c :=
    fun e => hne (cluster_out e).1
  simp [view,kempeFlip,h]

end Rising.Sharp
end
end


/-! ## ReplicaScan -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
variable {D : V → (V → ℕ) → (V → ℕ) → ℝ}
  {E : Fin m × V → (Fin m × V → ℕ) → (Fin m × V → ℕ) → ℝ}

def scan (D : V → (V → ℕ) → (V → ℕ) → ℝ) (x y : V → ℕ) :=
  (∑ i, D i x y) / (Fintype.card V:ℝ)

omit [DecidableEq V] in
lemma scan_step (D : V → (V → ℕ) → (V → ℕ) → ℝ) (T : Finset (V → ℕ))
    (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    markovApply T (scan D) f x = (∑ i, markovApply T (D i) f x) / (Fintype.card V:ℝ) := by
  simp only [markovApply,scan,div_mul_eq_mul_div,← sum_div,sum_mul]
  exact congrArg (· / (Fintype.card V:ℝ)) (sum_comm ..)

structure Linked (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (D : V → (V → ℕ) → (V → ℕ) → ℝ)
    (E : Fin m × V → (Fin m × V → ℕ) → (Fin m × V → ℕ) → ℝ) : Prop where
  local_step : ∀ (A : Fin m) (i : V) (f : (V → ℕ) → ℝ), ∀ X ∈ Ω (copies G m) (unifList q),
    markovApply (Ω (copies G m) (unifList q)) (E (A,i)) (fun Y => f (view A Y)) X =
      markovApply (Ω G (unifList q)) (D i) f (view A X)
  other : ∀ {A B : Fin m}, A ≠ B → ∀ i, ∀ X ∈ Ω (copies G m) (unifList q),
    ∀ Y ∈ Ω (copies G m) (unifList q), E (A,i) X Y ≠ 0 → view B Y = view B X
  row : ∀ a, ∀ X ∈ Ω (copies G m) (unifList q), ∑ Y ∈ Ω (copies G m) (unifList q), E a X Y = 1

lemma Linked.away (h : Linked G q D E) (hne : A ≠ B) (i : V) (f : (V → ℕ) → ℝ)
    (hx : X ∈ Ω (copies G m) (unifList q)) :
    markovApply (Ω (copies G m) (unifList q)) (E (A,i)) (fun Y => f (view B Y)) X =
      f (view B X) := by
  conv_rhs => rw [← one_mul (f (view B X)),← h.row (A,i) X hx,sum_mul]
  refine sum_congr rfl fun Y hy => ?_
  by_cases hz : E (A,i) X Y = 0
  · simp [hz]
  · simp only [h.other hne i X hx Y hy hz]

lemma Linked.sparse (h : Linked G q D E) (hne : A ≠ B)
    (hx : X ∈ Ω (copies G m) (unifList q)) (hy : Y ∈ Ω (copies G m) (unifList q))
    (hs : scan E X Y ≠ 0) : view A Y = view A X ∨ view B Y = view B X := by
  by_contra! he
  apply hs
  rw [scan]
  suffices (∑ a, E a X Y) = 0 by rw [this,zero_div]
  apply sum_eq_zero
  rintro ⟨j,i⟩ _
  by_contra h'
  by_cases ha : j = A
  · exact he.2 (h.other (ha ▸ hne : j ≠ B) i X hx Y hy h')
  · exact he.1 (h.other ha i X hx Y hy h')

end Rising.Sharp
end
end


/-! ## ReplicaFactors -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
variable {D : V → (V → ℕ) → (V → ℕ) → ℝ}
  {E : Fin m × V → (Fin m × V → ℕ) → (Fin m × V → ℕ) → ℝ}

lemma Linked.factors [Nonempty V] [NeZero m] (h : Linked G q D E) :
    Slow.Factors (Ω (copies G m) (unifList q)) (scan E)
      (Ω G (unifList q)) (scan D) (1/(m:ℝ)) view := by
  refine ⟨fun a X hx => view_legal hx a,fun _ hz => repeated m hz,
    fun _ _ hne _ hx _ hy hs => h.sparse hne hx hy hs,?_⟩
  intro A f X hx
  let N : ℝ := Fintype.card V
  let u := f (view A X)
  let S := ∑ i, markovApply (Ω G (unifList q)) (D i) f (view A X)
  have he (B : Fin m) :
      (∑ i, markovApply (Ω (copies G m) (unifList q)) (E (B,i))
        (fun Y => f (view A Y)) X) = N*u + if B = A then S-N*u else 0 := by
    split
    · rename_i hba
      subst B
      simp only [h.local_step A _ f X hx,S]
      ring
    · rename_i hba
      simp only [h.away hba _ f hx,sum_const,card_univ,nsmul_eq_mul,N,u,add_zero]
  rw [scan_step,Fintype.sum_prod_type,scan_step]
  simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true,Fintype.card_prod,Nat.cast_mul]
  have hN : 0 < N := by unfold N; positivity
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  change (m*(N*u) + (S-N*u)) / (m*N) = (1-1/(m:ℝ))*u + 1/(m:ℝ)*(S/N)
  field_simp
  ring

lemma Linked.lower [Nonempty V] (h : Linked G q D E) (hp : Sides G p) (hq : 2 ≤ q)
    (hk : Rev (Ω G (unifList q)) (scan D)) (hw : Witness G p q R) (hR : 0 < R)
    {C : ℝ} (hc : Limited G q p (scan D) C) (hC : 0 < C)
    (hP : Rev (Ω (copies G m) (unifList q)) (scan E)) (hm : 256 * Fintype.card V ≤ m) :
    Needs (Ω (copies G m) (unifList q)) (scan E) (Fintype.card (Fin m × V)) (R/(10*C)) := by
  have hh := Fintype.card_pos (α := V)
  have : NeZero m := ⟨by omega⟩
  rw [Fintype.card_prod,Fintype.card_fin]
  exact clock hp hq hk hw hR hc hC hP h.factors hm

end Rising.Sharp
end
end


/-! ## ReplicaProposal -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
open Serial
variable {w : Finset V → ℝ}
variable {W : Finset (Fin m × V) → ℝ}

def atRoot (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (w : Finset V → ℝ)
    (i : V) (x y : V → ℕ) :=
  (∑ c ∈ range q, trial G (unifList q) w x i c y) / (q:ℝ)

lemma root_kernel (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (w : Finset V → ℝ) :
    kernel G (unifList q) q w = scan (atRoot G q w) := by
  funext x y
  rw [kernel,scan]
  simp only [atRoot,← sum_div]
  rw [mul_comm (Fintype.card V:ℝ),div_mul_eq_div_div]

lemma root_step (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (w : Finset V → ℝ)
    (i : V) (x : V → ℕ) (f : (V → ℕ) → ℝ) :
    markovApply (Ω G (unifList q)) (atRoot G q w i) f x =
      (∑ c ∈ range q, markovApply (Ω G (unifList q)) (trial G (unifList q) w · i c)
        f x) / (q:ℝ) := by
  simp only [markovApply,atRoot,div_mul_eq_mul_div,← sum_div,sum_mul]
  exact congrArg (· / (q:ℝ)) (sum_comm ..)

lemma trial_value (w : Finset V → ℝ) (hx : x ∈ Ω G (unifList q)) (i : V)
    (hc : c ∈ range q) (f : (V → ℕ) → ℝ) :
    markovApply (Ω G (unifList q)) (trial G (unifList q) w · i c) f x =
      (1 - accept G (unifList q) w x i c)*f x +
      accept G (unifList q) w x i c * f (kempeFlip G x i c) := by
  simp only [markovApply,trial,add_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_ite_eq,if_pos hx,if_pos (kempeFlip_mem_Ω hx i hc)]

def SameWeight (w : Finset V → ℝ) (W : Finset (Fin m × V) → ℝ) :=
  ∀ (A : Fin m) (S : Finset V), W (S.image (Prod.mk A)) = w S

lemma root_local (h : SameWeight w W) (hX : X ∈ Ω (copies G m) (unifList q))
    (A : Fin m) (i : V) (f : (V → ℕ) → ℝ) :
    markovApply (Ω (copies G m) (unifList q)) (atRoot (copies G m) q W (A,i))
      (fun Y => f (view A Y)) X =
    markovApply (Ω G (unifList q)) (atRoot G q w i) f (view A X) := by
  rw [root_step,root_step]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  have hv := view_legal hX A
  rw [trial_value _ hX _ hc,trial_value _ hv _ hc]
  simp only [copies_flip,accept,kempeFlip_mem_Ω hX (A,i) hc,kempeFlip_mem_Ω hv i hc,
    and_true,copies_cluster,h A,card_image_of_injective _ (inject A)]
  rfl

end Rising.Sharp
end
end


/-! ## ReplicaSerial -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
open Serial
variable {w : Finset V → ℝ}
variable {W : Finset (Fin m × V) → ℝ}

lemma serial_link (h : SameWeight w W) (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 0 < q) :
    Linked G q (atRoot G q w) (atRoot (copies G m) q W) := by
  refine ⟨fun A i f _ hX => root_local h hX A i f,?_,?_⟩
  · intro A B hne i X _ Y _ he
    by_contra hh
    apply he
    have hn : X ≠ Y := fun h => hh (congrArg (view B) h.symm)
    have hf (c : ℕ) : kempeFlip (copies G m) X (A,i) c ≠ Y := fun h =>
      hh ((congrArg (view B) h.symm).trans (copies_idle G X hne i c))
    simp [atRoot,trial,hn,hf]
  · intro a X hX
    unfold atRoot
    rw [← sum_div,sum_comm]
    simp [trial_row hX,hq.ne']

theorem serial_lower [Nonempty V] (hp : Sides G p) (hq : 2 ≤ q)
    (hw : Witness G p q R) (hR : 0 < R)
    (hm : 256 * Fintype.card V ≤ m) (hl : 0 < l)
    (ha : Cap w l) (hb : Cap W l) (he : SameWeight w W) :
    Needs (Ω (copies G m) (unifList q)) (kernel (copies G m) (unifList q) q W)
      (Fintype.card (Fin m × V)) (R/(40*l)) := by
  have hN := Fintype.card_pos (α := V)
  have : NeZero m := ⟨by omega⟩
  have hq' : 0 < q := by omega
  have hi := ha.reversible G hq'
  have hj := hb.reversible (copies G m) hq'
  have hc := ha.limited G hq p
  rw [root_kernel] at hi hj hc ⊢
  rw [show 40*(l:ℝ) = 10*(4*l) by ring]
  exact (serial_link he G hq').lower hp hq hi hw hR hc (by positivity) hj hm

end Rising.Sharp
end
end


/-! ## ReplicaRules -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
open Serial
variable {w : Finset V → ℝ}
variable {W : Finset (Fin m × V) → ℝ}

def capAt (l : ℕ) (w : Finset V → ℝ) (S : Finset V) :=
  if S.card ≤ l then w S else 0

omit [Fintype V] [DecidableEq V] in
lemma capped (l : ℕ) (hw : ∀ S, 0 ≤ w S ∧ w S ≤ 1) : Cap (capAt l w) l where
  bounds S := by unfold capAt; split; exact hw _; norm_num
  size S hs := by simp [capAt,hs.not_ge]

omit [Fintype V] in
lemma capped_weight (h : SameWeight w W) (l : ℕ) : SameWeight (capAt l w) (capAt l W) := by
  intro A S
  simp only [capAt,card_image_of_injective _ (inject A),h A S]

omit [Fintype V] in
lemma same_flip (m : ℕ) (P : ℕ → ℝ) :
    SameWeight (V := V) (m := m) (Serial.flip P) (Serial.flip P) := by
  intro A S
  simp only [Serial.flip,card_image_of_injective _ (inject A)]

omit [Fintype V] in
lemma same_tree (G : SimpleGraph V) (m : ℕ) : SameWeight (tree G) (tree (copies G m)) := by
  intro A S
  have ht : ((copies G m).induce (↑(S.image (Prod.mk A)) : Set (Fin m × V))).IsTree ↔
      (G.induce (↑S : Set V)).IsTree := by
    rw [coe_image]
    symm
    apply SimpleGraph.Iso.isTree_iff
    exact ⟨Equiv.Set.image _ _ (inject A),fun {_ _} =>
      ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩⟩
  unfold tree
  split
  · rename_i h; rw [if_pos (ht.mp h)]
  · rename_i h; rw [if_neg (mt ht.mpr h)]

omit [Fintype V] [DecidableEq V] in
lemma tree_cap (G : SimpleGraph V) (l : ℕ) : Cap (capAt l (tree G)) l :=
  capped l fun S => by unfold tree; split <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma flip_cap (l : ℕ) {P : ℕ → ℝ} (hP : ∀ i, 0 ≤ P i ∧ P i ≤ 1) :
    Cap (V := V) (capAt l (Serial.flip P)) l := capped l fun S => hP S.card

end Rising.Sharp
end
end


/-! ## CappedTheorem -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
open Serial
variable {w : Finset V → ℝ}
variable {W : Finset (Fin m × V) → ℝ}

def SizedLower (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (R : ℝ) :=
  ∀ l : ℕ, 0 < l →
    Needs (Ω G (unifList q)) (kernel G (unifList q) q (capAt l (tree G)))
      (Fintype.card V) (R/(80*l)) ∧
    ∀ P : ℕ → ℝ, (∀ j, 0 ≤ P j ∧ P j ≤ 1) →
    Needs (Ω G (unifList q)) (kernel G (unifList q) q (capAt l (Serial.flip P)))
      (Fintype.card V) (R/(80*l))

theorem capped_lower [Nonempty V] (hp : Sides G p) (hq : 2 ≤ q)
    (hw : Witness G p q (R/2)) (hR : 0 < R) (hm : 256 * Fintype.card V ≤ m) :
    SizedLower (copies G m) q R := by
  intro l hl
  have h₀ : 0 < R/2 := by positivity
  rw [show R/(80*l) = R/2 / (40*l) by rw [← div_mul_eq_div_div]; ring]
  exact ⟨serial_lower hp hq hw h₀ hm hl (tree_cap G l) (tree_cap _ l)
      (capped_weight (same_tree G m) l),
    fun P hP => serial_lower hp hq hw h₀ hm hl (flip_cap l hP) (flip_cap l hP)
      (capped_weight (same_flip m P) l)⟩

abbrev Family (d k m : ℕ) := Fin m × Node d k
abbrev sample (d k m : ℕ) := copies (graph d k) m

lemma large (d k n : ℕ) :
    ∃ m, 256 * Fintype.card (Node d k) ≤ m ∧ n ≤ Fintype.card (Family d k m) := by
  let m := 256 * Fintype.card (Node d k) + n
  have hh := Fintype.card_pos (α := Node d k)
  refine ⟨m, Nat.le_add_right ..,?_⟩
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.le_add_left n _).trans (Nat.le_mul_of_pos_right _ hh)

/-- One family simultaneously obstructs every size limit and every choice of flip rates. -/
theorem cost_of_size_limit (hd : 2 ≤ d) (hq : d < q) :
    ∃ k, ∀ n : ℕ, ∃ m, n ≤ Fintype.card (Family d k m) ∧
      (sample d k m).IsBipartite ∧ (∀ i, (sample d k m).degree i = d) ∧
      SizedLower (sample d k m) q (surplus d q) := by
  have hr := surplus_pos hq
  obtain ⟨k,hk,hw⟩ := arbitrarily_close hd hq (half_lt_self hr)
  refine ⟨k,fun n => ?_⟩
  obtain ⟨m,hm,hn⟩ := large d k n
  have hp := graph_sides d k
  exact ⟨m,hn,(copies_sides hp m).bipartite,copies_regular (graph_degree d hk) m,
    capped_lower hp (by omega) hw hr hm⟩

end Rising.Sharp
end
end


/-! ## SingleVertex -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
variable {h : Bool}

/-- True selects heat bath. False selects the uniform proposal with rejection. -/
def vertex (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (h : Bool) (i : V) :=
  if h then siteHeatBathKernel G (unifList q) i else siteMetropolisKernel G q i

lemma vertex_rev (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 0 < q) (h : Bool) (i : V) :
    Rev (Ω G (unifList q)) (vertex G q h i) := by
  refine ⟨fun x hx y hy => ?_,fun x hx => ?_,fun x hx y hy => ?_⟩
  · unfold vertex
    split
    · unfold siteHeatBathKernel pInv; split <;> positivity
    · unfold siteMetropolisKernel; positivity
  · have he : markovApply (Ω G (unifList q)) (vertex G q h i) (fun _ => 1) x = 1 := by
      unfold vertex
      split
      · rw [markovApply_siteHeatBathKernel i _ hx,Pv_const hx]
      · rw [markovApply_siteMetropolisKernel hq i _ hx,Pv_const hx]; ring
    simpa only [markovApply,mul_one] using he
  · unfold vertex
    split
    · exact siteHeatBathKernel_symm i hx hy
    · exact siteMetropolisKernel_symm i hx hy

lemma vertex_support (hxy : vertex G q h i x y ≠ 0) :
    ∀ j, j ≠ i → y j = x j := by
  intro j hj
  by_cases e : x = y
  · rw [e]
  have he : recolor x i (y i) = y := by
    by_contra ha
    cases h <;> simp [vertex,siteMetropolisKernel_offDiag i e,siteHeatBathKernel,ha] at hxy
  exact ((congrFun he j).symm.trans (by simp [recolor,hj]))

lemma single_rev [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 0 < q)
    (h : Bool) : Rev (Ω G (unifList q)) (scan (vertex G q h)) := by
  cases h
  · exact Rev.ofPSD (metropolis_isRevPSD hq)
  · exact Rev.ofPSD heatBath_isRevPSD

omit [DecidableEq V] in
lemma signal_one (p : V → Bool) (he : ∀ j, j ≠ i → y j = x j) :
    signal p x - signal p y = sign p i x - sign p i y := by
  rw [signal,signal,← sum_sub_distrib]
  exact sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [sign,he j hj])

end Rising.Sharp
end
end


/-! ## SingleCost -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
variable {h : Bool}

open Slow
lemma vertex_cost (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 2 ≤ q)
    (h : Bool) (i : V) (p : V → Bool) :
    (q:ℝ) * cost (Ω G (unifList q)) (vertex G q h i) (signal p) ≤
      8 * (Ω G (unifList q)).card := by
  let T := Ω G (unifList q)
  let K := vertex G q h i
  let f (x : V → ℕ) := special (x i)
  have hr := vertex_rev G (show 0 < q by omega) h i
  have he : (∑ x ∈ T, markovApply T K f x) = ∑ x ∈ T, f x := by
    simpa only [total,one_mul] using remains (balance hr) f
  have hf (x) (hx : x ∈ T) :
      (∑ y ∈ T, K x y * (signal p x - signal p y)^2) ≤
        2 * (f x + markovApply T K f x) := by
    have hrow := hr.row x hx
    change (∑ y ∈ T, K x y) = 1 at hrow
    conv_rhs => rhs; lhs; rw [← one_mul (f x),← hrow,sum_mul]
    rw [markovApply,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun y hy => ?_
    by_cases hz : K x y = 0
    · simp [hz]
    rw [signal_one p (vertex_support hz),← mul_add,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hr.nonneg x hx y hy)
    change _ ≤ 2 * (special (x i) + special (y i))
    rw [← sign_squared p,← sign_squared p]
    nlinarith [sq_nonneg (sign p i x + sign p i y)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hf) (Nat.cast_nonneg q)).trans ?_
  rw [← mul_sum,sum_add_distrib,he,← two_mul,mul_left_comm (q:ℝ),mul_left_comm (q:ℝ)]
  have hh : (q:ℝ) * (∑ x ∈ T, f x) = 2*T.card := color_mass G hq i
  rw [hh]
  change 2 * (2 * (2 * (T.card:ℝ))) ≤ 8*T.card
  linarith

lemma scan_cost [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 2 ≤ q)
    (h : Bool) (p : V → Bool) : Limited G q p (scan (vertex G q h)) 2 := by
  let T := Ω G (unifList q)
  let K := vertex G q h
  have he : cost T (scan K) (signal p) =
      (∑ i, cost T (K i) (signal p)) / (Fintype.card V:ℝ) := by
    simp only [cost,scan,div_mul_eq_mul_div,sum_mul,← sum_div]
    simp_rw [sum_comm (s := T) (t := univ)]
  change (q:ℝ) * cost T (scan K) (signal p) ≤ 4 * 2 * T.card
  rw [he,← mul_div_assoc,mul_sum,div_le_iff₀ (by positivity)]
  apply le_trans (sum_le_sum (s := univ) (fun i _ => vertex_cost G hq h i p))
  rw [sum_const,nsmul_eq_mul,card_univ]
  unfold T
  exact le_of_eq (by ring)

end Rising.Sharp
end
end


/-! ## SingleLink -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

variable {A B : Fin m} {X Y : Fin m × V → ℕ}
variable {h : Bool}

omit [DecidableEq V] in
lemma view_avail (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (X : Fin m × V → ℕ) (A : Fin m) (i : V) :
    avail (copies G m) (unifList q) X (A,i) =
      avail G (unifList q) (view A X) i := by
  ext c
  simp only [avail,mem_filter,unifList]
  refine and_congr_right fun _ => ⟨fun h j he => h (A,j) ⟨rfl,he⟩,?_⟩
  rintro h ⟨B,j⟩ hj
  have hh : A = B := hj.1
  subst B
  exact h j hj.2

omit [Fintype V] in
lemma view_recolor (X : Fin m × V → ℕ) (A : Fin m) (i : V) (c : ℕ) :
    view A (recolor X (A,i) c) = recolor (view A X) i c := by
  funext j
  by_cases h : j = i <;> simp [view,recolor,h]

lemma view_mean (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (A : Fin m) (i : V)
    (f : (V → ℕ) → ℝ) (X : Fin m × V → ℕ) :
    Pv (copies G m) (unifList q) (A,i) (fun Y => f (view A Y)) X =
      Pv G (unifList q) i f (view A X) := by
  simp only [Pv,availCard,view_avail,view_recolor]

lemma single_link (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 0 < q)
    (m : ℕ) (h : Bool) :
    Linked G q (vertex G q h) (vertex (copies G m) q h) := by
  refine ⟨?_,?_,fun a => (vertex_rev _ hq h a).row⟩
  · intro A i f X hx
    have hx' := view_legal hx A
    unfold vertex
    split
    · rw [markovApply_siteHeatBathKernel _ _ hx,
        markovApply_siteHeatBathKernel _ _ hx',view_mean]
    · rw [markovApply_siteMetropolisKernel hq _ _ hx,
        markovApply_siteMetropolisKernel hq _ _ hx',view_mean]
      simp only [availCard,view_avail]
  · intro A B hne i X _ Y _ hn
    funext j
    exact vertex_support hn (B,j) (fun h => hne (Prod.mk.inj h).1.symm)

end Rising.Sharp
end
end


/-! ## SharpMixing -/
section
open Finset ColoringFiveQuarters
open Function
noncomputable section
namespace Rising.Sharp
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q d k m l : ℕ} {x y z : V → ℕ} {i j u v : V}
  {s a b : Finset V} {c c' : ℕ} {R : ℝ}
variable {p : V → Bool} {T : Finset (V → ℕ)}

def BothLower (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (R : ℝ) :=
  Needs (Ω G (unifList q)) (heatBathKernel G (unifList q)) (Fintype.card V) (R/40) ∧
  Needs (Ω G (unifList q)) (metropolisKernel G q) (Fintype.card V) (R/40)

lemma single_lower [Nonempty V] (hp : Sides G p) (hq : 2 ≤ q)
    (hw : Witness G p q (R/2)) (hR : 0 < R) (hm : 256 * Fintype.card V ≤ m) :
    BothLower (copies G m) q R := by
  have hn := Fintype.card_pos (α := V)
  have : NeZero m := ⟨by omega⟩
  have hq' : 0 < q := by omega
  have he (h : Bool) :
      Needs (Ω (copies G m) (unifList q)) (scan (vertex (copies G m) q h))
        (Fintype.card (Fin m × V)) (R/40) := by
    rw [show R/40 = R/2 / (10*2) by ring]
    exact (single_link G hq' m h).lower hp hq (single_rev G hq' h) hw
      (by positivity) (scan_cost G hq h p) (by norm_num) (single_rev _ hq' h) hm
  exact ⟨he true,he false⟩

/-- Both single-site chains need at least (R/40) n log(n/δ) steps on the same examples.
The family also works for every capped serial flip rule. -/
theorem sharp_mixing (hd : 2 ≤ d) (hq : d+2 ≤ q) :
    ∃ k, ∀ n : ℕ, ∃ m, n ≤ Fintype.card (Family d k m) ∧
      (sample d k m).IsBipartite ∧ (∀ i, (sample d k m).degree i = d) ∧
      BothLower (sample d k m) q (surplus d q) ∧
      SizedLower (sample d k m) q (surplus d q) := by
  have hq' : d < q := by omega
  have hr := surplus_pos hq'
  obtain ⟨k,hk,hw⟩ := arbitrarily_close hd hq' (half_lt_self hr)
  refine ⟨k,fun n => ?_⟩
  obtain ⟨m,hm,hn⟩ := large d k n
  have hp := graph_sides d k
  exact ⟨m,hn,(copies_sides hp m).bipartite,copies_regular (graph_degree d hk) m,
    single_lower hp (by omega) hw hr hm,capped_lower hp (by omega) hw hr hm⟩

end Rising.Sharp
end
end

/-! ## Axiom audit -/
#print axioms Rising.relative_entropy
#print axioms Rising.serial_chains
#print axioms Rising.Serial.tree_mixing
#print axioms Rising.Nearby.mixing
#print axioms Rising.Parallel.colorwise
#print axioms Rising.Parallel.colorwise_full
#print axioms Rising.Parallel.mixing
#print axioms Rising.Parallel.wsk_logarithmic
#print axioms Rising.Low.upper
#print axioms Rising.Low.uniform
#print axioms Rising.Low.slack
#print axioms Rising.Low.lower
#print axioms Rising.Low.theoremJ
#print axioms Rising.Matching.lower
#print axioms Rising.Matching.wsk_lower
#print axioms Rising.Matching.clock
#print axioms Rising.Parallel.one_round
#print axioms Rising.Soft.unequal_temperatures
#print axioms Rising.Soft.default_pair
#print axioms Rising.Soft.proposal_mixing
#print axioms Rising.Soft.proposal_law
#print axioms Rising.Soft.two_slack_proposals
#print axioms Rising.Soft.support_ne
#print axioms Rising.Soft.entropy_with_exchanges
#print axioms Rising.Soft.pinned_one_site
#print axioms Rising.Soft.pair_reversible
#print axioms Rising.Soft.proposal_reversible
#print axioms Rising.Soft.expected_edge
#print axioms Rising.Sharp.sharp_variance
#print axioms Rising.Sharp.cost_of_size_limit
#print axioms Rising.Sharp.serial_lower
#print axioms Rising.Sharp.capped_lower
#print axioms Rising.Sharp.Cap.limited
#print axioms Rising.Sharp.Linked.factors
#print axioms Rising.Sharp.sharp_mixing
