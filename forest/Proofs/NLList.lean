import Proofs.NLVar
import Proofs.NLLeaves

/-! Proposition 7.2 for list models with positive edge factors and positive spares. -/

set_option autoImplicit false
open scoped Classical
open Finset

namespace Forest.NLT
noncomputable section

variable {n q : ℕ} (A : ListModel n q)

/-- Lists as sets of labels. -/
def lab (i : Fin n) : Finset ℕ := (A.palette i).map Fin.valEmbedding

/-- Edge factors on unordered edges, read in increasing order. -/
def fac : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => if i < j then A.β i j else A.β j i, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.asymm]
    · rfl
    · simp [h, h.asymm]⟩

def field (i : Fin n) (c : ℕ) : ℝ := if hc : c < q then A.h i ⟨c, hc⟩ else 1

variable {A}

theorem field_val (i : Fin n) (c : Fin q) : field A i c.val = A.h i c := by
  simp [field]

theorem fac_adj (hA : A.data) {i j : Fin n} (h : A.G.Adj i j) : fac A s(i, j) = A.β i j := by
  change (if i < j then A.β i j else A.β j i) = _
  split_ifs
  · rfl
  · exact (hA.2 i j h).1.symm

theorem mem_lab {i : Fin n} {c : Fin q} : c.val ∈ lab A i ↔ c ∈ A.palette i := by
  simp [lab, Fin.val_inj]

/-- A target coloring as labels. -/
def up (x : Coloring n q) : Fin n → ℕ := fun i => (x i).val

/-- Labels read back in the target. -/
def down (hq : 0 < q) (z : Fin n → ℕ) : Coloring n q := fun i => ⟨z i % q, Nat.mod_lt _ hq⟩

theorem down_up (hq : 0 < q) (x : Coloring n q) : down hq (up x) = x := by
  funext i
  exact Fin.ext (Nat.mod_eq_of_lt (x i).isLt)

theorem up_mem {x : Coloring n q} : up x ∈ Fintype.piFinset (lab A) ↔ ∀ i, x i ∈ A.palette i := by
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun i => mem_lab

theorem weight_off {x : Coloring n q} (h : ¬ ∀ i, x i ∈ A.palette i) : A.weight x = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold ListModel.weight
  rw [prod_eq_zero (mem_univ i) (if_neg hi), zero_mul]

theorem weight_up (hA : A.data) {x : Coloring n q} (h : ∀ i, x i ∈ A.palette i) :
    Rising.Fields.Warm.weight A.G (fac A) (field A) (up x) = A.weight x := by
  unfold Rising.Fields.Warm.weight ListModel.weight
  rw [mul_comm]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    rw [if_pos (h i)]
    exact field_val i (x i)
  · rw [← prod_filter]
    symm
    refine prod_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [edges, mem_filter, mem_univ, true_and] at hp
      rw [Potts.Counting.mem_mono_mk]
      exact ⟨hp.1.2, congrArg Fin.val hp.2⟩
    · intro a ha b hb hab
      simp only [edges, mem_filter, mem_univ, true_and] at ha hb
      rcases Sym2.eq_iff.mp hab with h | h
      · exact Prod.ext h.1 h.2
      · have h1 := ha.1.1
        rw [h.1, h.2] at h1
        exact absurd h1 (lt_asymm hb.1.1)
    · intro s hs
      induction s using Sym2.inductionOn with
      | hf u v =>
        rw [Potts.Counting.mem_mono_mk] at hs
        obtain ⟨h1, h2⟩ := hs
        have h2' : x u = x v := Fin.ext h2
        rcases lt_or_gt_of_ne h1.ne with h | h
        · exact ⟨(u, v), by simp [edges, h, h1, h2'], rfl⟩
        · exact ⟨(v, u), by simp [edges, h, h1.symm, h2'], Sym2.eq_swap⟩
    · intro p hp
      simp only [edges, mem_filter, mem_univ, true_and] at hp
      rw [fac_adj hA hp.1.2]

/-- Sums over list colorings agree. -/
theorem sum_up (hA : A.data) (F : (Fin n → ℕ) → ℝ) :
    ∑ z ∈ Fintype.piFinset (lab A), Rising.Fields.Warm.weight A.G (fac A) (field A) z * F z =
      ∑ x, A.weight x * F (up x) := by
  rw [← sum_subset (subset_univ (univ.filter fun x : Coloring n q => ∀ i, x i ∈ A.palette i))
    fun x _ hx => by
      rw [weight_off fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩), zero_mul]]
  symm
  refine sum_bij (fun x _ => up x) ?_ ?_ ?_ ?_
  · intro x hx
    exact up_mem.mpr (mem_filter.mp hx).2
  · intro x _ y _ hxy
    exact funext fun i => Fin.ext (congrFun hxy i)
  · intro z hz
    have h : ∀ i, ∃ c ∈ A.palette i, c.val = z i := fun i => by
      have := Fintype.mem_piFinset.mp hz i
      simpa [lab] using this
    choose c hc hz' using h
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩, funext hz'⟩
  · intro x hx
    rw [weight_up hA (mem_filter.mp hx).2]

theorem spread_eq (hA : A.data) (hZ : 0 < mass A.weight) (hq : 0 < q) (f : Weight n q) :
    NL.spread (Fintype.piFinset (lab A)) (Rising.Fields.Warm.weight A.G (fac A) (field A))
      (fun z => f (down hq z)) = mass A.weight * var A.weight f := by
  rw [mass_var hZ f, NL.spread, sum_up hA fun z => f (down hq z) ^ 2,
    sum_up hA fun z => f (down hq z)]
  have h1 := sum_up hA fun _ => 1
  simp only [mul_one] at h1
  rw [h1]
  simp only [down_up]

theorem spare_eq (hA : A.data) (i : Fin n) :
    NL.room' A.G (fac A) (lab A) (field A) i = A.spare i := by
  unfold NL.room' ListModel.spare ListModel.activity ListModel.effective
  congr 1
  · rw [lab, sum_map]
    exact sum_congr rfl fun c _ => field_val i c
  · rw [Potts.Counting.sum_incidenceFinset]
    refine sum_congr ?_ fun j hj => ?_
    · ext j
      simp [nbr]
    · rw [fac_adj hA]
      simpa [nbr] using hj

theorem price_eq (S : Finset (Fin n)) : NL.price (lab A) S (field A) = A.price S := by
  have hp : NL.pal (lab A) S = (S.biUnion A.palette).map Fin.valEmbedding := by
    ext c
    simp only [NL.pal, lab, mem_biUnion, mem_map]
    constructor
    · rintro ⟨i, hi, a, ha, rfl⟩
      exact ⟨a, ⟨i, hi, ha⟩, rfl⟩
    · rintro ⟨a, ⟨i, hi, ha⟩, rfl⟩
      exact ⟨i, hi, a, ha, rfl⟩
  unfold NL.price ListModel.price ListModel.unionSize ListModel.activity
  rw [hp, card_map]
  split_ifs
  · refine sum_congr rfl fun i _ => ?_
    rw [lab, sum_map]
    exact sum_congr rfl fun c _ => field_val i c
  · rfl

/-- Proposition 7.2 away from the boundary. -/
theorem positive_case {ι : Type} [Fintype ι] [DecidableEq ι] (hA : A.data) (hq : 0 < q)
    (hZ : 0 < mass A.weight)
    (hβ : ∀ i j, A.G.Adj i j → 0 < A.β i j) (hs : ∀ i, A.active i → 0 < A.spare i)
    (S : ι → Finset (Fin n)) (t : ι → ℝ) (u : ι → Weight n q)
    (hS : ∀ j, ∀ i ∈ S j, A.active i) (ht : ∀ j, 0 < t j)
    (cap : ∀ i, A.active i → ∑ j with i ∈ S j, t j ≤ A.spare i)
    (hu : ∀ j x y, (∀ i ∈ S j, x i = y i) → u j x = u j y)
    (J : Finset ι) (hJ : ∀ j ∈ J, (S j).card = 1) (W : Weight n q)
    (hW : ∀ x y, |W x - W y| ≤ ∑ j ∈ J, |u j x - u j y|) :
    var A.weight (fun x => W x + ∑ j ∈ univ \ J, u j x) ≤
      ∑ j, A.price (S j) / t j * var A.weight (u j) := by
  have hcard : ∀ i, (lab A i).card = (A.palette i).card := fun i => card_map _
  have key := NL.weighted (G := A.G) (β := fac A) (L := lab A) (h := field A) (q := q) (S := S)
    (t := t) (u := fun j z => u j (down hq z)) (J := J) (W := fun z => W (down hq z))
    ?_ ?_ ?_ ?_ ?_ ?_ ht ?_ ?_ hJ ?_
  · rw [spread_eq hA hZ hq fun x => W x + ∑ j ∈ univ \ J, u j x] at key
    have e : ∀ j, NL.price (lab A) (S j) (field A) / t j *
        NL.spread (Fintype.piFinset (lab A)) (Rising.Fields.Warm.weight A.G (fac A) (field A))
          (fun z => u j (down hq z)) =
        mass A.weight * (A.price (S j) / t j * var A.weight (u j)) := fun j => by
      rw [spread_eq hA hZ hq (u j), price_eq]; ring
    rw [sum_congr rfl fun j _ => e j, ← mul_sum] at key
    exact le_of_mul_le_mul_left key hZ
  · intro i c hc
    obtain ⟨a, _, rfl⟩ := mem_map.mp hc
    exact mem_range.mpr a.isLt
  · exact fun i => (hA.1 i).1.map
  · intro e he
    induction e using Sym2.inductionOn with
    | hf i j =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [fac_adj hA he]
      exact ⟨hβ i j he, (hA.2 i j he).2.2⟩
  · intro i c hc
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hc
    change 0 < field A i a.val ∧ field A i a.val ≤ 1
    rw [field_val]
    exact (hA.1 i).2 a ha
  · intro i hi
    rw [spare_eq hA]
    exact hs i (by rwa [hcard] at hi)
  · intro j i hi
    rw [hcard]
    exact hS j i hi
  · intro i hi
    rw [spare_eq hA]
    exact cap i (by rwa [hcard] at hi)
  · intro j y z hyz
    refine hu j _ _ fun i hi => Fin.ext ?_
    simp only [down, hyz i hi]
  · exact fun y z => hW _ _

end
end Forest.NLT
