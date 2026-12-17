import Optimal.Field
import Potts.Counting.Basic
/-! Site fields represented by fixed leaves, with positive edge interaction. -/
open Finset Potts
open Optimal.Field (LV leafGraph leafList leafList_range leafGraph_lr leafGraph_rl leafGraph_rr)
noncomputable section
namespace Thermal.Field
variable {V : Type} {A : V → Finset ℕ} {h : V → ℕ → ℝ} {q : ℕ}

section
variable (B : ℝ) (h : V → ℕ → ℝ) (q : ℕ)
def leafFactor : LV V q → LV V q → ℝ
  | .inl _, .inr z => h z.1 z.2.val
  | .inr z, .inl _ => h z.1 z.2.val
  | .inl _, .inl _ => B
  | .inr _, .inr _ => 1

def leafBeta : Sym2 (LV V q) → ℝ :=
  Sym2.lift ⟨leafFactor B h q, by intro i j; cases i <;> cases j <;> rfl⟩

@[simp] theorem leafBeta_ll (i j : V) :
    leafBeta B h q s(.inl i, .inl j) = B := rfl

@[simp] theorem leafBeta_lr (i : V) (z : V × Fin q) :
    leafBeta B h q s(.inl i, .inr z) = h z.1 z.2.val := rfl

@[simp] theorem leafBeta_rl (z : V × Fin q) (i : V) :
    leafBeta B h q s(.inr z, .inl i) = h z.1 z.2.val := rfl

end

theorem leaf_exists (B : ℝ) (G : SimpleGraph V) (h : V → ℕ → ℝ) (hA : ∀ i, A i ⊆ range q)
    (i : V) (a : ℕ) (ha : a ∈ A i) :
    ∃ v, (leafGraph G A q).Adj (.inl i) v ∧ leafList A q v = {a} ∧
      leafBeta B h q s(.inl i, v) = h i a :=
  ⟨.inr (i, ⟨a, mem_range.mp (hA i ha)⟩), ⟨rfl, ha⟩, rfl, rfl⟩

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem leafBeta_bounds {B : ℝ} (hB : 0 < B) (h1 : B ≤ 1) (q : ℕ) (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1)
    (e : Sym2 (LV V q)) (he : e ∈ (leafGraph G A q).edgeFinset) :
    0 ≤ leafBeta B h q e ∧ leafBeta B h q e ≤ 1 := by
  induction e using Sym2.ind with
  | h u v =>
    have huv : (leafGraph G A q).Adj u v := by simpa only [SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] using he
    cases u with
    | inl i =>
      cases v with
      | inl j => exact ⟨hB.le,h1⟩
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
theorem leafSpare_inl (B : ℝ) (h : V → ℕ → ℝ) (hA : ∀ i, A i ⊆ range q) (i : V) :
    effSpare (leafGraph G A q) (leafBeta B h q) (leafList A q) (.inl i) =
      (∑ a ∈ A i, h i a) - (1 - B) * G.degree i := by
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
  simp only [leafList, leafBeta_ll, leafBeta_lr, sub_zero, hs, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  ring

/-- A fixed vertex has at most one neighbor and its incident factor is positive. -/
theorem leafSpare_inr_pos (B : ℝ) (q : ℕ) (hh : ∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1)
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

end Thermal.Field
