import SpareOne.Nonempty
import ColoringFiveQuarters.Consequences

/-! # Partial list colorings with private blanks

The public lists `A v` use labels below `p`. Every site has a private
blank label `blank p v ≥ p`, distinct for distinct sites. A partial
coloring is a proper coloring of the lists `A v ∪ {blank p v}`.
-/

open Finset ColoringFiveQuarters

namespace NoSpare
noncomputable section

variable {V : Type*} [Fintype V]

/-- The private blank of `v`, above the public palette bound `p`. -/
def blank (p : ℕ) (v : V) : ℕ := p + (Fintype.equivFin V v).val

variable [DecidableEq V]

/-- A public list together with the private blank of its site. -/
def fullList (A : V → Finset ℕ) (p : ℕ) (v : V) : Finset ℕ := insert (blank p v) (A v)

/-- The flag instance: the blank of `v` is available exactly when `v ∈ B`. -/
def flagList (A : V → Finset ℕ) (p : ℕ) (B : Finset V) (v : V) : Finset ℕ :=
  if v ∈ B then fullList A p v else A v

/-- Sites carrying their private blank. -/
def blanks (p : ℕ) (x : V → ℕ) : Finset V := univ.filter fun i => x i = blank p i

/-- Weight of a partial coloring: one factor `a` per blank. -/
def wt (p : ℕ) (a : ℝ) (x : V → ℕ) : ℝ := a ^ (blanks p x).card

/-- The weighted partition function of the blank model. -/
def Z (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (p : ℕ) (a : ℝ) : ℝ :=
  ∑ x ∈ Ω G (fullList A p), wt p a x

/-- Weight of an unordered transition: one factor `a` per site blank at either end. -/
def edgeWt (p : ℕ) (a : ℝ) (x y : V → ℕ) : ℝ := a ^ (blanks p x ∪ blanks p y).card

/-- Ordinary colorings with `q` colors and private blanks. -/
abbrev ordFull (q : ℕ) : V → Finset ℕ := fullList (unifList q) q

omit [DecidableEq V] in
theorem blank_ge (p : ℕ) (v : V) : p ≤ blank p v := Nat.le_add_right _ _

omit [DecidableEq V] in
theorem blank_lt (p : ℕ) (v : V) : blank p v < p + Fintype.card V :=
  Nat.add_lt_add_left (Fintype.equivFin V v).isLt _

omit [DecidableEq V] in
theorem blank_injective (p : ℕ) : Function.Injective (blank (V := V) p) := by
  intro v w h
  exact (Fintype.equivFin V).injective (Fin.ext (Nat.add_left_cancel h))

theorem blank_notMem {A : V → Finset ℕ} {p : ℕ} (hA : ∀ v, A v ⊆ range p) (u v : V) :
    blank p u ∉ A v := fun h =>
  (Nat.not_lt.mpr (blank_ge p u)) (mem_range.mp (hA v h))

omit [DecidableEq V] in
@[simp] theorem mem_fullList {A : V → Finset ℕ} {p c : ℕ} {v : V} :
    c ∈ fullList A p v ↔ c = blank p v ∨ c ∈ A v := by simp [fullList]

theorem card_fullList {A : V → Finset ℕ} {p : ℕ} (hA : ∀ v, A v ⊆ range p) (v : V) :
    (fullList A p v).card = (A v).card + 1 := by
  rw [fullList, card_insert_of_notMem (blank_notMem hA v v)]

theorem fullList_subset {A : V → Finset ℕ} {p : ℕ} (hA : ∀ v, A v ⊆ range p) (v : V) :
    fullList A p v ⊆ range (p + Fintype.card V) := by
  intro c hc
  rcases mem_fullList.mp hc with rfl | hc
  · exact mem_range.mpr (blank_lt p v)
  · exact mem_range.mpr ((mem_range.mp (hA v hc)).trans_le (Nat.le_add_right _ _))

@[simp] theorem mem_ordFull {q c : ℕ} {v : V} :
    c ∈ ordFull q v ↔ c = blank q v ∨ c < q := by simp [ordFull, unifList]

@[simp] theorem mem_blanks {p : ℕ} {x : V → ℕ} {v : V} :
    v ∈ blanks p x ↔ x v = blank p v := by simp [blanks]

theorem mem_flagList {A : V → Finset ℕ} {p c : ℕ} {B : Finset V} {v : V} :
    c ∈ flagList A p B v ↔ (c = blank p v ∧ v ∈ B) ∨ c ∈ A v := by
  unfold flagList
  split_ifs with h <;> simp [h]

@[simp] theorem flagList_univ (A : V → Finset ℕ) (p : ℕ) :
    flagList A p univ = fullList A p := by
  funext v; simp [flagList]

theorem card_flagList {A : V → Finset ℕ} {p : ℕ} (hA : ∀ v, A v ⊆ range p)
    (B : Finset V) (v : V) :
    (flagList A p B v).card = (A v).card + if v ∈ B then 1 else 0 := by
  unfold flagList
  split_ifs <;> simp [card_fullList hA]

theorem allBlank_mem (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (p : ℕ) :
    blank p ∈ Ω G (fullList A p) :=
  (mem_Ω_iff ..).mpr ⟨fun _ => mem_fullList.mpr (Or.inl rfl),
    fun _ _ h => (blank_injective p).ne h.ne⟩

/-- Flag instances are exactly the partial colorings whose blanks are flagged. -/
theorem mem_flag_iff (G : SimpleGraph V) [DecidableRel G.Adj] {A : V → Finset ℕ} {p : ℕ}
    (hA : ∀ v, A v ⊆ range p) (B : Finset V) (x : V → ℕ) :
    x ∈ Ω G (flagList A p B) ↔ x ∈ Ω G (fullList A p) ∧ blanks p x ⊆ B := by
  simp only [mem_Ω_iff, IsProper]
  constructor
  · rintro ⟨hL, hP⟩
    refine ⟨⟨fun v => ?_, hP⟩, fun v hv => ?_⟩
    · rcases mem_flagList.mp (hL v) with ⟨h, _⟩ | h
      · exact mem_fullList.mpr (Or.inl h)
      · exact mem_fullList.mpr (Or.inr h)
    · rw [mem_blanks] at hv
      rcases mem_flagList.mp (hL v) with ⟨_, h⟩ | h
      · exact h
      · exact absurd (hv ▸ h) (blank_notMem hA v v)
  · rintro ⟨⟨hL, hP⟩, hB⟩
    refine ⟨fun v => ?_, hP⟩
    rcases mem_fullList.mp (hL v) with h | h
    · exact mem_flagList.mpr (Or.inl ⟨h, hB (mem_blanks.mpr h)⟩)
    · exact mem_flagList.mpr (Or.inr h)

/-- Public colorings are exactly the partial colorings without blanks. -/
theorem mem_public_iff (G : SimpleGraph V) [DecidableRel G.Adj] {A : V → Finset ℕ} {p : ℕ}
    (hA : ∀ v, A v ⊆ range p) (x : V → ℕ) :
    x ∈ Ω G A ↔ x ∈ Ω G (fullList A p) ∧ blanks p x = ∅ := by
  simp only [mem_Ω_iff, IsProper]
  constructor
  · rintro ⟨hL, hP⟩
    refine ⟨⟨fun v => mem_fullList.mpr (Or.inr (hL v)), hP⟩, ?_⟩
    ext v
    simp only [mem_blanks, Finset.notMem_empty, iff_false]
    intro h
    exact blank_notMem hA v v (h ▸ hL v)
  · rintro ⟨⟨hL, hP⟩, hB⟩
    refine ⟨fun v => ?_, hP⟩
    rcases mem_fullList.mp (hL v) with h | h
    · have hv : v ∈ blanks p x := mem_blanks.mpr h
      rw [hB] at hv
      exact absurd hv (Finset.notMem_empty v)
    · exact h

theorem wt_pos {a : ℝ} (ha : 0 < a) (p : ℕ) (x : V → ℕ) : 0 < wt p a x := by
  unfold wt; positivity

theorem Z_pos (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (p : ℕ)
    {a : ℝ} (ha : 0 < a) : 0 < Z G A p a :=
  sum_pos (fun x _ => wt_pos ha p x) ⟨_, allBlank_mem G A p⟩

end
end NoSpare
