import GroupLift

/-!
# The pinned two-center obstruction at the equality case

There are two central groups and t other groups. Each center has its
own t pinned leaves and one edge to the other center. The only unfixed
sites are the two centers. Colors are pairs of a group tag and an index.
-/

namespace Rising.Groups

abbrev Tag (t : ℕ) := Bool ⊕ Fin t
abbrev Palette (t r : ℕ) := Tag t × Fin r

variable {t r : ℕ}

def legal (x : Bool → Palette t r) : Prop :=
  (∀ v j, (x v).1 ≠ Sum.inr j) ∧
  x false ≠ x true ∧
  ∀ b, ¬ ((x false).1 = .inl b ∧ (x true).1 = .inl b)

def updateOne (x y : Bool → Palette t r) : Prop :=
  legal x ∧ legal y ∧ (x false = y false ∨ x true = y true)

def label (a : Tag t) : Bool := Sum.elim id (fun _ => false) a
def pairLabel (x : Bool → Palette t r) := (label (x false).1,label (x true).1)

theorem label_fixed {x : Bool → Palette t r} (hx : legal x) (b : Bool) :
    (x b).1 = .inl (label (x b).1) := by
  cases e : (x b).1 with
  | inl c => rfl
  | inr j => exact (hx.1 b j e).elim

theorem different_tags {x : Bool → Palette t r} (hx : legal x) :
    (pairLabel x).1 ≠ (pairLabel x).2 := by
  intro e
  apply hx.2.2 (label (x false).1)
  refine ⟨label_fixed hx _,?_⟩
  exact (label_fixed hx _).trans (congrArg Sum.inl e.symm)

theorem update_step {x y : Bool → Palette t r} (h : updateOne x y) :
    step (pairLabel x) (pairLabel y) := by
  refine ⟨different_tags h.1, different_tags h.2.1,?_⟩
  rcases h.2.2 with e|e
  · exact Or.inl (congrArg (fun z : Palette t r => label z.1) e)
  · exact Or.inr (congrArg (fun z : Palette t r => label z.1) e)

theorem pinned_obstruction (t r : ℕ) (hr : 2 ≤ r) :
    Fintype.card (Palette t r) = r*((t+1)+1) ∧
    ∃ x y : Bool → Palette t r, legal x ∧ legal y ∧
      ¬ Relation.ReflTransGen updateOne x y := by
  constructor
  · simp [Palette,Tag]
    ring
  let i : Fin r := ⟨0,by omega⟩
  let x : Bool → Palette t r := fun b => (.inl b,i)
  let y : Bool → Palette t r := fun b => (.inl (!b),i)
  have hx : legal x := by simp [legal,x]
  have hy : legal y := by simp [legal,y]
  refine ⟨x,y,hx,hy,fun h => endpoint_obstruction ?_⟩
  have proj (a b : Bool → Palette t r) (p : Relation.ReflTransGen updateOne a b) :
      Relation.ReflTransGen step (pairLabel a) (pairLabel b) := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (update_step e)
  exact proj x y h

end Rising.Groups
