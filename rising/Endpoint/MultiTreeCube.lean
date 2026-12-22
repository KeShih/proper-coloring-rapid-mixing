import Endpoint.MultiTree

/-! # Orientation cubes for loopless multigraphs

In the support graph's canonical cubes, fix the signs of exactly those
components having a repeated edge. All other signs remain independent.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (M : Multi V) (L : V → Finset C) (σ : V → C)

/-- In a support component this criterion excludes parallel edges. -/
def simpleOn (d : Finset V) : Prop := ∀ i ∈ d, ∀ j ∈ d, M.mult i j ≤ 1

/-- Directed inversions of actual multigraph trees. -/
def inversions : Finset ((V → C) × (V → C)) :=
  (Pinning.inversions M.support L univ σ).filter fun e => M.simpleOn (changed univ e.1 e.2)

abbrev SupportCube := Cube.J M.support L univ σ

abbrev Sign (j : M.SupportCube L σ) := Cube.I M.support L univ σ j
abbrev Live (j : M.SupportCube L σ) := {D : M.Sign L σ j // M.simpleOn D.val}
abbrev Frozen (j : M.SupportCube L σ) := {D : M.Sign L σ j // ¬M.simpleOn D.val}

/-- Fixing the signs at repeated edges selects one multigraph cube. -/
abbrev Slice := Σ j : M.SupportCube L σ, M.Frozen L σ j → Bool
abbrev Direction (j : M.Slice L σ) := M.Live L σ j.1

variable {M L σ}

/-- Split the support orientations into frozen and active signs. -/
def split (j : M.SupportCube L σ) :
    (M.Sign L σ j → Bool) ≃ (M.Frozen L σ j → Bool) × (M.Live L σ j → Bool) where
  toFun t := (fun D => t D.val, fun D => t D.val)
  invFun z D := if h : M.simpleOn D.val then z.2 ⟨D,h⟩ else z.1 ⟨D,h⟩
  left_inv t := by funext D; dsimp; split <;> rfl
  right_inv z := by
    ext D
    · simp [D.property]
    · simp [D.property]

def join (j : M.Slice L σ) (t : M.Direction L σ j → Bool) : M.Sign L σ j.1 → Bool :=
  (split j.1).symm (j.2,t)

lemma join_live (j : M.Slice L σ) (t : M.Direction L σ j → Bool)
    (D : M.Direction L σ j) : join j t D.val = t D := by
  simp [join,split,D.property]

lemma join_frozen (j : M.Slice L σ) (t : M.Direction L σ j → Bool)
    (D : M.Frozen L σ j.1) : join j t D.val = j.2 D := by
  simp [join,split,D.property]

/-- The full live set makes the auxiliary exterior coloring immaterial. -/
def lift (j : M.Slice L σ) (t : M.Direction L σ j → Bool) : ↥(Ω M.support L) :=
  ⟨Cube.orient (join j t), (mem_filter.mp (Cube.legal (Cube.spec j.1).1 (join j t))).1⟩

lemma active_lift_iff (j : M.Slice L σ) (t : M.Direction L σ j → Bool) (d : Finset V) :
    M.Active L (lift j t).val j.1.val.2.1 j.1.val.2.2 d ↔
      ∃ D : M.Direction L σ j, D.val.val = d := by
  rw [M.active_iff, ← Cube.mem_trees]
  change d ∈ Cube.trees M.support L univ (Cube.orient (join j t)) _ _ ∧ _ ↔ _
  rw [Cube.stable]
  constructor
  · rintro ⟨hd,he⟩
    exact ⟨⟨⟨d,hd⟩,he⟩,rfl⟩
  · rintro ⟨D,rfl⟩
    exact ⟨D.val.property,D.property⟩

lemma join_toggle (j : M.Slice L σ) (t : M.Direction L σ j → Bool)
    (D : M.Direction L σ j) :
    join j (Function.update t D (!t D)) = Cube.toggle (join j t) D.val := by
  funext E
  by_cases he : M.simpleOn E.val
  · let F : M.Direction L σ j := ⟨E,he⟩
    change join j _ F.val = Cube.toggle _ _ F.val
    rw [join_live, Cube.toggle, join_live]
    by_cases hf : F = D
    · rw [hf]; simp
    · have hne : F.val ≠ D.val := fun h => hf (Subtype.ext h)
      rw [Function.update_of_ne hf, Function.update_of_ne hne, join_live]
  · let F : M.Frozen L σ j.1 := ⟨E,he⟩
    have hne : F.val ≠ D.val := by
      intro h
      exact F.property (h.symm ▸ D.property)
    change join j _ F.val = Cube.toggle _ _ F.val
    rw [join_frozen,Cube.toggle,Function.update_of_ne hne, join_frozen]

variable (M L σ)

abbrev Move := Σ j : M.Slice L σ, M.Direction L σ j × (M.Direction L σ j → Bool)

variable {M L σ}

def toSupport (p : M.Move L σ) : Cube.Edge M.support L univ σ :=
  ⟨p.1.1,p.2.1.val,join p.1 p.2.2⟩

def ofSupport (p : Cube.Edge M.support L univ σ) (hp : M.simpleOn p.2.1.val) :
    M.Move L σ :=
  ⟨⟨p.1,(split p.1 p.2.2).1⟩,⟨p.2.1,hp⟩,(split p.1 p.2.2).2⟩

lemma ofSupport_toSupport (p : M.Move L σ) :
    ofSupport (toSupport p) p.2.1.property = p := by
  rcases p with ⟨⟨j,z⟩,D,t⟩
  exact congrArg (fun u : (M.Frozen L σ j → Bool) × (M.Live L σ j → Bool) =>
    (⟨⟨j,u.1⟩,D,u.2⟩ : M.Move L σ)) ((split j).apply_symm_apply (z,t))

lemma toSupport_ofSupport (p : Cube.Edge M.support L univ σ) (hp : M.simpleOn p.2.1.val) :
    toSupport (ofSupport p hp) = p := by
  exact congrArg (fun t => (⟨p.1,p.2.1,t⟩ : Cube.Edge M.support L univ σ))
    ((split p.1).symm_apply_apply p.2.2)

lemma toSupport_inj : Function.Injective (toSupport (M := M) (L := L) (σ := σ)) := by
  intro p q h
  have aux : ∀ (a b : Cube.Edge M.support L univ σ) (ha : M.simpleOn a.2.1.val)
      (hb : M.simpleOn b.2.1.val), a = b → ofSupport a ha = ofSupport b hb := by
    rintro a b ha hb rfl
    rfl
  exact (ofSupport_toSupport p).symm.trans
    ((aux _ _ _ _ h).trans (ofSupport_toSupport q))

def edge (p : M.Move L σ) : (V → C) × (V → C) :=
  ((lift p.1 p.2.2).val,(lift p.1 (Function.update p.2.2 p.2.1 (!p.2.2 p.2.1))).val)

lemma edge_eq (p : M.Move L σ) : edge p = Cube.edge (toSupport p) := by
  exact Prod.ext rfl (congrArg Cube.orient (join_toggle p.1 p.2.2 p.2.1))

lemma edge_changed (p : M.Move L σ) :
    changed univ (edge p).1 (edge p).2 = p.2.1.val.val := by
  rw [edge_eq,Cube.edge_changed]
  rfl

lemma edge_mem (p : M.Move L σ) : edge p ∈ M.inversions L σ := by
  rw [inversions,mem_filter,edge_changed,edge_eq]
  exact ⟨Cube.edge_mem _,p.2.1.property⟩

lemma edge_inj : Function.Injective (edge (M := M) (L := L) (σ := σ)) := by
  intro p q h
  rw [edge_eq,edge_eq] at h
  exact toSupport_inj (Cube.edge_inj h)

lemma edge_surj {e} (he : e ∈ M.inversions L σ) : ∃ p : M.Move L σ, edge p = e := by
  obtain ⟨he,hf⟩ := mem_filter.mp he
  obtain ⟨p,rfl⟩ := Cube.edge_surj he
  rw [Cube.edge_changed] at hf
  exact ⟨ofSupport p hf,(edge_eq _).trans (by rw [toSupport_ofSupport])⟩

/-- Every directed multigraph inversion is represented once, with its
component and both endpoints unchanged. -/
def moveEquiv (M : Multi V) (L : V → Finset C) (σ : V → C) :
    M.Move L σ ≃ ↥(M.inversions L σ) :=
  Equiv.ofBijective (fun p => ⟨edge p,edge_mem p⟩)
    ⟨fun _ _ h => edge_inj (congrArg Subtype.val h), fun e => by
      obtain ⟨p,hp⟩ := edge_surj e.property
      exact ⟨p,Subtype.ext hp⟩⟩

theorem sum_edge (M : Multi V) (L : V → Finset C) (σ : V → C)
    (F : (V → C) × (V → C) → ℝ) (d : Finset V) :
    (∑ e ∈ M.inversions L σ with changed univ e.1 e.2 = d, F e) =
      ∑ j : M.Slice L σ, ∑ D : M.Direction L σ j with D.val.val = d,
        ∑ t : M.Direction L σ j → Bool, F (edge (M := M) (L := L) (σ := σ) ⟨j,D,t⟩) := by
  have h : (∑ p : M.Move L σ with p.2.1.val.val = d, F (edge p)) =
      ∑ e ∈ M.inversions L σ with changed univ e.1 e.2 = d, F e := by
    refine sum_bij (fun p _ => edge p) ?_ (fun _ _ _ _ h => edge_inj h) ?_ (fun _ _ => rfl)
    · intro p hp
      exact mem_filter.mpr ⟨edge_mem p,(edge_changed p).trans (mem_filter.mp hp).2⟩
    · intro e he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp he
      obtain ⟨p,rfl⟩ := edge_surj h₁
      exact ⟨p,mem_filter.mpr ⟨mem_univ _,(edge_changed p).symm.trans h₂⟩,rfl⟩
  rw [← h, sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun D _ => ?_
  by_cases hd : D.val.val = d <;> simp [hd]

@[simp] theorem inversions_ofSimple (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (σ : V → C) :
    (ofSimple G).inversions L σ = Pinning.inversions G L univ σ := by
  ext e
  have h (d : Finset V) : (ofSimple G).simpleOn d := by
    intro i _ j _
    simp only [ofSimple]
    split <;> simp
  rw [inversions,mem_filter, and_iff_left (h _),Pinning.mem_inversions,Pinning.mem_inversions]
  simp only [pinned,mem_filter,mem_Ω_iff,support_ofSimple]

end

end Endpoint.Multi
