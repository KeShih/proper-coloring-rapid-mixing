import Endpoint.MultiWalsh
import Endpoint.Pair

/-! # Walsh modes of a simple graph viewed as a multigraph

No two-colour tree of a simple graph contains a repeated edge. Thus the
frozen assignment is unique, and the remaining change is a relabelling
of the orientation coordinates.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical

namespace Endpoint

noncomputable section

namespace Walsh

variable {I J S T D : Type*} [Fintype I] [Fintype J]

/-- Transport a nonempty set of marked signs along a coordinate equivalence. -/
def maskEquiv (e : I ≃ J) : Mask I ≃ Mask J where
  toFun m := ⟨m.val ∘ e.symm, by
    obtain ⟨i, hi⟩ := m.property
    exact ⟨e i, by simpa using hi⟩⟩
  invFun m := ⟨m.val ∘ e, by
    obtain ⟨j, hj⟩ := m.property
    exact ⟨e.symm j, by simpa using hj⟩⟩
  left_inv m := Subtype.ext (by ext; simp)
  right_inv m := Subtype.ext (by ext; simp)

lemma row_equiv [DecidableEq I] [DecidableEq J] (e : I ≃ J) (m x : I → Bool) :
    row m x = row (m ∘ e.symm) (x ∘ e.symm) := by
  unfold row
  rw [Fintype.card_congr (Equiv.arrowCongr e (Equiv.refl Bool))]
  congr 1
  exact (Equiv.prod_comp e.symm (fun i => sign (m i) (x i))).symm

lemma extend_equiv [DecidableEq I] [DecidableEq J] [DecidableEq S] [DecidableEq T]
    (e : I ≃ J) (s : S ≃ T) (l : (I → Bool) → S) (r : (J → Bool) → T)
    (hl : ∀ x : I → Bool, s (l x) = r (x ∘ e.symm)) (m : Mask I) (z : S) :
    extend l m z = extend r (maskEquiv e m) (s z) := by
  unfold extend
  rw [sum_filter, sum_filter, ← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  refine sum_congr rfl fun x _ => ?_
  change (if l x = z then row m.val x else 0) =
    if r (x ∘ e.symm) = s z then row (m.val ∘ e.symm) (x ∘ e.symm) else 0
  rw [← hl, row_equiv e m.val x]
  simp only [EmbeddingLike.apply_eq_iff_eq]

lemma marked_equiv (e : I ≃ J) (l : I ↪ D) (r : J ↪ D)
    (hl : ∀ i, r (e i) = l i) (m : Mask I) :
    marked l m = marked r (maskEquiv e m) := by
  ext d
  simp only [marked, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e i, by simpa [maskEquiv] using hi, hl i⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e.symm j, hj, by rw [← hl, e.apply_symm_apply]⟩

end Walsh

namespace SimpleModes

variable {V : Type*} [Fintype V] [DecidableEq V]

private structure Match (G : SimpleGraph V) [DecidableRel G.Adj] (M : Multi V)
    (L : V → Finset ℕ) (σ : V → ℕ) where
  s : ↥(pinned G L univ σ) ≃ ↥(Ω M.support L)
  m : Walsh.Mode (Palette.B G L univ σ) ≃ M.Mode L σ
  val : ∀ z, (s z).val = z.val
  rows : ∀ k z, Walsh.rows (Palette.B G L univ σ) k z = M.rows L σ (m k) (s z)
  trees : ∀ k, Walsh.trees (Palette.B G L univ σ) k = M.trees L σ (m k)

section Support

variable (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
  (hs : ∀ d, M.simpleOn d)

private def fullStates : ↥(pinned M.support L univ σ) ≃ ↥(Ω M.support L) where
  toFun z := ⟨z.val, (mem_filter.mp z.property).1⟩
  invFun z := ⟨z.val, mem_filter.mpr ⟨z.property, fun _ hi => (hi (mem_univ _)).elim⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def live (hs : ∀ d, M.simpleOn d) (j : M.SupportCube L σ) :
    M.Sign L σ j ≃ M.Live L σ j where
  toFun D := ⟨D, hs D.val⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def fullModes (hs : ∀ d, M.simpleOn d) :
    Walsh.Mode (Palette.B M.support L univ σ) ≃ M.Mode L σ where
  toFun k := ⟨⟨k.1, fun _ => false⟩, Walsh.maskEquiv (live M L σ hs k.1) k.2⟩
  invFun k := ⟨k.1.1, (Walsh.maskEquiv (live M L σ hs k.1.1)).symm k.2⟩
  left_inv := by
    rintro ⟨j, m⟩
    exact congrArg (fun t => (⟨j, t⟩ : Walsh.Mode (Palette.B M.support L univ σ)))
      ((Walsh.maskEquiv (live M L σ hs j)).symm_apply_apply m)
  right_inv := by
    rintro ⟨⟨j, z⟩, m⟩
    have hz : z = fun _ => false := funext fun D => (D.property (hs _)).elim
    subst z
    exact congrArg (fun t => (⟨⟨j, fun _ => false⟩, t⟩ : M.Mode L σ))
      ((Walsh.maskEquiv (live M L σ hs j)).apply_symm_apply m)

private theorem lift_live (hs : ∀ d, M.simpleOn d) (a : M.SupportCube L σ)
    (t : M.Sign L σ a → Bool) :
    fullStates M L σ ((Palette.B M.support L univ σ).lift a t) =
      Multi.lift (⟨a, fun _ => false⟩ : M.Slice L σ) (t ∘ (live M L σ hs a).symm) := by
  let j : M.Slice L σ := ⟨a, fun _ => false⟩
  let e := live M L σ hs a
  have he : Multi.join j (t ∘ e.symm) = t := by
    funext d
    exact Multi.join_live j (t ∘ e.symm) (e d)
  apply Subtype.ext
  change Cube.orient t = Cube.orient (Multi.join j (t ∘ e.symm))
  rw [he]

private theorem rows_live (hs : ∀ d, M.simpleOn d) (a : M.SupportCube L σ)
    (t : Walsh.Mask (M.Sign L σ a)) (z : ↥(pinned M.support L univ σ)) :
    Walsh.rows (Palette.B M.support L univ σ) ⟨a,t⟩ z =
      M.rows L σ ⟨⟨a, fun _ => false⟩, Walsh.maskEquiv (live M L σ hs a) t⟩
        (fullStates M L σ z) :=
  Walsh.extend_equiv (live M L σ hs a) (fullStates M L σ)
    ((Palette.B M.support L univ σ).lift a)
    (Multi.lift (⟨a, fun _ => false⟩ : M.Slice L σ))
    (lift_live M L σ hs a) t z

private def supportMatch (hs : ∀ d, M.simpleOn d) :
    Match M.support M L σ where
  s := fullStates M L σ
  m := fullModes M L σ hs
  val _ := rfl
  trees k := Walsh.marked_equiv (live M L σ hs k.1)
    ((Palette.B M.support L univ σ).name k.1)
    (M.name L σ ⟨k.1, fun _ => false⟩) (fun _ => rfl) k.2
  rows k z := rows_live M L σ hs k.1 k.2 z

end Support

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (σ : V → ℕ)

private def matchOfEq (M : Multi V) (hs : ∀ d, M.simpleOn d) (h : M.support = G) :
    Match G M L σ := by
  subst G
  rename_i hdec
  have he : hdec = (fun i j => inferInstanceAs (Decidable (0 < M.mult i j))) :=
    Subsingleton.elim _ _
  subst hdec
  exact supportMatch M L σ hs

private def simpleMatch : Match G (Multi.ofSimple G) L σ :=
  matchOfEq G L σ _ (by
    intro d i _ j _
    simp only [Multi.ofSimple]
    split <;> simp) (Multi.support_ofSimple G)

def states : ↥(pinned G L univ σ) ≃ ↥(Ω (Multi.ofSimple G).support L) :=
  (simpleMatch G L σ).s

def modes : Walsh.Mode (Palette.B G L univ σ) ≃ (Multi.ofSimple G).Mode L σ :=
  (simpleMatch G L σ).m

theorem states_val (z) : (states G L σ z).val = z.val := (simpleMatch G L σ).val z

theorem rows_eq (k z) : Walsh.rows (Palette.B G L univ σ) k z =
    (Multi.ofSimple G).rows L σ (modes G L σ k) (states G L σ z) :=
  (simpleMatch G L σ).rows k z

theorem trees_eq (k) : Walsh.trees (Palette.B G L univ σ) k =
    (Multi.ofSimple G).trees L σ (modes G L σ k) := (simpleMatch G L σ).trees k

theorem spare_eq (i : V) : Pinning.spare G L univ σ i = (Multi.ofSimple G).spare L i := by
  unfold Pinning.spare Multi.spare Multi.degree
  rw [Multi.deg_ofSimple]
  have he : G.neighborFinset i \ univ = ∅ := by ext; simp
  simp [Pinning.residual, he]

theorem spare_eq_degree (i : V) :
    Pinning.spare G L univ σ i = ((L i).card : ℝ) - G.degree i := by
  rw [spare_eq, Multi.spare, Multi.degree_ofSimple]

end SimpleModes

end

end Endpoint
