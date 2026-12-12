import Endpoint.MultiSignsSlices
import Endpoint.MultiSignsGraph

/-! # The operator on a restricted family of orientations -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Walsh Endpoint.Identify
open scoped Classical

namespace Endpoint.Multi.Signs

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
    {a b : ℕ} {x y : V} {M : Multi V} {L : V → Finset ℕ} {σ : V → ℕ} {w : V → ℝ}

/-- Identifying two vertices retains the components avoiding both and
merges distinct active components meeting the two sites. -/
def merged (x y : V) (P : Finset V → Prop) (D : Finset V) : Prop :=
  (P D ∧ x ∉ D ∧ y ∉ D) ∨
    ∃ A B, P A ∧ P B ∧ x ∈ A ∧ y ∈ B ∧ A ≠ B ∧ D = A ∪ B

omit [Fintype V] in
theorem merged.symm {P : Finset V → Prop} {D : Finset V} (h : merged x y P D) :
    merged y x P D := by
  rcases h with ⟨hd,hx,hy⟩|⟨A,B,hA,hB,hx,hy,hn,he⟩
  · exact .inl ⟨hd,hy,hx⟩
  · exact .inr ⟨B,A,hB,hA,hy,hx,hn.symm,he.trans (union_comm ..)⟩

omit [Fintype V] in
theorem merged.congr {P Q : Finset V → Prop} (h : ∀ D, P D ↔ Q D) (D : Finset V) :
    merged x y P D ↔ merged x y Q D := by
  rw [funext fun E => propext (h E)]

lemma expanded {P : Finset V → Prop} {D : Finset V} (h : x ≠ y)
    (hd : merged x y P D) : ∃ d, expand h d = D := by
  have hxy : x ∈ D ↔ y ∈ D := by
    rcases hd with ⟨_,hx,hy⟩|⟨A,B,_,_,hx,hy,_,rfl⟩
    · simp [hx,hy]
    · simp [hx,hy]
  refine ⟨univ.filter fun i => i.val ∈ D, ?_⟩
  ext i
  by_cases hi : i = y
  · subst i
    simpa using hxy
  · simp [merge,hi]

/-- The oriented equal states are parametrized by a cube. Its coordinates
are named by the old vertex sets represented by their components. -/
structure Restriction {I : Type u} [DecidableEq I] (M : Multi V) (L : V → Finset ℕ)
    (a b : ℕ) (x y : V) (n : I → Finset V) (u : (I → Bool) → ↥(Ω M.support L)) : Prop where
  eq : ∀ t, (u t).val x = (u t).val y
  inj : Function.Injective n
  active : ∀ t D, merged x y (M.Active L (u t).val a b) D ↔ ∃ i, n i = D
  flip : ∀ t i j, (u (turn i t)).val j =
    if j ∈ n i then Equiv.swap a b ((u t).val j) else (u t).val j

/-- A loss vanishes on unequal states. On any family parametrizing one
contracted cube, its two terms are evaluated by the labelled Walsh operator. -/
structure Comparison (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
    (a b : ℕ) (w : V → ℝ) (x y : V) (f P : ↥(Ω M.support L) → ℝ) : Prop where
  hab : a ≠ b
  pick : Cube.pick a b = a
  hw : ∀ i, 0 < w i
  hg : Palette.Generic w
  off : ∀ s, s.val x ≠ s.val y → P s = 0
  on : ∀ {I : Type u} [Fintype I] [DecidableEq I] {n : I → Finset V} {u : (I → Bool) → ↥(Ω M.support L)},
    Restriction M L a b x y n u → ∀ z, z = x ∨ z = y → ∀ t,
      P (u t) =
        2 * (M.doubleAction L σ w {a,b} f (u t) -
          action (rate w n) (fun s => f (u s)) t) ^ 2 +
        2 * (action (winner w n z) (fun s => f (u s)) t) ^ 2

theorem Comparison.symm {f P : ↥(Ω M.support L) → ℝ} (c : Comparison M L σ a b w x y f P) :
    Comparison M L σ a b w y x f P := by
  refine ⟨c.hab,c.pick,c.hw,c.hg,fun s h => c.off s h.symm,?_⟩
  intro I _ _ n u m z hz
  apply c.on _ z hz.symm
  exact ⟨fun t => (m.eq t).symm,m.inj,fun t D =>
    (show merged x y (M.Active L (u t).val a b) D ↔ _ from
      ⟨fun h => (m.active t D).mp h.symm,fun h => ((m.active t D).mpr h).symm⟩),m.flip⟩

theorem comparison (h : x ≠ y) (hxy : ¬ M.support.Adj x y)
    (hab : a ≠ b) (hpick : Cube.pick a b = a) (hw : ∀ i, 0 < w i) (hg : Palette.Generic w)
    (τ : {i : V // i ≠ y} → ℕ) (g : (V → ℕ) → ℝ)
    (P : ↥(Ω M.support L) → ℝ) (hoff : ∀ s, s.val x ≠ s.val y → P s = 0)
    (hon : ∀ t, P (contractPull h hxy L t) = loss h hxy L σ τ w {a,b} g t) :
    Comparison M L σ a b w x y (fun s => g s.val) P := by
  refine ⟨hab,hpick,hw,hg,hoff,?_⟩
  intro I _ _ n u m z hz t
  choose v hv using fun t => (contractPull_range h hxy L (u t)).mpr (m.eq t)
  have hm : Model (M.contract h hxy) (contractList h L) a b (expand h) n v := by
    refine ⟨m.inj,?_,?_⟩
    · intro s D
      rw [← m.active,← hv]
      constructor
      · rintro ⟨d,hd,rfl⟩
        exact (active_expand_iff_all h hxy (L := L) (v s).val a b d).mp hd
      · intro hd
        obtain ⟨d,rfl⟩ := expanded h hd
        exact ⟨d,(active_expand_iff_all h hxy (L := L) (v s).val a b d).mpr hd,rfl⟩
    · intro s i d hd j
      have hu := m.flip s i j.val
      rw [← hv,← hv,← hd] at hu
      simpa [contractPull] using hu
  let f := fun s : ↥(Ω M.support L) => g s.val
  let F := fun t => f (contractPull h hxy L t)
  have hmass (d) := (sum_contractMass h w d).symm
  have hz' (d) : z ∈ expand h d ↔ (⟨x,h⟩ : {i : V // i ≠ y}) ∈ d := by
    rcases hz with rfl|rfl <;> simp
  have ha := hm.action hab hpick (expand_injective h) hmass τ F t
  have hb := hm.winning hab hpick (expand_injective h) hmass (generic_contractMass h hg)
    ⟨x,h⟩ z hz' τ F t
  have he : (fun s => F (v s)) = fun s => f (u s) := funext fun s => congrArg f (hv s)
  rw [← hv t,hon,loss,charged]
  change 2 * ((M.contract h hxy).doubleAction (contractList h L) τ (contractMass h w) {a,b}
    F (v t) - M.doubleAction L σ w {a,b} f (contractPull h hxy L (v t))) ^ 2 +
    2 * (charged (M.contract h hxy) (contractList h L) τ (contractMass h w) {a,b} F
      ⟨x,h⟩ (v t)) ^ 2 = _
  rw [charged,ha,hb,he,sub_sq_comm]

end

end Endpoint.Multi.Signs
