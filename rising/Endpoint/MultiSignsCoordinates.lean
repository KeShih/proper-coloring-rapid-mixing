import Endpoint.MultiSignsRestriction
import Endpoint.MultiSignsRates

/-! # Choosing and orienting the distinguished coordinates -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Walsh Endpoint.Identify
open scoped Classical

namespace Endpoint.Multi.Signs

noncomputable section

universe u

variable {V I J : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {M : Multi V} {L : V → Finset ℕ} {σ : V → ℕ}
  {w : V → ℝ} {a b : ℕ} {x y : V} {f P : ↥(Ω M.support L) → ℝ}
  {n : I → Finset V} {u : (I → Bool) → ↥(Ω M.support L)}

/-- Relabel the coordinates and place the origin at the prescribed state. -/
def coords (e : J ≃ I) (r : I → Bool) : (J → Bool) ≃ (I → Bool) where
  toFun t i := t (e.symm i) ^^ r i
  invFun t j := t (e j) ^^ r (e j)
  left_inv t := by funext j; simp
  right_inv t := by funext i; simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] theorem origin (e : J ≃ I) (r : I → Bool) : coords e r (fun _ => false) = r := by
  funext i
  simp [coords]

omit [Fintype I] [Fintype J] in
theorem coords_turn (e : J ≃ I) (r : I → Bool) (t : J → Bool) (j : J) :
    coords e r (turn j t) = turn (e j) (coords e r t) := by
  funext i
  by_cases h : i = e j
  · subst i
    simp [turn,coords]
  · have h' : e.symm i ≠ j := fun he => h ((e.symm_apply_eq.mp he))
    simp [turn,coords,h,h']

omit [Fintype I] [Fintype J] in
theorem Model.coords (m : Model M L a b id n u) (e : J ≃ I) (r : I → Bool) :
    Model M L a b id (n ∘ e) (u ∘ coords e r) := by
  refine ⟨m.inj.comp e.injective,?_,?_⟩
  · intro t D
    rw [Function.comp_apply,m.active]
    exact ⟨fun ⟨i,hi⟩ => ⟨e.symm i,by simpa using hi⟩,fun ⟨j,hj⟩ => ⟨e j,hj⟩⟩
  · intro t i d hd j
    simp only [Function.comp_apply,coords_turn]
    exact m.flip _ (e i) d hd j

omit [Fintype I] in
theorem Model.has (m : Model M L a b id n u) (t : I → Bool) (D : Finset V) :
    M.Active L (u t).val a b D ↔ ∃ i, n i = D := by
  simpa using m.active t D

omit [Fintype I] in
theorem Model.nonempty (m : Model M L a b id n u) (i : I) : (n i).Nonempty :=
  ((M.active_iff ..).mp ((m.has (fun _ => false) (n i)).mpr ⟨i,rfl⟩)).1.ne

omit [Fintype I] in
theorem Model.unique (m : Model M L a b id n u) {i j : I} {v : V}
    (hi : v ∈ n i) (hj : v ∈ n j) : i = j := by
  have ha (d : I) := ((M.active_iff ..).mp ((m.has (fun _ => false) _).mpr ⟨d,rfl⟩)).1
  exact m.inj (Subset.antisymm ((ha i).sub (ha j) hi hj) ((ha j).sub (ha i) hj hi))

omit [Fintype I] in
theorem Model.at_turn (m : Model M L a b id n u) (t : I → Bool) (i : I) (v : V) :
    (u (turn i t)).val v =
      if v ∈ n i then Equiv.swap a b ((u t).val v) else (u t).val v :=
  m.flip t i (n i) rfl v

/-- A function unchanged by every coordinate flip is constant. -/
theorem constant {C : Type*} (g : (I → Bool) → C)
    (hg : ∀ t i, g (turn i t) = g t) (t : I → Bool) : g t = g (fun _ => false) := by
  suffices ∀ S : Finset I, ∀ t : I → Bool, (∀ i, t i = true → i ∈ S) →
      g t = g (fun _ => false) from this univ t (fun _ _ => mem_univ _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro t ht
    exact congrArg g (funext fun i => Bool.eq_false_iff.mpr fun h => notMem_empty i (ht i h))
  | @insert i S _ ih =>
    intro t ht
    cases h : t i with
    | false =>
      apply ih
      intro j hj
      exact (mem_insert.mp (ht j hj)).resolve_left (by rintro rfl; simp [h] at hj)
    | true =>
      rw [← hg t i]
      apply ih
      intro j hj
      by_cases hji : j = i
      · simp [turn,hji,h] at hj
      · exact (mem_insert.mp (ht j (by simpa [turn,hji] using hj))).resolve_left hji

theorem Model.fixed (m : Model M L a b id n u) (hx : ∀ i, x ∉ n i) (t : I → Bool) :
    (u t).val x = (u (fun _ => false)).val x := by
  refine constant (fun s => (u s).val x) (fun s i => ?_) t
  rw [m.at_turn,if_neg (hx i)]

theorem Model.depends (m : Model M L a b id n u) {i : I} (hx : x ∈ n i) (t : I → Bool) :
    (u t).val x = if t i then Equiv.swap a b ((u (fun _ => false)).val x)
      else (u (fun _ => false)).val x := by
  let g := fun t => if t i then Equiv.swap a b ((u t).val x) else (u t).val x
  have h : g t = g (fun _ => false) := by
    apply constant
    intro s j
    unfold g
    rw [m.at_turn]
    by_cases he : i = j
    · subst j
      cases hi : s i <;> simp [turn,hx,hi]
    · have hn : x ∉ n j := fun hj => he (m.unique hx hj)
      simp [turn,he,hn]
  unfold g at h
  cases hi : t i <;> simp [hi] at h ⊢
  · exact h
  · rw [← h,Equiv.swap_apply_self]

omit [Fintype I] in
theorem Model.changed (m : Model M L a b id n u) (hab : a ≠ b)
    {i : I} (hx : x ∈ n i) (t : I → Bool) :
    Equiv.swap a b ((u t).val x) ≠ (u t).val x := by
  rcases (((m.has t _).mpr ⟨i,rfl⟩).2.1 x hx).1 with ha|hb
  · rw [ha,Equiv.swap_apply_left]; exact hab.symm
  · rw [hb,Equiv.swap_apply_right]; exact hab

theorem Model.base (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    (t : I → Bool) :
    M.doubleAction L σ w {a,b} f (u t) = Identify.action (rate w n) (fun s => f (u s)) t :=
  m.action c.hab c.pick Function.injective_id (fun _ => rfl) σ f t

theorem Model.charge (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    (z : V) (t : I → Bool) :
    charged M L σ w {a,b} f z (u t) = Identify.action (winner w n z) (fun s => f (u s)) t :=
  m.winning c.hab c.pick Function.injective_id (fun _ => rfl) c.hg z z (fun _ => Iff.rfl) σ f t

/-- The slice inequality in any chosen coordinates. -/
def Bound (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ) (a b : ℕ) (w : V → ℝ)
    (x y : V) (f P : ↥(Ω M.support L) → ℝ) (u : (I → Bool) → ↥(Ω M.support L)) : Prop :=
  (∑ t, P (u t)) ≤ ∑ t, ((charged M L σ w {a,b} f x (u t)) ^ 2 +
      (charged M L σ w {a,b} f y (u t)) ^ 2)

theorem Bound.symm (h : Bound M L σ a b w y x f P u) : Bound M L σ a b w x y f P u := by
  unfold Bound at *
  simpa only [add_comm] using h

theorem Bound.reindex (e : (J → Bool) ≃ (I → Bool))
    (h : Bound M L σ a b w x y f P (u ∘ e)) : Bound M L σ a b w x y f P u := by
  unfold Bound at *
  rw [← e.sum_comp (fun t => P (u t)),← e.sum_comp (fun t =>
    (charged M L σ w {a,b} f x (u t)) ^ 2 + (charged M L σ w {a,b} f y (u t)) ^ 2)]
  exact h

end

end Endpoint.Multi.Signs
