import Endpoint.Pair

/-! # Orthogonal rows for each pair on the whole pinned state space -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V} {σ : V → ℕ}

lemma same_colors {j l : Cube.J G L s σ}
    (hp : ({j.val.2.1,j.val.2.2} : Finset ℕ) = {l.val.2.1,l.val.2.2}) :
    j.val.2 = l.val.2 := by
  have h₁ := (Cube.spec j).2
  have h₂ := (Cube.spec l).2
  have ha : j.val.2.1 ∈ ({l.val.2.1,l.val.2.2} : Finset ℕ) := hp ▸ (by simp)
  have hb : j.val.2.2 ∈ ({l.val.2.1,l.val.2.2} : Finset ℕ) := hp ▸ (by simp)
  simp only [mem_insert, mem_singleton] at ha hb
  have hc := Cube.pick_comm l.val.2.1 l.val.2.2
  apply Prod.ext <;> grind

lemma same_cube {j l : Cube.J G L s σ}
    {t : Cube.I G L s σ j → Bool} {u : Cube.I G L s σ l → Bool}
    (hp : ({j.val.2.1,j.val.2.2} : Finset ℕ) = {l.val.2.1,l.val.2.2})
    (h : Cube.orient t = Cube.orient u) : j = l := by
  have e := same_colors hp
  have ht := (Cube.canonical t (Cube.spec j).2.1).trans (Cube.spec j).2.2.2
  have hu := (Cube.canonical u (Cube.spec l).2.1).trans (Cube.spec l).2.2.2
  exact Subtype.ext (Prod.ext (ht.symm.trans (by rw [h, e]; exact hu)) e)

lemma injective_lift (j : Cube.J G L s σ) :
    Function.Injective ((B G L s σ).lift j) := by
  intro t u h
  have e : Cube.orient t = Cube.orient u := congrArg Subtype.val h
  funext D
  obtain ⟨i, hi⟩ := (Cube.act D).ne
  have h' := congrFun e i
  rw [Cube.inside t D hi, Cube.inside u D hi] at h'
  have hab := (Cube.spec j).2.1
  rcases ((Cube.act D).2.2.1 _ hi).1 with hi|hi <;>
    cases ht : t D <;> cases hu : u D <;>
    simp [ht, hu, hi, hab, Ne.symm hab] at h' ⊢

theorem orthogonal {k l : Walsh.Mode (B G L s σ)} (hp : pair k = pair l) :
    (∑ x, Walsh.rows (B G L s σ) k x * Walsh.rows (B G L s σ) l x) =
      if k = l then (1 : ℝ) else 0 := by
  obtain ⟨j,T⟩ := k
  obtain ⟨m,U⟩ := l
  let b := B G L s σ
  change coeff (Walsh.extend (b.lift j)) (Walsh.extend (b.lift m) U) T = _
  rw [Walsh.coeff_extend]
  by_cases h : j = m
  · subst m
    have hh (x : b.I j → Bool) :
        Walsh.extend (b.lift j) U (b.lift j x) = Walsh.row U.val x := by
      simp [Walsh.extend, (injective_lift j).eq_iff, b, sum_filter]
    unfold coeff
    simp_rw [hh]
    rw [Walsh.orthogonal]
    simp [Subtype.val_inj]
  · have hh (x : b.I j → Bool) :
        Walsh.extend (b.lift m) U (b.lift j x) = 0 := by
      apply sum_eq_zero
      intro y hy
      have e : Cube.orient x = Cube.orient y :=
        congrArg Subtype.val (mem_filter.mp hy).2.symm
      exact (h (same_cube (j := j) (l := m) hp e)).elim
    have hn : (⟨j,T⟩ : Walsh.Mode b) ≠ ⟨m,U⟩ := fun e => h (congrArg Sigma.fst e)
    simp only [coeff, hh, mul_zero, sum_const_zero, if_neg hn]

end

end Endpoint.Palette
