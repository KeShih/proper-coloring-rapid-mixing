import Endpoint.ActualLikelihoodFactor
import Endpoint.External.RouteDefs

/-! # Projection through a recorded history and two-color flips -/

open Finset ColoringFiveQuarters Endpoint.External.Route

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (h : Record S V C t)

omit [Fintype V] [Fintype C] [DecidableEq C] in
private lemma projected_hit (a : Fin t → V) (e : Trace V C t) (σ : V → C)
    (ha : Function.Injective a) (r : Fin t) (hr : e r ≠ none) :
    project d a e σ (a r) = d := by
  induction t generalizing σ with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    rw [project]
    cases r using Fin.cases with
    | zero =>
      rw [projected_off d (Fin.tail a) (Fin.tail e) (fun l _ => ha.ne (Fin.succ_ne_zero l))]
      cases he : e 0 with
      | none => contradiction
      | some y => simp [outcome, Erasure.project, recolor]
    | succ r =>
      exact ih (Fin.tail a) (Fin.tail e) _ (ha.comp (Fin.succ_injective _)) r hr

theorem projected_log (σ : V → C) (k : V) :
    project d (schedule j h) h.2 σ k =
      if k ∈ (A.reportLog d j h).erased then d else σ k := by
  split
  · rename_i hk
    obtain ⟨r,hr,rfl⟩ := (A.erased_iff d j h k).mp hk
    exact projected_hit d (schedule j h) h.2 σ (j.injective.comp h.1.injective) r hr
  · rename_i hk
    exact projected_off d (schedule j h) h.2
      (fun r hr he => hk ((A.erased_iff d j h k).mpr ⟨r,hr,he⟩)) σ

/-- Changes on erased coordinates do not affect the projected opposite coloring. -/
theorem projected_pairFlip (α β : C) (T : Finset V) (x y : V → C)
    (hT : Disjoint T (A.reportLog d j h).erased)
    (hy : ∀ k ∉ (A.reportLog d j h).erased, y k = pairFlip α β T x k) :
    project d (schedule j h) h.2 y =
      pairFlip α β T (project d (schedule j h) h.2 x) := by
  funext k
  by_cases he : k ∈ (A.reportLog d j h).erased
  · rw [pairFlip_of_not_mem (disjoint_left.mp hT.symm he), A.projected_log d j h y k,
      A.projected_log d j h x k, if_pos he, if_pos he]
  · simp only [pairFlip, A.projected_log d j h, if_neg he]
    exact hy k he

/-- Every legal terminal coloring has a witness in the original branch. -/
theorem projected_witness (hm : A.mass d (schedule j h) h.2 ≠ 0)
    (σ : V → C) (hσ : σ ∈ (A.endFrame d j h).space) :
    ∃ x ∈ A.space, A.path d (schedule j h) h.2 x ≠ 0 ∧ project d (schedule j h) h.2 x = σ := by
  have hp := A.cov_product_ne_zero d _ _ hm
  by_contra hn
  apply hp
  have he := A.branch d (schedule j h) h.2 (fun τ => if τ = σ then 1 else 0)
  unfold endFrame at hσ
  rw [sum_ite_eq', if_pos hσ, mul_one] at he
  refine he.symm.trans (sum_eq_zero ?_)
  intro x hx
  by_cases ht : project d (schedule j h) h.2 x = σ
  · have hz : A.path d (schedule j h) h.2 x = 0 := by
      by_contra ha
      exact hn ⟨x,hx,ha,ht⟩
    rw [hz,zero_mul]
  · simp [ht]

theorem erased_color (hm : A.mass d (schedule j h) h.2 ≠ 0)
    (σ : V → C) (hσ : σ ∈ (A.endFrame d j h).space)
    (k : V) (hk : k ∈ (A.reportLog d j h).erased) : σ k = d := by
  obtain ⟨x,_,_,rfl⟩ := A.projected_witness d j h hm σ hσ
  rw [A.projected_log d j h x k, if_pos hk]

end Endpoint.History.Frame
