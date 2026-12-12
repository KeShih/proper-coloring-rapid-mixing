import Endpoint.ActualLikelihoodFactor

/-! # Recorded positive prescriptions prevent later erasure -/

open Finset ColoringFiveQuarters

namespace Endpoint.History.Frame

open ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (h : Record S V C t)

private lemma event_live_possible (v : V) (z : Index V C) (he : A.eventMass v (some z) ≠ 0) :
    A.live v ∧ A.possible v z := by
  have hl : A.live v := by
    by_contra hn
    exact he (by simp [eventMass,finE,prob,hn])
  refine ⟨hl,?_⟩
  by_contra hp
  apply he
  unfold eventMass finE
  rw [sum_eq_zero,zero_div]
  intro σ hσ
  simp only [prob,if_pos hl]
  exact of_not_not fun hz => hp ⟨σ,hσ,hz⟩

private lemma real_adj (hm : A.mass d (schedule j h) h.2 ≠ 0) (p : Free h)
    (v : V) (hv : v ∉ (A.reportLog d j h).erased) (ha : A.graph.Adj (j p.val) v) :
    (A.endFrame d j h).graph.Adj (j p.val) v := by
  have hf := A.cov_product_ne_zero d _ _ hm
  rw [endFrame,A.finish_adj d hf]
  refine ⟨ha, fun l he => ⟨?_,?_⟩⟩
  · exact fun e => p.property ⟨l,j.injective e.symm⟩
  · exact fun e => hv ((A.erased_iff d j h v).mpr ⟨l,he,e.symm⟩)

private lemma last_not_require (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : A.mass d (schedule j h) h.2 ≠ 0) (p : Free h) (z : Index V C)
    (he : (A.endFrame d j h).eventMass (j p.val) (some z) ≠ 0)
    (v : V) (hv : v = j p.val ∨
      ((A.endFrame d j h).next (j p.val) d (some z)).live v)
    (hp : v ∉ (A.reportLog d j h).erased) (c : C) :
    tests z v ≠ .require c := by
  let B := A.endFrame d j h
  obtain ⟨hl,hz⟩ := B.event_live_possible (j p.val) z he
  intro ht
  have hj : A.graph.Adj (j p.val) v := by
    by_contra hn
    have hout : v ∉ B.original (j p.val) := by
      unfold B endFrame
      rw [original_finish,horig,SimpleGraph.mem_neighborFinset]
      exact hn
    obtain ⟨σ,_,hσ⟩ := hz
    have ha := ReportLaw.outside (B.original (j p.val)) (B.memo (j p.val)) B.graph B.palette
      (j p.val) (y := z) (σ := σ) hσ hout
    rw [ha] at ht
    contradiction
  rcases hv with rfl | hv
  · exact hj.ne rfl
  · rw [next,dif_pos ⟨hl,hz⟩] at hv
    exact hv.2.2 (A.real_adj d j h hm p v hp hj) ⟨c,ht⟩

theorem erased_or_live_not_require (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : A.mass d (schedule j h) h.2 ≠ 0)
    (i : V) (hi : i ∈ (A.reportLog d j h).erased)
    (v : V) (hv : v ∈ (A.reportLog d j h).erased ∨ (A.endFrame d j h).live v)
    (hp : v ∉ (A.reportLog d j h).past i) (c : C) :
    tests ((A.reportLog d j h).report i) v ≠ .require c := by
  induction t with
  | zero => simp [reportLog] at hi
  | succ n ih =>
    obtain ⟨⟨u,p,e⟩,rfl⟩ := snocEquiv.surjective h
    rw [show snocEquiv ⟨u,p,e⟩ = snoc u p e from rfl] at hm hi hv hp ⊢
    rw [mass_snoc] at hm
    have hpre := left_ne_zero_of_mul hm
    have he := right_ne_zero_of_mul hm
    rw [endFrame_snoc] at hv
    rw [log_snoc] at hi hv hp ⊢
    cases e with
    | none => exact ih u hpre hi hv hp
    | some z =>
      simp only [Option.elim, ReportLog.add, mem_insert] at hi hv hp ⊢
      by_cases heq : i = j p.val
      · rw [heq,Function.update_self] at hp ⊢
        exact A.last_not_require d j u horig hpre p z he v
          (hv.imp_left (fun hn => hn.resolve_right hp)) hp c
      · rw [Function.update_of_ne heq] at hp ⊢
        refine ih u hpre (hi.resolve_left heq) ?_ hp
        rcases hv with (rfl | hv) | hv
        · exact .inr ((A.endFrame d j u).event_live_possible _ _ he).1
        · exact .inl hv
        · exact .inr ((A.endFrame d j u).live_before d hv)

theorem erased_not_require (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : A.mass d (schedule j h) h.2 ≠ 0)
    (i : V) (hi : i ∈ (A.reportLog d j h).erased)
    (v : V) (hv : v ∈ (A.reportLog d j h).erased)
    (hp : v ∉ (A.reportLog d j h).past i) (c : C) :
    tests ((A.reportLog d j h).report i) v ≠ .require c :=
  A.erased_or_live_not_require d j h horig hm i hi v (.inl hv) hp c

end Endpoint.History.Frame
