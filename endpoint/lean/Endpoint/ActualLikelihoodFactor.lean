import Endpoint.ActualLikelihoodLog
import Endpoint.ActualLikelihoodAgree

/-! # Factorization of the observed history on the original coloring -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History
open ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ}

lemma ReportLog.add_like (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReportLog V C) (i : V) (p : V → Option C) (y : Index V C)
    (hi : i ∉ r.erased) (σ : V → C) :
    let u := r.add i p y
    Routing.likelihood G u.erased u.past u.virtual u.report σ =
      Routing.likelihood G r.erased r.past r.virtual r.report σ *
        (mass (G.neighborFinset i) (fun v => if v ∈ r.erased then p v else some (σ v)) y /
          ((Reports.legal (G.neighborFinset i)
            (fun v => if v ∈ r.erased then p v else some (σ v))).card : ℝ)) := by
  dsimp only [Routing.likelihood,add,Routing.readSlots]
  rw [prod_insert hi,mul_comm]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun k hk => ?_
    have ne : k ≠ i := fun e => hi (e ▸ hk)
    unfold Routing.readSlots
    simp only [Function.update_of_ne ne]
  · unfold Routing.readSlots
    simp only [Function.update_self]

namespace Frame

variable (A : Frame V C) (d : C) (j : S ↪ V) (h : Record S V C t)

omit [Fintype V] [DecidableEq C] [Fintype C] in
lemma projected_off {k : V} (a : Fin t → V) (e : Trace V C t)
    (hn : ∀ l, e l ≠ none → a l ≠ k) (σ : V → C) :
    project d a e σ k = σ k := by
  induction t generalizing σ with
  | zero => rfl
  | succ n ih =>
    rw [project, ih (Fin.tail a) (Fin.tail e) (fun l => hn l.succ)]
    cases he : e 0 with
    | none => rfl
    | some y => simp [outcome,Erasure.project,recolor,(hn 0 (by simp [he])).symm]

theorem free_not_erased (i : Free h) : j i.val ∉ (A.reportLog d j h).erased := by
  intro hi
  obtain ⟨k,_,he⟩ := (A.erased_iff d j h _).mp hi
  exact i.property ⟨k, j.injective he⟩

variable (i : Free h)
local notation "B" => (A.endFrame d j h)
local notation "v" => (j i.val)
local notation "r" => (A.reportLog d j h)

theorem read_log (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : A.mass d (schedule j h) h.2 ≠ 0) (hl : (B).live v)
    (y : Index V C) (σ : V → C) :
    (B).prob v (some y) (project d (schedule j h) h.2 σ) =
      ReportLaw.mass (A.graph.neighborFinset v)
        (fun k => if k ∈ (r).erased then (B).memo v k else some (σ k)) y /
      ((Reports.legal (A.graph.neighborFinset v)
        (fun k => if k ∈ (r).erased then (B).memo v k else some (σ k))).card : ℝ) := by
  have ho : (B).original v = A.graph.neighborFinset v := by rw [endFrame,original_finish,horig]
  have hf := A.cov_product_ne_zero d _ _ hm
  simp only [prob,if_pos hl]
  rw [likelihood,chance_eq,availCard,
    avail_eq _ _ _ _ _ ((B).sub v) ((B).legal v hl),ho]
  apply Routing.slot_ratio_congr
  intro k hk
  rw [SimpleGraph.mem_neighborFinset] at hk
  have ha : (B).graph.Adj v k ↔ k ∉ (r).erased := by
    rw [endFrame,A.finish_adj d hf]
    constructor
    · intro hh hx
      obtain ⟨l,he,he'⟩ := (A.erased_iff d j h k).mp hx
      exact (hh.2 l he).2 he'.symm
    · refine fun hn => ⟨hk, fun l he => ⟨?_, ?_⟩⟩
      · exact fun e => i.property ⟨l,j.injective e.symm⟩
      · exact fun e => hn ((A.erased_iff d j h k).mpr ⟨l,he,e.symm⟩)
  by_cases hx : k ∈ (r).erased
  · simp [slots,ha,hx]
  · have he := projected_off d (k := k) (schedule j h) h.2
      (fun l hne e => hx ((A.erased_iff d j h k).mpr ⟨l,hne,e⟩)) σ
    simp [slots,ha,hx,he]

theorem path_likelihood (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : A.mass d (schedule j h) h.2 ≠ 0) (σ : V → C) :
    A.path d (schedule j h) h.2 σ =
      Routing.likelihood A.graph (r).erased (r).past (r).virtual (r).report σ := by
  induction t with
  | zero => simp [path,Routing.likelihood,reportLog]
  | succ n ih =>
    obtain ⟨⟨u,k,e⟩,rfl⟩ := snocEquiv.surjective h
    rw [show snocEquiv ⟨u,k,e⟩ = snoc u k e from rfl] at hm ⊢
    rw [mass_snoc] at hm
    have hp := left_ne_zero_of_mul hm
    have he := right_ne_zero_of_mul hm
    rw [log_snoc, schedule_snoc]
    change A.path _ _ (Fin.snoc u.2 e) _ = _
    rw [(A.append_step d 0 _ _ _ _).2.2 σ, ih u hp]
    cases e with
    | none =>
      have hn : ¬ (A.endFrame d j u).live (j k.val) := by
        intro hh
        exact he (by simp [eventMass,prob,hh,finE])
      unfold endFrame at hn
      simp [prob,hn]
    | some y =>
      have hl : (A.endFrame d j u).live (j k.val) := by
        by_contra hn
        exact he (by simp [eventMass,prob,hn,finE])
      simp only [Option.elim]
      rw [ReportLog.add_like _ _ _ _ _ (A.free_not_erased d j u k)]
      exact congrArg (_ * ·) (A.read_log d j u k horig hp hl y σ)

theorem joint_likelihood [Fintype S] (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : A.mass d (schedule j h) h.2 ≠ 0) (σ : V → C) :
    A.joint d j h σ = tupleWeight S t *
      Routing.likelihood A.graph (r).erased (r).past (r).virtual (r).report σ := by
  rw [joint,A.path_likelihood d j h horig hm]

end Frame
end Endpoint.History
end
