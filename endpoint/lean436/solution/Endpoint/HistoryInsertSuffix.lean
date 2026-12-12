import Endpoint.HistoryInsertStep

/-! # Continuing after an exchange

The two orders can write different virtual values at dead centers. Such
entries are never consulted by subsequent steps.
-/

open Finset
open scoped Classical
noncomputable section
namespace Endpoint.History.Frame

open Erasure ReportLaw

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {A B : Frame V C} {i j : V} {d : C} {z y : Index V C}

structure Agree (A B : Frame V C) : Prop where
  original : A.original = B.original
  state : A.state = B.state
  live : A.live = B.live
  memo : ∀ i, A.live i → A.memo i = B.memo i

lemma Agree.possible (h : Agree A B) (hi : A.live i) :
    A.possible i z ↔ B.possible i z := by
  have hg : A.graph = B.graph := congrArg State.graph h.state
  have hl : A.palette = B.palette := congrArg State.palette h.state
  have hm := h.memo i hi
  have ho := h.original
  cases A
  cases B
  dsimp only at hg hl hm ho
  subst_vars
  unfold Frame.possible space likelihood
  dsimp only
  rw [hm]
  congr! 5

lemma Agree.erase (h : Agree A B) (hy : A.possible i z) (hy' : B.possible i z) :
    Agree (A.erase i d z hy) (B.erase i d z hy') := by
  have hg : A.graph = B.graph := congrArg State.graph h.state
  have hl : A.palette = B.palette := congrArg State.palette h.state
  have he := h.live
  have hm := h.memo
  refine ⟨h.original, State.ext ?_ ?_, ?_, ?_⟩
  · exact congrArg (fun G => isolate G i) hg
  · change lists A.palette i d (realTests A.graph i z) =
      lists B.palette i d (realTests B.graph i z)
    rw [hl]
    congr! 2
  · funext v
    change (A.live v ∧ v ≠ i ∧ (A.graph.Adj i v → ¬pins z v)) =
      (B.live v ∧ v ≠ i ∧ (B.graph.Adj i v → ¬pins z v))
    rw [hg,he]
  · intro v hv
    have hm' := hm v hv.1
    simp only [Frame.erase,hm']
    split_ifs <;> first | rfl | simp_all

lemma Agree.step (h : Agree A B) (i : V) (d : C) (e : Event V C) :
    A.factor i e = B.factor i e ∧ Agree (A.next i d e) (B.next i d e) := by
  cases e with
  | none => exact ⟨by simp [factor,h.live],h⟩
  | some z =>
    by_cases hi : A.live i
    · have hi' : B.live i := h.live ▸ hi
      by_cases hz : A.possible i z
      · have hz' : B.possible i z := (h.possible hi).mp hz
        rw [next,next,dif_pos ⟨hi,hz⟩,dif_pos ⟨hi',hz'⟩]
        exact ⟨by simp [factor,hi,hz,hi',hz',h.original], h.erase hz hz'⟩
      · have hz' : ¬ B.possible i z := mt (h.possible hi).mpr hz
        simpa [factor,next,hz,hz'] using h
    · have hi' : ¬ B.live i := h.live ▸ hi
      simpa [factor,next,hi,hi'] using h

lemma Agree.suffix (h : Agree A B) (d : C) {n : ℕ} (a : Fin n → V) (e : Trace V C n) :
    (A.finish d a e).space = (B.finish d a e).space ∧ A.product d a e = B.product d a e := by
  induction n generalizing A B with
  | zero => exact ⟨congrArg State.space h.state, rfl⟩
  | succ n ih =>
    obtain ⟨hf,ha⟩ := h.step (a 0) d (e 0)
    obtain ⟨hs,hp⟩ := ih ha (Fin.tail a) (Fin.tail e)
    exact ⟨hs,congrArg₂ (· * ·) hf hp⟩

theorem exchange_agree (h : i ≠ j) (hy : A.possible j y)
    (hz : (A.erase j d y hy).possible i z) (hp : A.possible i z)
    (hq : (A.erase i d z hp).possible j y) :
    Agree ((A.erase i d z hp).erase j d y hq) ((A.erase j d y hy).erase i d z hz) := by
  refine ⟨Eq.refl A.original, ?_, ?_, ?_⟩
  · have hs := A.two_steps i j d z y h hy
    rw [← A.op_after j i d y z h.symm hp] at hs
    exact hs.symm
  · funext v
    apply propext
    simp only [erase,isolate_adj]
    tauto
  · intro v hv
    have hvi : v ≠ i := hv.1.2.1
    have hvj : v ≠ j := hv.2.1
    funext w
    simp only [erase,isolate_adj]
    by_cases hwi : w = i
    · subst w
      split_ifs <;> first | tauto | simp [h]
    · by_cases hwj : w = j
      · subst w
        split_ifs <;> first | tauto | simp [hwi]
      · split_ifs <;> first | tauto | simp [hwi,hwj]

lemma factor_some (hf : A.factor i (some z) ≠ 0) : A.live i ∧ A.possible i z := by
  by_contra hn
  simp [factor,hn] at hf

/-- Exchange a crossed step with the marked report. A crossed skip remains
a skip even if the marked report adds a positive prescription there. -/
theorem exchange (e : Event V C) (h : i ≠ j) (hf : A.factor j e ≠ 0)
    (hg : (A.next j d e).factor i (some z) ≠ 0)
    (hm : e ≠ none → unpinnedPair z j) :
    A.factor i (some z) * (A.next i d (some z)).factor j e =
      A.factor j e * (A.next j d e).factor i (some z) ∧
    Agree ((A.next i d (some z)).next j d e) ((A.next j d e).next i d (some z)) := by
  cases e with
  | none =>
    have hn : ¬ A.live j := by intro hj; simp [factor,hj] at hf
    have hn' : ¬ (A.next i d (some z)).live j := by
      rw [next]
      split
      · exact fun h' => hn h'.1
      · exact hn
    refine ⟨?_,⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩
    change A.factor i (some z) * (A.next i d (some z)).factor j none =
      A.factor j none * A.factor i (some z)
    simp only [factor, if_neg hn', if_neg hn,mul_one,one_mul]
  | some y =>
    obtain ⟨hj,hy⟩ := factor_some hf
    rw [next, dif_pos ⟨hj,hy⟩] at hg
    obtain ⟨hi,hz⟩ := factor_some hg
    obtain ⟨hp,hl,hq⟩ := A.reverse_possible i j d z y h hj hy hi hz (hm (by simp))
    have hi' : A.live i := hi.1
    simp only [next, factor, dif_pos (And.intro hj hy), dif_pos (And.intro hi' hp),
      dif_pos (And.intro hi hz), dif_pos (And.intro hl hq), if_pos (And.intro hj hy),
      if_pos (And.intro hi' hp), if_pos (And.intro hi hz), if_pos (And.intro hl hq)]
    exact ⟨mul_comm _ _,exchange_agree h hy hz hp hq⟩

end Endpoint.History.Frame
