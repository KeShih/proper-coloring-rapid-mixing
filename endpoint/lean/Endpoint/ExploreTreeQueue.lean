import Endpoint.ExploreTreeSchedule

/-! # Processing parents in discovery order

The reverse transcript restores the chronological order of successful
replies. Sorting each reply by a fixed block rank orders the siblings.
Within a parent the first pending test is determined by its stage rank.
-/

namespace Endpoint.Explore.Search

open Finset
noncomputable section

variable {A T : Type*} (rank : A → ℕ) (stage : T → ℕ)

def siblings (D : Finset A) : List A :=
  D.toList.mergeSort (fun a b => decide (rank a ≤ rank b))

theorem siblings_ordered (D : Finset A) :
    (siblings rank D).Pairwise (fun a b => rank a ≤ rank b) := by
  unfold siblings
  refine (List.pairwise_mergeSort (le := fun a b => decide (rank a ≤ rank b))
    ?_ ?_ D.toList).imp (fun h => of_decide_eq_true h)
  · intro a b c
    simp only [decide_eq_true_eq]
    exact le_trans
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _

def discoveryOrder (a : A) (t : Transcript A T) : List A :=
  a :: t.reverse.flatMap (fun e => siblings rank e.2)

theorem discoveryOrder_step (a : A) (t : Transcript A T) (p : A × T) (D : Finset A) :
    discoveryOrder rank a ((p,D) :: t) = discoveryOrder rank a t ++ siblings rank D := by
  simp [discoveryOrder]

variable [DecidableEq A] [DecidableEq T] {a : A} {r : Log A T} {t : Transcript A T}
    {M : Search A T} {τ : Schedule A T} {V : Finset A}

/-- At every realized step the queue contains precisely the discovered
atoms, with no repeats. -/
theorem Run.discovery_order (h : M.Run τ V a r t) :
    (discoveryOrder rank a t).Nodup ∧
      ∀ x, x ∈ discoveryOrder rank a t ↔ x ∈ r.found := by
  induction h with
  | root _ => simp [discoveryOrder, start]
  | @step r t _ _ p _ ih =>
    rw [discoveryOrder_step]
    refine ⟨List.nodup_append.mpr ⟨ih.1,?_,?_⟩,?_⟩
    · exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)
    · rintro x hx _ hy rfl
      have hm := mem_toList.mp (List.mem_mergeSort.mp hy)
      exact (mem_sdiff.mp (M.reply_sub V r p hm)).2 ((ih.2 x).mp hx)
    · simp [advance, siblings, ih.2]

variable [Fintype T]

def queueKey (a : A) (t : Transcript A T) (p : A × T) : Lex (ℕ × ℕ) :=
  toLex ((discoveryOrder rank a t).idxOf p.1, stage p.2)

private theorem first_exists (a : A) (t : Transcript A T) (r : Log A T) (h : ¬ Done r) :
    ∃ p, Pending r p ∧ ∀ q, Pending r q →
      queueKey rank stage a t p ≤ queueKey rank stage a t q := by
  let P := (r.found ×ˢ (univ : Finset T)) \ r.seen
  have hm (p : A × T) : p ∈ P ↔ Pending r p := by simp [P,Pending]
  obtain ⟨p,hp⟩ := not_forall_not.mp h
  obtain ⟨q,hq,hmin⟩ := P.exists_min_image (queueKey rank stage a t) ⟨p,(hm p).mpr hp⟩
  exact ⟨q,(hm q).mp hq,fun x hx => hmin x ((hm x).mpr hx)⟩

def queueSchedule : Schedule A T := fun a t r h =>
  ⟨(first_exists rank stage a t r h).choose, (first_exists rank stage a t r h).choose_spec.1⟩

theorem queueSchedule_min (hne : ¬ Done r) {q : A × T} (hq : Pending r q) :
    queueKey rank stage a t (queueSchedule rank stage a t r hne).val ≤
      queueKey rank stage a t q :=
  (first_exists rank stage a t r hne).choose_spec.2 q hq

/-- Any competing pending test either belongs to a later parent or has
the same parent with a weakly larger stage rank. -/
theorem Run.queue_first (h : M.Run (queueSchedule rank stage) V a r t)
    (hne : ¬ Done r) {q : A × T} (hq : Pending r q) :
    let p := (queueSchedule rank stage a t r hne).val
    (discoveryOrder rank a t).idxOf p.1 < (discoveryOrder rank a t).idxOf q.1 ∨
      p.1 = q.1 ∧ stage p.2 ≤ stage q.2 := by
  let p := queueSchedule rank stage a t r hne
  have hm := ((h.discovery_order rank).2 p.val.1).mpr p.property.1
  rcases Prod.Lex.le_iff.mp (queueSchedule_min rank stage (a := a) (t := t) hne hq)
    with hlt | ⟨he,hs⟩
  · exact .inl hlt
  exact .inr ⟨(List.idxOf_inj hm).mp he,hs⟩

/-- Direct contacts, then large incidences, then the bins in increasing order. -/
def graphStageRank {q : ℕ} : Option (Option (Fin q)) → ℕ
  | none => 0
  | some none => 1
  | some (some i) => i.val + 2

theorem graphStageRank_injective {q : ℕ} :
    Function.Injective (graphStageRank (q := q)) := by
  rintro (_ | (_ | i)) (_ | (_ | j)) h <;> simp [graphStageRank] at *
  omega

end
end Endpoint.Explore.Search
