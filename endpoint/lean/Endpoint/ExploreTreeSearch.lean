import Endpoint.ExploreTreeBin

/-! # Summing a finite discovery process by its unprocessed stages

An atom names a block and its entire labelled support. The state remembers
all discovered atoms, processed tests, and successful tests. A test adds
all of its new atoms once it passes its threshold. In the sum over
possible outcomes the empty response has weight one, even when there are
many failed bins. Thus no bound on the number of empty bins is needed.
-/

namespace Endpoint.Explore

open Finset Real
open scoped Classical
noncomputable section

structure Search (A T : Type*) where
  eligible : A × T → Finset A
  hit : A × T → A → ℕ
  threshold : A × T → ℕ
  positive : ∀ p, 0 < threshold p
  users : A → ℕ
  hit_le : ∀ p a, hit p a ≤ users a

structure Log (A T : Type*) where
  found : Finset A
  seen : Finset (A × T)
  success : Finset (A × T)

namespace Search

variable {A T X : Type*} [DecidableEq A] [DecidableEq T] (M : Search A T)

def start (a : A) : Log A T := ⟨{a}, ∅, ∅⟩

def fresh (V : Finset A) (r : Log A T) (p : A × T) :=
  (M.eligible p ∩ V) \ r.found

def reply (V : Finset A) (r : Log A T) (p : A × T) :=
  if M.threshold p ≤ ∑ i ∈ M.fresh V r p, M.hit p i then M.fresh V r p else ∅

def advance (r : Log A T) (p : A × T) (D : Finset A) : Log A T :=
  ⟨r.found ∪ D, insert p r.seen, if D = ∅ then r.success else insert p r.success⟩

def choices (p : A × T) :=
  (M.eligible p).powerset.filter fun D => D = ∅ ∨ M.threshold p ≤ ∑ i ∈ D, M.users i

omit [DecidableEq T] in
theorem reply_mem (V : Finset A) (r : Log A T) (p : A × T) :
    M.reply V r p ∈ M.choices p := by
  unfold reply
  split
  · rename_i h
    exact mem_filter.mpr ⟨mem_powerset.mpr ((sdiff_subset).trans inter_subset_left),
      .inr (h.trans (sum_le_sum fun i _ => M.hit_le p i))⟩
  · exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),.inl rfl⟩

omit [DecidableEq T] in
theorem reply_sub (V : Finset A) (r : Log A T) (p : A × T) :
    M.reply V r p ⊆ M.fresh V r p := by
  unfold reply
  split
  · exact Subset.rfl
  · exact empty_subset _

def Pending (r : Log A T) (p : A × T) := p.1 ∈ r.found ∧ p ∉ r.seen
def Done (r : Log A T) := ∀ p, ¬Pending r p

inductive Reached (V : Finset A) (a : A) : Log A T → Prop
  | root (ha : a ∈ V) : Reached V a (start a)
  | step {r : Log A T} (hr : Reached V a r) {p : A × T} (hp : Pending r p) :
      Reached V a (advance r p (M.reply V r p))

theorem Reached.included {V : Finset A} {a : A} {r : Log A T}
    (h : M.Reached V a r) : a ∈ r.found ∧ r.found ⊆ V := by
  induction h with
  | root ha => exact ⟨mem_singleton_self _, singleton_subset_iff.mpr ha⟩
  | @step r _ p _ ih =>
    refine ⟨mem_union_left _ ih.1,union_subset ih.2 ?_⟩
    exact (M.reply_sub V r p).trans (sdiff_subset.trans inter_subset_right)

theorem Reached.seen_sub {V : Finset A} {a : A} {r : Log A T}
    (h : M.Reached V a r) : ∀ p ∈ r.seen, p.1 ∈ r.found := by
  induction h with
  | root _ => simp [start]
  | @step r _ p hp ih =>
    intro q hq
    rcases mem_insert.mp hq with rfl | hm
    · exact mem_union_left _ hp.1
    · exact mem_union_left _ (ih _ hm)

theorem Reached.closed {V : Finset A} {a : A} {r : Log A T}
    (h : M.Reached V a r) : ∀ p ∈ r.seen,
    (∑ i ∈ M.fresh V r p, M.hit p i) < M.threshold p := by
  induction h with
  | root _ => simp [start]
  | @step r _ p _ ih =>
    intro q hq
    have hsub : M.fresh V (advance r p (M.reply V r p)) q ⊆ M.fresh V r q :=
      sdiff_subset_sdiff (Subset.refl _) subset_union_left
    by_cases hq' : q ∈ r.seen
    · exact (sum_le_sum_of_subset hsub).trans_lt (ih q hq')
    obtain rfl := (mem_insert.mp hq).resolve_right hq'
    by_cases hc : M.threshold q ≤ ∑ i ∈ M.fresh V r q, M.hit q i
    · have he : M.fresh V (advance r q (M.reply V r q)) q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hf := hsub hi
        exact (mem_sdiff.mp hi).2 (mem_union_right _ (by simpa only [reply,if_pos hc] using hf))
      rw [he, sum_empty]
      exact M.positive q
    · exact (sum_le_sum_of_subset hsub).trans_lt (lt_of_not_ge hc)

end Search
end
end Endpoint.Explore
