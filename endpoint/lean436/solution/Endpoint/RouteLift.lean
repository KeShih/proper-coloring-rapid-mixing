import Endpoint.Routing

/-! # Orienting residual edges and drawing their original lifts

Each side of an edge has a finite measure of original lifts with total
mass equal to the edge weight.  Choose a side carrying at least half its
mass on good lifts when possible.  The conditional path weights then
recover the routed edge mass exactly, even when some edges have weight zero.
-/

namespace Endpoint.Routing

open Finset
open scoped Classical

noncomputable section

variable {X U E P B : Type*} [Fintype U] {L : Lift X U}

/-- The two ordinary lift measures, including the common edge weight.
The test for a good source can depend on the marked edge. -/
structure EdgeLifts (L : Lift X U) (E : Type*) where
  weight : E → ℝ
  endpoint : E → Bool → ℝ
  mass : E → Bool → U → ℝ
  nonneg : ∀ e b u, 0 ≤ mass e b u
  total : ∀ e b, ∑ u, mass e b u = weight e
  supported : ∀ e b u, mass e b u ≠ 0 → L.F u = endpoint e b
  good : E → U → Bool

namespace EdgeLifts

variable (A : EdgeLifts L E)

lemma weight_nonneg (e : E) : 0 ≤ A.weight e := by
  rw [← A.total e false]
  exact sum_nonneg fun u _ => A.nonneg e false u

def kept (e : E) (b : Bool) (u : U) : ℝ :=
  if A.good e u then A.mass e b u else 0

def amount (e : E) (b : Bool) : ℝ := ∑ u, A.kept e b u

lemma kept_bounds (e : E) (b : Bool) (u : U) :
    0 ≤ A.kept e b u ∧ A.kept e b u ≤ A.mass e b u := by
  unfold kept
  split <;> simp [A.nonneg e b u]

lemma amount_nonneg (e : E) (b : Bool) : 0 ≤ A.amount e b :=
  sum_nonneg fun u _ => (A.kept_bounds e b u).1

/-- Use the first liftable orientation, if one exists. -/
def side (e : E) : Bool :=
  if A.weight e ≤ 2 * A.amount e false then false else true

def accepted (e : E) : Prop :=
  A.weight e ≤ 2 * A.amount e (A.side e)

lemma rejected (e : E) (h : ¬A.accepted e) (b : Bool) :
    2 * A.amount e b < A.weight e := by
  unfold accepted side at h
  split at h
  · contradiction
  · cases b <;> exact lt_of_not_ge (by assumption)

def source (e : E) (u : U) : ℝ :=
  if A.accepted e then
    (A.weight e / A.amount e (A.side e)) * A.kept e (A.side e) u
  else 0

lemma source_nonneg (e : E) (u : U) : 0 ≤ A.source e u := by
  unfold source
  split
  · exact mul_nonneg (div_nonneg (A.weight_nonneg e) (A.amount_nonneg _ _))
      (A.kept_bounds _ _ _).1
  · exact le_rfl

lemma source_le (e : E) (u : U) :
    A.source e u ≤ 2 * A.kept e (A.side e) u := by
  unfold source
  split
  · rename_i ha
    apply mul_le_mul_of_nonneg_right _ (A.kept_bounds _ _ _).1
    rcases (A.amount_nonneg e (A.side e)).eq_or_lt with hz | hp
    · rw [← hz, div_zero]
      norm_num
    · exact (div_le_iff₀ hp).mpr ha
  · exact mul_nonneg (by norm_num) (A.kept_bounds _ _ _).1

lemma source_support (e : E) (u : U) (h : A.source e u ≠ 0) :
    A.good e u ∧ L.F u = A.endpoint e (A.side e) := by
  have hp : A.kept e (A.side e) u ≠ 0 := by
    intro hz
    exact h (by simp [source, hz])
  unfold kept at hp
  split at hp
  · exact ⟨by assumption, A.supported e _ _ hp⟩
  · contradiction

/-- On rejected edges use precisely the bad part of each marginal. -/
def discard : Discard X U E L where
  weight e := if A.accepted e then 0 else A.weight e
  nonneg e := by split <;> simp [A.weight_nonneg]
  endpoint := A.endpoint
  bad e b u := if A.accepted e then 0 else A.mass e b u - A.kept e b u
  positive e b u := by split <;> simp [(A.kept_bounds e b u).2]
  support e b u h := by
    apply A.supported e b u
    intro hz
    exact h (by simp [kept, hz])
  half e b := by
    by_cases h : A.accepted e
    · simp [h]
    · simp only [if_neg h, sum_sub_distrib, A.total]
      change A.weight e ≤ 2 * (A.weight e - A.amount e b)
      linarith [A.rejected e h b]

lemma split_weight (e : E) :
    (∑ u, A.source e u) + A.discard.weight e = A.weight e := by
  by_cases h : A.accepted e
  · simp only [source, discard, if_pos h, ← mul_sum, add_zero]
    change A.weight e / A.amount e (A.side e) * A.amount e (A.side e) = _
    by_cases hz : A.amount e (A.side e) = 0
    · unfold accepted at h
      rw [hz] at h
      have hw : A.weight e = 0 := by linarith [A.weight_nonneg e]
      simp [hw]
    · exact div_mul_cancel₀ _ hz
  · simp [source, discard, h]

variable [Fintype E]

/-- The incidence at an original lift before deciding which edges to route. -/
def incidence (u : U) : ℝ := ∑ e, (A.mass e false u + A.mass e true u)

def badIncidence (u : U) : ℝ :=
  ∑ e, if A.good e u then 0 else A.mass e false u + A.mass e true u

lemma bad_le (u : U) : A.discard.mass u ≤ A.badIncidence u := by
  unfold Discard.mass badIncidence
  apply sum_le_sum
  intro e _
  by_cases h : A.accepted e
  · simp only [discard, if_pos h, add_zero]
    split
    · exact le_rfl
    · exact add_nonneg (A.nonneg _ _ _) (A.nonneg _ _ _)
  · by_cases hg : A.good e u <;> simp [discard, kept, h, hg]

lemma bad_incidence_le (u : U) : A.badIncidence u ≤ A.incidence u := by
  apply sum_le_sum
  intro e _
  split
  · exact add_nonneg (A.nonneg _ _ _) (A.nonneg _ _ _)
  · exact le_rfl

lemma source_sum_le (u : U) : ∑ e, A.source e u ≤ 2 * A.incidence u := by
  unfold incidence
  rw [mul_sum]
  refine sum_le_sum fun e _ => (A.source_le e u).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (A.kept_bounds _ _ _).2.trans ?_
  cases A.side e
  · exact le_add_of_nonneg_right (A.nonneg _ _ _)
  · exact le_add_of_nonneg_left (A.nonneg _ _ _)

section Paths

variable {n : ℕ} {mean : B → X → ℝ}
    (R : Paths X U B P n L mean) (g : P → E)

omit [Fintype E] in
/-- In the input paths, weights are conditional probabilities given the
edge and the starting lift. Here they acquire the actual source masses. -/
def routed : Paths X U B P n L mean :=
  { R with
    weight := fun p => A.source (g p) (R.src p) * R.weight p
    nonneg := fun p => mul_nonneg (A.source_nonneg (g p) (R.src p)) (R.nonneg p) }

variable [Fintype P] [DecidableEq E] [DecidableEq U]

omit [Fintype E] in
/-- Empty fibers are allowed away from the support of the source law. -/
def Normalized : Prop :=
  ∀ e u, A.source e u ≠ 0 →
    load R.weight (fun p => (g p, R.src p)) (e, u) = 1

omit [Fintype E] in
lemma routed_fiber (hn : A.Normalized R g) (e : E) (u : U) :
    load (A.routed R g).weight (fun p => (g p, R.src p)) (e, u) = A.source e u := by
  calc
    _ = A.source e u * load R.weight (fun p => (g p, R.src p)) (e, u) := by
      unfold load
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : (g p, R.src p) = (e, u)
      · rw [if_pos h, if_pos h]
        exact congrArg (fun x : E × U => A.source x.1 x.2 * R.weight p) h
      · rw [if_neg h, if_neg h, mul_zero]
    _ = _ := by
      by_cases h : A.source e u = 0
      · simp [h]
      · rw [hn _ _ h, mul_one]

lemma cover_eq (hn : A.Normalized R g) (e : E) :
    load (A.routed R g).weight g e + load A.discard.weight id e = A.weight e := by
  have hd : load A.discard.weight id e = A.discard.weight e := by simp [load]
  rw [hd, ← A.split_weight e]
  congr 1
  simp_rw [← A.routed_fiber R g hn]
  unfold load
  rw [sum_comm (s := (univ : Finset U))]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : g p = e <;> simp [hp]

lemma sources_eq (hn : A.Normalized R g) (u : U) :
    load (A.routed R g).weight (A.routed R g).src u = ∑ e, A.source e u := by
  simp_rw [← A.routed_fiber R g hn]
  unfold load
  rw [sum_comm (s := (univ : Finset E))]
  refine sum_congr rfl fun p _ => ?_
  change (if R.src p = u then _ else _) = _
  by_cases hp : R.src p = u <;> simp [hp]

lemma sources (hn : A.Normalized R g) {J : ℝ}
    (hi : ∀ u, A.incidence u ≤ J * L.joint u) (u : U) :
    load (A.routed R g).weight (A.routed R g).src u ≤ (2 * J) * L.joint u := by
  rw [A.sources_eq R g hn u, mul_assoc]
  exact (A.source_sum_le u).trans (mul_le_mul_of_nonneg_left (hi u) (by norm_num))

omit [Fintype P] [DecidableEq E] [DecidableEq U] [Fintype E] in
lemma routed_le (p : P) :
    (A.routed R g).weight p ≤ 2 * A.mass (g p) (A.side (g p)) (R.src p) * R.weight p :=
  mul_le_mul_of_nonneg_right ((A.source_le _ _).trans
    (mul_le_mul_of_nonneg_left (A.kept_bounds _ _ _).2 (by norm_num))) (R.nonneg _)

end Paths

end EdgeLifts

end

end Endpoint.Routing
