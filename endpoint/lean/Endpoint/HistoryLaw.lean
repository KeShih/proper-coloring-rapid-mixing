import Endpoint.HistoryBranch
import Endpoint.OrderCount
import Endpoint.Insertion

/-! # Ordered histories, their joint law and insertion weights -/

open Finset ColoringFiveQuarters

noncomputable section

namespace Endpoint.History

open Endpoint.Order Insertion

abbrev Record (S V C : Type*) (t : ℕ) := (Fin t ↪ S) × Trace V C t

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {t : ℕ}

def schedule (j : S ↪ V) (h : Record S V C t) (k : Fin t) : V := j (h.1 k)

/-- Uniform law on a nonempty finite set. Give an empty branch a dummy
point law, as its outer probability is zero. -/
def padded {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (s : Finset X) : Law X where
  prob x := if s.Nonempty then (if x ∈ s then 1 / s.card else 0)
    else if x = x₀ then 1 else 0
  nonneg _ := by split_ifs <;> positivity
  total := by
    by_cases hs : s.Nonempty
    · simp [hs, Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne']
    · simp [hs]

lemma padded_mean {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (s : Finset X)
    (hs : s.Nonempty) (f : X → ℝ) : (padded x₀ s).mean f = finE s f := by
  simp only [Law.mean, padded, if_pos hs, ite_mul, zero_mul, ← sum_filter, finE]
  rw [show univ.filter (fun x => x ∈ s) = s by ext; simp, ← mul_sum]
  ring

namespace Frame

variable (A : Frame V C) (d : C) (j : S ↪ V)

def ord (h : Record S V C t) := tupleWeight S t * A.mass d (schedule j h) h.2

def childSpace (h : Record S V C t) := (A.finish d (schedule j h) h.2).space

def childLaw (h : Record S V C t) : Law (V → C) :=
  padded (fun _ => d) (A.childSpace d j h)

def joint (h : Record S V C t) (σ : V → C) :=
  tupleWeight S t * A.path d (schedule j h) h.2 σ

omit [DecidableEq S] in
lemma ord_nonneg (h : Record S V C t) : 0 ≤ A.ord d j h :=
  mul_nonneg (tuple_nonneg S t) (A.mass_nonneg _ _ _)

omit [DecidableEq S] in
lemma joint_nonneg (h : Record S V C t) (σ : V → C) : 0 ≤ A.joint d j h σ :=
  mul_nonneg (tuple_nonneg S t) (A.path_nonneg _ _ _ _)

omit [DecidableEq S] in
theorem ordered_formula (h : Record S V C t) :
    A.ord d j h = tupleWeight S t *
      (A.product d (schedule j h) h.2 * (A.childSpace d j h).card / A.space.card) := by
  rw [ord, history_mass]; rfl

omit [DecidableEq S] in
theorem joint_posterior (h : Record S V C t) (f : (V → C) → ℝ) :
    finE A.space (fun σ => A.joint d j h σ * f (project d (schedule j h) h.2 σ)) =
      A.ord d j h * (A.childLaw d j h).mean f := by
  unfold joint ord childLaw childSpace
  simp only [mul_assoc,finE_smul,posterior]
  by_cases hn : (A.finish d (schedule j h) h.2).space.Nonempty
  · rw [padded_mean _ _ hn]
  · simp [history_mass,not_nonempty_iff_eq_empty.mp hn]

omit [DecidableEq S] in
theorem joint_sum (ht : t ≤ Fintype.card S) {σ : V → C} (hσ : σ ∈ A.space) :
    ∑ h : Record S V C t, A.joint d j h σ = 1 := by
  rw [Fintype.sum_prod_type, ← tuple_total S ht]
  apply sum_congr rfl
  intro a _
  change (∑ y : Trace V C t, tupleWeight S t * A.path d (fun k => j (a k)) y σ) = _
  rw [← mul_sum, path_sum _ _ _ hσ, mul_one]

omit [DecidableEq S] in
theorem ord_sum (ht : t ≤ Fintype.card S) (hne : A.space.Nonempty) :
    ∑ h : Record S V C t, A.ord d j h = 1 := by
  rw [Fintype.sum_prod_type, ← tuple_total S ht]
  apply sum_congr rfl
  intro a _
  change (∑ y : Trace V C t, tupleWeight S t * A.mass d (fun k => j (a k)) y) = _
  rw [← mul_sum, mass_sum _ _ _ hne, mul_one]

def historyLaw (ht : t ≤ Fintype.card S) (hne : A.space.Nonempty) : Law (Record S V C t) :=
  ⟨A.ord d j,A.ord_nonneg d j,A.ord_sum d j ht hne⟩

/-- An injective placement preserving the product of report weights and
the final space has the exact prefactor of the order-averaging theorem. -/
def pairing {P : Type*} (ht : t < Fintype.card S)
    (put : Fin (t + 1) → P ↪ Record S V C (t+1))
    (hw : ∀ r p, A.product d (schedule j (put r p)) (put r p).2 =
      A.product d (schedule j (put (Fin.last t) p)) (put (Fin.last t) p).2)
    (hspace : ∀ r p, A.childSpace d j (put r p) =
      A.childSpace d j (put (Fin.last t) p)) :
    Pairing P (Record S V C (t+1)) (V → C) t where
  put := put
  ord := A.ord d j
  nonneg := A.ord_nonneg d j
  B := Fintype.card S - (t : ℝ)
  B_nonneg := sub_nonneg.mpr (by exact_mod_cast ht.le)
  mass p := tupleWeight S t * A.mass d (schedule j (put (Fin.last t) p))
    (put (Fin.last t) p).2
  weight r p := by
    rw [tuple_ratio S ht, mul_assoc, ordered_formula, hw r p, hspace r p, history_mass]
    rfl
  law := A.childLaw d j
  same r p := by rw [childLaw,childLaw,hspace r p]

end Frame
end Endpoint.History
