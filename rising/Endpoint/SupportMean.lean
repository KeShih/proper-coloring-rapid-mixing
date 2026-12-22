import Endpoint.Support

/-! # Conditional mean class size from release of a positive pin

Fix one user of a and any pins of b. Count pairs of additional users from
the endpoint of lower internal nondegree. This needs only positive pins,
since ties may be counted at both endpoints.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Support

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def nonneighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  univ.filter (fun w => w ≠ u ∧ ¬G.Adj u w)

def candidates (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  (nonneighbors G u).filter (fun w => (nonneighbors G u).card ≤ (nonneighbors G w).card)

def price (G : SimpleGraph V) [DecidableRel G.Adj] (C : ℝ) (u : V) : ℝ :=
  C / ((nonneighbors G u).card + 1)

/-- The positive-pin portion of the release lemma. One other pinned
user of a must remain, and the b-pins are left unchanged. -/
def PositiveRelease (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (C : ℝ) (a b : ℕ) : Prop :=
  ∀ (B A : Finset V), A.Nonempty → ∀ w ∉ A,
    ((pins (pins (Ω G L) b B) a (insert w A)).card : ℝ)
      ≤ price G C w * (pins (pins (Ω G L) b B) a A).card

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {a b q : ℕ} {C β η : ℝ}

theorem sum_price (G : SimpleGraph V) [DecidableRel G.Adj] (hC : 0 ≤ C) (u : V) :
    ∑ w ∈ candidates G u, price G C w ≤ C := by
  calc
    _ ≤ ∑ _ ∈ candidates G u, price G C u := by
      apply sum_le_sum
      intro w hw
      apply div_le_div_of_nonneg_left hC (by positivity)
      exact add_le_add_left (Nat.cast_le.mpr (mem_filter.mp hw).2) 1
    _ = (candidates G u).card * (C / ((nonneighbors G u).card + 1)) := by
      rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ C := by
      have hc : ((candidates G u).card : ℝ) ≤ (nonneighbors G u).card :=
        Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hc hC]

def extras (x : V → ℕ) (a : ℕ) (v : V) : Finset V := (users x a).erase v

def oriented (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ w ∈ S, if w ∈ candidates G u then (1 : ℝ) else 0

theorem pair_count (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : IsIndep G S) :
    (S.card : ℝ) ^ 2 ≤ S.card + 2 * oriented G S := by
  let c (u w : V) := if w ∈ candidates G u then (1 : ℝ) else 0
  have h (u : V) (hu : u ∈ S) (w : V) (hw : w ∈ S) :
      (1 : ℝ) ≤ (if w = u then 1 else 0) + c u w + c w u := by
    have hc (i j : V) : 0 ≤ c i j := by unfold c; split <;> norm_num
    by_cases he : w = u
    · rw [if_pos he]
      linarith [hc u w, hc w u]
    rw [if_neg he]
    rcases le_total (nonneighbors G u).card (nonneighbors G w).card with huw | hwu
    · have hmem : w ∈ candidates G u := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, he, hS u hu w hw⟩, huw⟩
      have : c u w = 1 := if_pos hmem
      linarith [hc w u]
    · have hmem : u ∈ candidates G w := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, Ne.symm he, hS w hw u hu⟩, hwu⟩
      have : c w u = 1 := if_pos hmem
      linarith [hc u w]
  have hsum := sum_le_sum (s := S) (fun u hu => sum_le_sum (s := S) (h u hu))
  have hd : (∑ u ∈ S, ∑ w ∈ S, if w = u then (1 : ℝ) else 0) = S.card := by
    simp
  have ht : (∑ u ∈ S, ∑ w ∈ S, c w u) = oriented G S := by rw [sum_comm]; rfl
  simp only [sum_add_distrib, hd, ht, sum_const, nsmul_eq_mul, mul_one] at hsum
  change (S.card : ℝ) * S.card ≤ S.card + oriented G S + oriented G S at hsum
  linarith

def marked (X : Finset (V → ℕ)) (a : ℕ) (v u : V) : Finset (V → ℕ) :=
  X.filter (fun x => u ∈ extras x a v)

theorem incidence (X : Finset (V → ℕ)) (a : ℕ) (v : V) (f : (V → ℕ) → V → ℝ) :
    ∑ x ∈ X, ∑ u ∈ extras x a v, f x u =
      ∑ u, ∑ x ∈ marked X a v u, f x u := by
  simp only [marked, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter]
  simp

theorem oriented_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset (V → ℕ)) (a : ℕ) (v : V) :
    ∑ x ∈ X, oriented G (extras x a v) =
      ∑ u, ∑ w ∈ candidates G u, ((marked (marked X a v u) a v w).card : ℝ) := by
  unfold oriented
  rw [incidence]
  apply sum_congr rfl
  intro u _
  rw [incidence]
  simp_rw [sum_ite_irrel, sum_const, nsmul_eq_mul, mul_one, mul_zero]
  rw [← sum_filter]
  simp

theorem marked_release (hC : 0 ≤ C) (hrel : PositiveRelease G L C a b)
    (B : Finset V) (v u w : V) (hw : w ∈ candidates G u) :
    let X := pins (pins (Ω G L) b B) a {v}
    ((marked (marked X a v u) a v w).card : ℝ)
      ≤ price G C w * (marked X a v u).card := by
  dsimp only
  have hn : 0 ≤ price G C w := by unfold price; positivity
  by_cases huv : u = v
  · subst u
    simp [marked, extras]
  by_cases hwv : w = v
  · subst w
    simp [marked, extras]
    positivity
  have hwu : w ≠ u := (mem_filter.mp (mem_filter.mp hw).1).2.1
  have h₁ : marked (pins (pins (Ω G L) b B) a {v}) a v u =
      pins (pins (Ω G L) b B) a {u,v} := by
    ext x
    simp [marked, extras, huv, and_assoc, and_left_comm, and_comm]
  rw [h₁]
  have h₂ : marked (pins (pins (Ω G L) b B) a {u,v}) a v w =
      pins (pins (Ω G L) b B) a (insert w {u,v}) := by
    ext x
    simp [marked, extras, hwv, and_assoc, and_left_comm, and_comm]
  rw [h₂]
  exact hrel B {u,v} (by simp) w (by simp [hwv,hwu])

theorem oriented_sum_le (hC : 0 ≤ C) (hrel : PositiveRelease G L C a b)
    (B : Finset V) (v : V) :
    let X := pins (pins (Ω G L) b B) a {v}
    ∑ x ∈ X, oriented G (extras x a v) ≤
      C * ∑ x ∈ X, ((extras x a v).card : ℝ) := by
  let X := pins (pins (Ω G L) b B) a {v}
  have hi : (∑ x ∈ X, ((extras x a v).card : ℝ)) =
      ∑ u, ((marked X a v u).card : ℝ) := by
    simpa using incidence X a v (fun _ _ => 1)
  dsimp only
  rw [oriented_sum, hi, mul_sum]
  refine sum_le_sum (fun u _ => ?_)
  calc
    _ ≤ ∑ w ∈ candidates G u, price G C w * (marked X a v u).card :=
          sum_le_sum (fun w hw => marked_release hC hrel B v u w hw)
    _ ≤ C * (marked X a v u).card := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_price G hC u) (by positivity)

private theorem second_moment_mean {α : Type*} (X : Finset α) (f : α → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (h : ∑ x ∈ X, f x ^ 2 ≤ M * ∑ x ∈ X, f x) :
    ∑ x ∈ X, f x ≤ M * X.card := by
  have hc : (∑ x ∈ X, f x) ^ 2 ≤ (X.card : ℝ) * ∑ x ∈ X, f x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ)) f
  have h' := hc.trans (mul_le_mul_of_nonneg_left h (by positivity))
  by_contra! ht
  have hp : 0 < ∑ x ∈ X, f x := lt_of_le_of_lt (by positivity) ht
  linarith only [h', mul_lt_mul_of_pos_right ht hp]

/-- Conditioned on a given a-user and any b-pins, the average number of
a-users is at most 2C+2. All inequalities are unnormalized. -/
theorem conditional_class_mean (hC : 0 ≤ C) (hrel : PositiveRelease G L C a b)
    (B : Finset V) (v : V) :
    let X := pins (pins (Ω G L) b B) a {v}
    ∑ x ∈ X, ((users x a).card : ℝ) ≤ (2 * C + 2) * X.card := by
  let X := pins (pins (Ω G L) b B) a {v}
  let e (x : V → ℕ) : ℝ := (extras x a v).card
  have hpair (x : V → ℕ) (hx : x ∈ X) :
      e x ^ 2 ≤ e x + 2 * oriented G (extras x a v) := by
    apply pair_count
    have hprop := (mem_Ω_iff G L x).mp (mem_pins.mp (mem_pins.mp hx).1).1
    intro u hu w hw huw
    have hu' := mem_users.mp (mem_erase.mp hu).2
    have hw' := mem_users.mp (mem_erase.mp hw).2
    exact hprop.2 u w huw (hu'.trans hw'.symm)
  have h₂ : ∑ x ∈ X, e x ^ 2 ≤ (2 * C + 1) * ∑ x ∈ X, e x := by
    have hs := sum_le_sum (s := X) hpair
    rw [sum_add_distrib, ← mul_sum] at hs
    have ho : ∑ x ∈ X, oriented G (extras x a v) ≤ C * ∑ x ∈ X, e x :=
      oriented_sum_le hC hrel B v
    linarith only [ho, hs]
  have hm := second_moment_mean X e (2 * C + 1) (by positivity) h₂
  have he (x : V → ℕ) (hx : x ∈ X) : ((users x a).card : ℝ) = e x + 1 := by
    have hv := mem_users.mpr ((mem_pins.mp hx).2 v (mem_singleton_self _))
    unfold e extras
    exact_mod_cast (card_erase_add_one hv).symm
  change ∑ x ∈ X, ((users x a).card : ℝ) ≤ (2 * C + 2) * X.card
  rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul]
  linarith only [hm]

/-- On a broad board a particular occurrence of a costs at most 2/(βq),
uniformly under any b-pins. -/
theorem broad_pin (H : Broad L q a β η (2 * C + 2)) (hab : a ≠ b)
    (hC : 0 ≤ C) (hrel : PositiveRelease G L C a b) (v : V) (B : Finset V) :
    ((pins (pins (Ω G L) b B) a {v}).card : ℝ)
      ≤ 2 / (β * q) * (pins (Ω G L) b B).card :=
  broad_pin_of_mean G H hab v B (conditional_class_mean hC hrel B v)

end

end Endpoint.Support
