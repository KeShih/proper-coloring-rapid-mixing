import Endpoint.PaletteTwoHopCount

/-! # Exterior degrees of roots and contacts in two-hop paths -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (S S₀ : Finset V)

/-- The sum over singleton sites outside the low exterior-degree class,
before normalizing by the palette size. -/
def cost (r : ℝ) (x : V → C) : ℝ :=
  ∑ w ∈ S \ S₀, taper G P (10 * r) x w * outside G S w

omit [DecidableEq C] in
private lemma contacts_size (hd : ∀ i, G.degree i + 2 ≤ P.card) (s : V) :
    ((contacts G S s).card : ℝ) ≤ P.card := by
  exact_mod_cast (card_le_card (show contacts G S s ⊆ G.neighborFinset s from
    inter_subset_left)).trans ((G.card_neighborFinset_eq_degree s).le.trans
      ((Nat.le_add_right _ _).trans (hd s)))

omit [DecidableEq C] in
private lemma incoming (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (B : V → ℝ) (hB : ∀ i, 0 ≤ B i) :
    (∑ s ∈ S, ∑ w ∈ contacts G S s, B w) ≤ (P.card : ℝ) * ∑ w ∈ S, B w := by
  have he (s : V) : contacts G S s = S.filter (fun w => G.Adj s w) := by
    ext w
    simp [contacts, and_comm]
  simp_rw [he, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun w _ => ?_
  have hre : S.filter (fun s => G.Adj s w) = contacts G S w := by
    rw [he]
    exact filter_congr fun i _ => G.adj_comm i w
  rw [← sum_filter, hre, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (contacts_size G P S hd w) (hB w)

private lemma point_charge {D z u α : ℝ} (hD : 0 ≤ D) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hα : 0 ≤ α)
    (h : D ≤ z ∨ D = α) : u * D ≤ u * z + α := by
  rcases h with h | h
  · exact (mul_le_mul_of_nonneg_left h hu).trans (le_add_of_nonneg_right hα)
  · exact (mul_le_of_le_one_left hD hu').trans (h.le.trans (le_add_of_nonneg_left
      (mul_nonneg hu hz)))

private def price (r : ℝ) (x : V → C) (s : V) : ℝ :=
  if s ∈ S₀ then 0 else taper G P (10 * r) x s * outside G S s

private lemma price_nonneg (r : ℝ) (x : V → C) (s : V) :
    0 ≤ price G P S S₀ r x s := by
  unfold price taper
  split <;> positivity

private lemma cost_eq (r : ℝ) (x : V → C) :
    (∑ s ∈ S, price G P S S₀ r x s) = cost G P S S₀ r x := by
  have he : S \ S₀ = S.filter (fun i => i ∉ S₀) := by ext i; simp
  simp only [cost, he, sum_filter, price, ite_not]

private lemma small_charge (x : V → C) (r χ : ℝ) (hχ : 0 ≤ χ)
    (h₀ : ∀ i ∈ S₀, (outside G S i : ℝ) ≤ χ * P.card / 100)
    (s w : V) (hw : (A G P x w : ℝ) ≤ 10 * r) :
    taper G P r x s * outside G S w ≤
      taper G P r x s * (χ * P.card / 100) + price G P S S₀ r x w := by
  apply point_charge (by positivity) (by positivity) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
    (price_nonneg G P S S₀ r x w)
  by_cases hm : w ∈ S₀
  · exact .inl (h₀ _ hm)
  · right
    simp [price, hm, taper, max_eq_right (sub_nonpos.mpr hw)]

private lemma contact_charge (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (x : V → C) (hx : x ∈ Ω G (fun _ => P)) (r χ : ℝ) (hr : 1 ≤ r) (hχ : 0 ≤ χ)
    (h₀ : ∀ i ∈ S₀, (outside G S i : ℝ) ≤ χ * P.card / 100)
    (s : V) (hs : (A G P x s : ℝ) ≤ 2 * r)
    (w : V) (hw : w ∈ contacts G S s) :
    taper G P r x s * outside G S w ≤
      taper G P r x s * (χ * P.card / 100) + price G P S S₀ r x w +
        (2 * P.card * taper G P r x s) * F G P x s w := by
  have ht := show 0 ≤ taper G P r x s from (Real.exp_pos _).le
  by_cases ha : (A G P x w : ℝ) ≤ 10 * r
  · exact (small_charge G P S S₀ x r χ hχ h₀ s w ha).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (F_nonneg G P x s w)))
  have hadj : G.Adj s w := (G.mem_neighborFinset ..).mp (mem_inter.mp hw).1
  have hb : (A G P x w : ℝ) ≤ b G P x s w + (A G P x s : ℝ) + 1 := by
    exact_mod_cast avail_le_b G P x s w hx hadj
  have hlarge : A G P x s < b G P x s w := by
    have : (A G P x s : ℝ) < b G P x s w := by linarith
    exact_mod_cast this
  have hout : (outside G S w : ℝ) ≤ P.card := by
    exact_mod_cast (card_le_card (show G.neighborFinset w \ S ⊆ G.neighborFinset w
      from sdiff_subset)).trans ((G.card_neighborFinset_eq_degree w).le.trans
        ((Nat.le_add_right _ _).trans (hd w)))
  apply le_add_of_nonneg_of_le
    (add_nonneg (by positivity) (price_nonneg G P S S₀ r x w))
  refine (mul_le_mul_of_nonneg_left hout ht).trans ?_
  simpa only [mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left (large_b G P x s w hx hadj hlarge)
      (show 0 ≤ taper G P r x s * P.card by positivity)

private lemma root_charge (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (x : V → C) (hx : x ∈ Ω G (fun _ => P)) (r χ : ℝ) (hr : 1 ≤ r) (hχ : 0 ≤ χ)
    (h₀ : ∀ i ∈ S₀, (outside G S i : ℝ) ≤ χ * P.card / 100)
    (s : V) (hs : s ∈ low G P S r x) :
    taper G P r x s * (P.card * (outside G S s : ℝ) +
        ∑ w ∈ contacts G S s, (outside G S w : ℝ)) ≤
      χ * (P.card : ℝ)^2 / 50 * taper G P r x s +
        P.card * price G P S S₀ r x s + (∑ w ∈ contacts G S s, price G P S S₀ r x w) +
        2 * P.card * (taper G P r x s * Ftot G P S x s) := by
  have hlow : (A G P x s : ℝ) ≤ 2 * r := (mem_filter.mp hs).2
  have hu : 0 ≤ taper G P r x s := (Real.exp_pos _).le
  have hroot := mul_le_mul_of_nonneg_left (small_charge G P S S₀ x r χ hχ h₀ s s
    (by linarith)) (Nat.cast_nonneg (α := ℝ) P.card)
  have hcon := sum_le_sum (contact_charge G P S S₀ hd x hx r χ hr hχ h₀ s hlow)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at hcon
  have hcount := mul_le_mul_of_nonneg_right (contacts_size G P S hd s)
    (show 0 ≤ taper G P r x s * (χ * P.card / 100) by positivity)
  unfold Ftot
  linarith only [hroot, hcon, hcount]

/-- The exterior-degree terms in both link estimates. Large palettes at
contacts pay through the direct redraw probability. At the other contacts
we reverse the order of summation to count each price at most once per neighbor. -/
theorem degree_bound (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (x : V → C) (hx : x ∈ Ω G (fun _ => P)) (r χ : ℝ) (hr : 1 ≤ r) (hχ : 0 ≤ χ)
    (h₀ : ∀ i ∈ S₀, (outside G S i : ℝ) ≤ χ * P.card / 100) :
    (∑ s ∈ low G P S r x, taper G P r x s * (P.card * (outside G S s : ℝ)
        + ∑ w ∈ contacts G S s, (outside G S w : ℝ))) ≤
      χ * (P.card : ℝ)^2 / 50 * Phi G P S r x + 2 * P.card * cost G P S S₀ r x +
      2 * P.card * (∑ s ∈ S, taper G P r x s * Ftot G P S x s) := by
  refine (sum_le_sum (root_charge G P S S₀ hd x hx r χ hr hχ h₀)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg
    (show low G P S r x ⊆ S from filter_subset _ _) ?_).trans ?_
  · intro s _ _
    have h₁ : 0 ≤ taper G P r x s := (Real.exp_pos _).le
    have h₂ := price_nonneg G P S S₀ r x s
    have h₃ := sum_nonneg (s := contacts G S s) (fun i _ => price_nonneg G P S S₀ r x i)
    have h₄ : 0 ≤ Ftot G P S x s := sum_nonneg fun i _ => F_nonneg G P x s i
    positivity
  · have hi := incoming G P S hd (price G P S S₀ r x) (price_nonneg G P S S₀ r x)
    rw [cost_eq] at hi
    simp only [sum_add_distrib, ← mul_sum, cost_eq, Phi]
    linarith only [hi]

end
end Endpoint.TwoHop
