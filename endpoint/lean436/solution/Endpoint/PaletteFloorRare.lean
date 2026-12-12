import Endpoint.LinkExterior
import Endpoint.ReleaseRare

/-! # Weighted vacancy tails under the original law

Every true exterior gives a dense list board on the island. A probability
estimate uniform in the exterior transfers to the squared test by subtracting
the conditional mean, with a single error in the actual block variance.
-/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.Pinning Endpoint.Release

namespace Endpoint.PaletteFloor

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (Y : Finset V)

noncomputable section

/-- The block variance with precisely the exterior fixed. -/
def blockVar (f : (V → C) → ℝ) : ℝ :=
  finE (Ω G (fun _ => P)) (fun s => finVar (pinned G (fun _ => P) Y s) f)

/-- A bound on the order error and internal nondegree, measured in rows. -/
structure Near (d : ℕ) : Prop where
  large : 1000 ≤ P.card
  small : 1000 * d ≤ P.card
  lower : P.card ≤ Y.card + d
  upper : Y.card ≤ P.card + d
  degree : ∀ i : Y, Y.card ≤ (G.induce (Y : Set V)).degree i + 1 + d
  spare : ∀ i, G.degree i + 2 ≤ P.card

theorem exterior_dense {d : ℕ} (hd : Near G P Y d) (s : V → C) :
    Release.Dense (G.induce (Y : Set V)) P (exteriorList G P Y s) d := by
  have hc : Fintype.card ↥(Y : Set V) = Y.card := Fintype.card_coe Y
  exact ⟨hd.large, hd.small, by rw [hc]; exact hd.lower, by rw [hc]; exact hd.upper,
    by rw [hc]; exact hd.degree, fun _ => sdiff_subset, exterior_spare G P Y s hd.spare⟩

/-- Transfer any uniform tilted event bound on the induced board to the
full distribution. No union over possible exterior assignments is needed. -/
theorem event_transfer (bad : (V → C) → Prop) [DecidablePred bad]
    (m f : (V → C) → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hm : ∀ x ∈ Ω G (fun _ => P), 0 ≤ m x ∧ m x ≤ 1)
    (hbad : ∀ s ∈ Ω G (fun _ => P),
      let T := Ω (G.induce (Y : Set V)) (exteriorList G P Y s)
      (∑ x ∈ T with bad (paste Y s x), m (paste Y s x)) ≤
        κ * ∑ x ∈ T, m (paste Y s x)) :
    finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * (if bad x then m x else 0)) ≤
      4 * κ * finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * m x) +
      (2 + 4*κ) * blockVar G P Y f := by
  let g := fun x => if bad x then m x else 0
  have hcond (s : V → C) (hs : s ∈ Ω G (fun _ => P)) :
      finE (pinned G (fun _ => P) Y s) (fun x => f x ^ 2 * g x) ≤
      4 * κ * finE (pinned G (fun _ => P) Y s) (fun x => f x ^ 2 * m x) +
      (2 + 4*κ) * finVar (pinned G (fun _ => P) Y s) f := by
    have h1 (x : V → C) (hx : x ∈ pinned G (fun _ => P) Y s) := hm x (mem_filter.mp hx).1
    have hg (x : V → C) (hx : x ∈ pinned G (fun _ => P) Y s) : 0 ≤ g x ∧ g x ≤ 1 := by
      by_cases h : bad x
      · simpa [g, h] using h1 x hx
      · simp [g, h]
    have hc : finE (pinned G (fun _ => P) Y s) g ≤
        κ * finE (pinned G (fun _ => P) Y s) m := by
      rw [pinned_mean G P Y hs, pinned_mean G P Y hs, finE, finE, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have h := hbad s hs
      dsimp only at h
      rw [sum_filter] at h
      exact h
    simpa only [mul_one] using square_transfer _ f g m hκ hg h1 hc
  have h := finE_mono (Ω G (fun _ => P)) hcond
  rw [finE_add, finE_smul, finE_smul, average_exterior, average_exterior] at h
  exact h

/-- This event refers to the lists determined by the current exterior. -/
def lowVacancies (s : V → C) : Prop :=
  let L := exteriorList G P Y s
  let x := fun i : Y => s i.val
  17 * (vacancies P L x).card < K P L x

instance (s : V → C) : Decidable (lowVacancies G P Y s) := by
  unfold lowVacancies
  infer_instance

theorem exteriorList_paste (s : V → C) (x : Y → C) :
    exteriorList G P Y (paste Y s x) = exteriorList G P Y s := by
  funext i
  ext c
  rw [exteriorList_mem, exteriorList_mem]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hj
  rw [paste_out Y s x j hj]

theorem lowVacancies_paste (s : V → C) (x : Y → C) :
    lowVacancies G P Y (paste Y s x) ↔
      17 * (vacancies P (exteriorList G P Y s) x).card < K P (exteriorList G P Y s) x := by
  simp only [lowVacancies, exteriorList_paste, paste_in]

/-- The tilted exception in the low-vacancy count, on the initial graph. -/
theorem lowVacancies_test {d : ℕ} (hd : Near G P Y d)
    (m f : (V → C) → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ x ∈ Ω G (fun _ => P), 0 ≤ m x ∧ m x ≤ 1)
    (htilt : ∀ a ∈ Ω G (fun _ => P), ∀ b ∈ Ω G (fun _ => P),
      (univ.filter fun i => a i ≠ b i).card ≤ 1 → m a ≤ A * m b) :
    let κ := 192 * A * d / P.card
    finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * (if lowVacancies G P Y x then m x else 0)) ≤
      4 * κ * finE (Ω G (fun _ => P)) (fun x => f x ^ 2 * m x) +
      (2 + 4*κ) * blockVar G P Y f := by
  dsimp only
  apply event_transfer G P Y _ m f (by positivity) hm
  intro s hs
  dsimp only
  simp only [lowVacancies_paste]
  apply (exterior_dense G P Y hd s).rare_free hA
  · exact fun x hx => (hm _ (mem_filter.mp (paste_pinned G P Y hs hx)).1).1
  · intro x hx i c hy
    apply htilt _ (mem_filter.mp (paste_pinned G P Y hs hx)).1 _
      (mem_filter.mp (paste_pinned G P Y hs hy)).1
    rw [paste_distance]
    have hsub : (univ.filter fun j => x j ≠ recolor x i c j) ⊆ {i} := by
      intro j hj
      rw [mem_singleton]
      by_contra hn
      exact (mem_filter.mp hj).2 (by simp [recolor, hn])
    exact (card_le_card hsub).trans (by simp)

end

end Endpoint.PaletteFloor
