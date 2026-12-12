import Endpoint.SupportMean

/-! # Exact two-color support on a broad island

The two retained users cost at most 2/(βq) each. The remaining users cost
only their positive-pin release factors. All bounds use counts, including
when the conditional board admits no coloring.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Support

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def anchor (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (h : A.Nonempty) : V :=
  (exists_min_image A (fun u => (nonneighbors G u).card) h).choose

theorem anchor_spec (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (h : A.Nonempty) :
    anchor G A h ∈ A ∧ ∀ u ∈ A,
      (nonneighbors G (anchor G A h)).card ≤ (nonneighbors G u).card :=
  (exists_min_image A (fun u => (nonneighbors G u).card) h).choose_spec

def classWeight (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (C : ℝ)
    (A : Finset V) : ℝ :=
  if h : A.Nonempty then
    2 / (q : ℝ) * ∏ w ∈ A.erase (anchor G A h), price G C w
  else 1

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (C : ℝ)
    (A B : Finset V) : ℝ :=
  if Disjoint A B ∧ IsIndep G A ∧ IsIndep G B then
    classWeight G q C A * classWeight G q C B * 2 ^ (A.card + B.card - 127)
  else 0

def exactSupport (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (a b : ℕ) (A B : Finset V) : Finset (V → ℕ) :=
  (Ω G L).filter (fun x => users x a = A ∧ users x b = B)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {a b q : ℕ} {C β η : ℝ}

theorem classWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hC : 0 ≤ C) (A : Finset V) : 0 ≤ classWeight G q C A := by
  unfold classWeight
  split
  · exact mul_nonneg (by positivity) (prod_nonneg fun w _ => by unfold price; positivity)
  · exact zero_le_one

/-- Multiply the release factors while keeping an arbitrary anchor. -/
theorem extra_pins (hC : 0 ≤ C) (hrel : PositiveRelease G L C a b)
    (B : Finset V) (v : V) (U : Finset V) (hv : v ∉ U) :
    ((pins (pins (Ω G L) b B) a (insert v U)).card : ℝ)
      ≤ (∏ w ∈ U, price G C w) * (pins (pins (Ω G L) b B) a {v}).card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert w U hw ih =>
    have hvw : v ≠ w := fun h => hv (h.symm ▸ mem_insert_self w U)
    have hvU : v ∉ U := fun h => hv (mem_insert_of_mem h)
    rw [insert_comm, prod_insert hw, mul_assoc]
    apply (hrel B (insert v U) (insert_nonempty _ _) w (by simp [hw, Ne.symm hvw])).trans
    exact mul_le_mul_of_nonneg_left (ih hvU) (by unfold price; positivity)

theorem class_pins (H : Broad L q a β η (2 * C + 2)) (hβ : β ≤ 1) (hab : a ≠ b)
    (hC : 0 ≤ C) (hrel : PositiveRelease G L C a b) (A B : Finset V) :
    ((pins (pins (Ω G L) b B) a A).card : ℝ)
      ≤ (β⁻¹ * classWeight G q C A) * (pins (Ω G L) b B).card := by
  have hp := H.beta_pos
  by_cases h : A.Nonempty
  · let v := anchor G A h
    have hv : v ∈ A := (anchor_spec G A h).1
    have he := extra_pins hC hrel B v (A.erase v) (notMem_erase v A)
    rw [insert_erase hv] at he
    apply he.trans
    apply (mul_le_mul_of_nonneg_left (broad_pin H hab hC hrel v B)
      (prod_nonneg (s := A.erase v) (f := price G C)
        (fun w _ => by unfold price; positivity))).trans
    unfold classWeight
    rw [dif_pos h]
    dsimp only [v]
    exact le_of_eq (by ring)
  · obtain rfl := not_nonempty_iff_eq_empty.mp h
    have hinv : 1 ≤ β⁻¹ := (one_le_inv₀ hp).2 hβ
    have hs : pins (pins (Ω G L) b B) a ∅ = pins (Ω G L) b B := by ext; simp
    rw [hs]
    simp only [classWeight, Finset.not_nonempty_empty, ↓reduceDIte, mul_one]
    exact le_mul_of_one_le_left (by positivity) hinv

/-- Two positive classes cost at most one inverse breadth apiece. -/
theorem broad_pins (Ha : Broad L q a β η (2 * C + 2))
    (Hb : Broad L q b β η (2 * C + 2)) (hβ : β ≤ 1) (hab : a ≠ b) (hC : 0 ≤ C)
    (hra : PositiveRelease G L C a b) (hrb : PositiveRelease G L C b a)
    (A B : Finset V) :
    ((pins (pins (Ω G L) b B) a A).card : ℝ)
      ≤ (β ^ 2)⁻¹ * (classWeight G q C A * classWeight G q C B) * (Ω G L).card := by
  have hp := Ha.beta_pos
  have h₁ := class_pins Ha hβ hab hC hra A B
  have h₂ := class_pins Hb hβ hab.symm hC hrb B ∅
  have hempty : pins (Ω G L) a ∅ = Ω G L := by ext; simp
  rw [hempty] at h₂
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (by positivity) (classWeight_nonneg G q hC A))).trans
  exact le_of_eq (by ring)

theorem exactSupport_subset (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (a b : ℕ) (A B : Finset V) :
    exactSupport G L a b A B ⊆ pins (pins (Ω G L) b B) a A := by
  intro x hx
  obtain ⟨hΩ, rfl, rfl⟩ := mem_filter.mp hx
  exact mem_pins.mpr ⟨mem_pins.mpr ⟨hΩ, fun _ hu => mem_users.mp hu⟩,
    fun _ hu => mem_users.mp hu⟩

theorem exactSupport_valid {A B : Finset V} (hab : a ≠ b)
    (h : (exactSupport G L a b A B).Nonempty) :
    Disjoint A B ∧ IsIndep G A ∧ IsIndep G B := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨hΩ, rfl, rfl⟩ := mem_filter.mp hx
  have hproper := (mem_Ω_iff G L x).mp hΩ
  have hi (c : ℕ) : IsIndep G (users x c) := by
    intro u hu w hw huw
    exact hproper.2 u w huw ((mem_users.mp hu).trans (mem_users.mp hw).symm)
  refine ⟨Finset.disjoint_left.mpr ?_, hi a, hi b⟩
  intro u hu hv
  exact hab ((mem_users.mp hu).symm.trans (mem_users.mp hv))

/-- The broad-board estimate B5 for exact labeled supports. Overlapping
or nonindependent prescriptions have weight zero. -/
theorem broad_support (Ha : Broad L q a β η (2 * C + 2))
    (Hb : Broad L q b β η (2 * C + 2)) (hβ : β ≤ 1) (hab : a ≠ b) (hC : 0 ≤ C)
    (hra : PositiveRelease G L C a b) (hrb : PositiveRelease G L C b a)
    (A B : Finset V) :
    ((exactSupport G L a b A B).card : ℝ)
      ≤ (β ^ 2)⁻¹ * weight G q C A B * (Ω G L).card := by
  have hp := Ha.beta_pos
  have hcA := classWeight_nonneg G q hC A
  have hcB := classWeight_nonneg G q hC B
  unfold weight
  split
  · apply (Nat.cast_le.mpr (card_le_card (exactSupport_subset G L a b A B))).trans
    apply (broad_pins Ha Hb hβ hab hC hra hrb A B).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · rename_i h
    have hempty : exactSupport G L a b A B = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun he => h (exactSupport_valid hab he))
    simp [hempty]

/-- Choose η before q. This suffices for the donor margin in Broad. -/
theorem donor_scale {M : ℝ} (hη : (2 + M) * η ≤ β / 4) (hq : 8 ≤ β * q) :
    2 + (2 + M) * η * q ≤ β * q / 2 := by
  linarith only [hq, mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg q : 0 ≤ (q : ℝ))]

/-- Probability form of B5 in the uniform conditional law. -/
theorem broad_probability (Ha : Broad L q a β η (2 * C + 2))
    (Hb : Broad L q b β η (2 * C + 2)) (hβ : β ≤ 1) (hab : a ≠ b) (hC : 0 ≤ C)
    (hra : PositiveRelease G L C a b) (hrb : PositiveRelease G L C b a)
    (hΩ : (Ω G L).Nonempty) (A B : Finset V) :
    finE (Ω G L) (fun x => if users x a = A ∧ users x b = B then (1 : ℝ) else 0)
      ≤ (β ^ 2)⁻¹ * weight G q C A B := by
  have hp : 0 < ((Ω G L).card : ℝ) := by exact_mod_cast card_pos.mpr hΩ
  rw [finE, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, div_le_iff₀ hp]
  exact broad_support Ha Hb hβ hab hC hra hrb A B

end

end Endpoint.Support
