import Endpoint.SupportReleaseInverse
import Endpoint.ReleaseRare
import Endpoint.SupportBroad

/-! # Release of a positive pin on a dense island

The switch count on the good part of a family costs 4892. The bound for
the discarded part doubles this constant. It applies with no hypothesis
on individual columns or on the number of other positive pins.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {p P : Finset C} {L : V → Finset C}
  {d : ℕ} {v : V} {a : C} {F T : Finset (V → C)}

theorem ReleaseTo.count (hd : Dense G P L d) (h : ReleaseTo G p L v a F T)
    (hp : p.card ≤ 2)
    (hclosed : ∀ x ∈ F, ∀ w : V, ∀ c ∈ avail G L x w,
      x w ∉ p → c ∉ p → recolor x w c ∈ F)
    (hlarge : ∀ x ∈ F, K P L x < 16 * ((vacancies P L x).card + 1) →
      1000 < (nonneighbors G v).card ∨ 6 ≤ (vacancies P L x).card) :
    ((nonneighbors G v).card + 1) * F.card ≤ 9784 * T.card := by
  let S := F.filter (fun x => K P L x < 16 * ((vacancies P L x).card + 1))
  have hS : S ⊆ F := filter_subset _ _
  have hr : ReleaseTo G p L v a S T :=
    ⟨hS.trans h.legal, fun x hx => h.mark x (hS hx), h.color,
      fun x hx => h.accepts x (hS hx)⟩
  have h₁ : F.card ≤ 2 * S.card := hd.rare_card hp h.legal hclosed
  have h₂ := hr.good_count hd hp (fun _ hx => (mem_filter.mp hx).2)
    (fun x hx => hlarge x (hS hx) (mem_filter.mp hx).2)
  calc
    _ ≤ ((nonneighbors G v).card + 1) * (2 * S.card) := Nat.mul_le_mul_left _ h₁
    _ = 2 * (((nonneighbors G v).card + 1) * S.card) := by ring
    _ ≤ 2 * (4892 * T.card) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

end Endpoint.Release

namespace Endpoint.Support

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset ℕ} {L : V → Finset ℕ}
  {d a b : ℕ} {C : ℝ}

lemma nonneighbors_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    nonneighbors G v = Release.nonneighbors G v := by
  ext w
  simp [nonneighbors, Release.nonneighbors]

theorem price_bound {v : V} {F T : Finset (V → ℕ)} (hC : 9784 ≤ C)
    (hc : ((Release.nonneighbors G v).card + 1) * F.card ≤ 9784 * T.card) :
    (F.card : ℝ) ≤ price G C v * T.card := by
  unfold price
  rw [nonneighbors_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact (show (((Release.nonneighbors G v).card : ℝ) + 1) * F.card ≤ 9784 * T.card
      by exact_mod_cast hc).trans (mul_le_mul_of_nonneg_right hC (by positivity))

theorem pins_closed (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (a b : ℕ) (A B : Finset V) :
    ∀ x ∈ pins (pins (Ω G L) b B) a A, ∀ w : V, ∀ c ∈ avail G L x w,
      x w ∉ ({a,b} : Finset ℕ) → c ∉ ({a,b} : Finset ℕ) →
        recolor x w c ∈ pins (pins (Ω G L) b B) a A := by
  intro x hx w c hc hw _
  obtain ⟨hx,hA⟩ := mem_pins.mp hx
  obtain ⟨hx,hB⟩ := mem_pins.mp hx
  refine mem_pins.mpr ⟨mem_pins.mpr ⟨recolor_mem_Ω hx hc, ?_⟩, ?_⟩
  · intro u hu
    have hne : u ≠ w := by
      rintro rfl
      exact hw (by simp [hB _ hu])
    simpa [recolor,hne] using hB u hu
  · intro u hu
    have hne : u ≠ w := by
      rintro rfl
      exact hw (by simp [hA _ hu])
    simpa [recolor,hne] using hA u hu

theorem pin_release_to (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (hab : a ≠ b) (A B : Finset V) (v : V) (hv : v ∉ A) :
    Release.ReleaseTo G {a,b} L v a
      (pins (pins (Ω G L) b B) a (insert v A)) (pins (pins (Ω G L) b B) a A) := by
  refine ⟨fun _ hx => (mem_pins.mp (mem_pins.mp hx).1).1,
    fun _ hx => (mem_pins.mp hx).2 v (mem_insert_self _ _), by simp, ?_⟩
  intro x hx y hy hdel
  obtain ⟨hx,hA⟩ := mem_pins.mp hx
  have hB := (mem_pins.mp hx).2
  refine mem_pins.mpr ⟨mem_pins.mpr ⟨hy, ?_⟩, ?_⟩
  · intro u hu
    apply (hdel u b (by simp)).mpr
    refine ⟨?_, hB u hu⟩
    rintro rfl
    exact hab ((hA _ (mem_insert_self _ _)).symm.trans (hB _ hu))
  · intro u hu
    exact (hdel u a (by simp)).mpr ⟨fun h => hv (h ▸ hu), hA _ (mem_insert_of_mem hu)⟩

/-- The positive-pin estimate used in the broad-board argument. -/
theorem positiveRelease (hd : Release.Dense G P L d) (hab : a ≠ b) (hC : 9784 ≤ C) :
    PositiveRelease G L C a b := by
  intro B A _ v hv
  apply price_bound hC
  by_cases hD : 1000 < (Release.nonneighbors G v).card
  · exact (pin_release_to G L hab A B v hv).count hd
      (by exact (card_insert_le _ _).trans (by simp))
      (pins_closed G L a b (insert v A) B) (fun _ _ _ => Or.inl hD)
  · have hsub : pins (pins (Ω G L) b B) a (insert v A) ⊆ pins (pins (Ω G L) b B) a A :=
      fun _ hx => mem_pins.mpr ⟨(mem_pins.mp hx).1, fun _ hu =>
        (mem_pins.mp hx).2 _ (mem_insert_of_mem hu)⟩
    exact Nat.mul_le_mul (by omega) (card_le_card hsub)

/-- The broad-board support estimate with the release hypotheses discharged. -/
theorem dense_broad_probability {q : ℕ} {β η : ℝ}
    (hd : Release.Dense G (range q) L d)
    (Ha : Broad L q a β η (2 * C + 2)) (Hb : Broad L q b β η (2 * C + 2))
    (hβ : β ≤ 1) (hab : a ≠ b) (hC : 9784 ≤ C)
    (hΩ : (Ω G L).Nonempty) (A B : Finset V) :
    finE (Ω G L) (fun x => if users x a = A ∧ users x b = B then (1 : ℝ) else 0)
      ≤ (β ^ 2)⁻¹ * weight G q C A B :=
  broad_probability Ha Hb hβ hab (by linarith) (positiveRelease hd hab hC)
    (positiveRelease hd hab.symm hC) hΩ A B

end Endpoint.Support
