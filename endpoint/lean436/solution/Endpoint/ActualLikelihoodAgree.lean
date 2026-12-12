import Endpoint.ReportLaw

/-! # Agreement on the original slots determines the report likelihood -/

namespace Endpoint.Routing

open Finset ReportLaw Reports Erasure

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (s : Finset V) (x y : V → Option C)

omit [Fintype V] [DecidableEq C] in
private lemma untested_outside (r : Index V C) (hw : weight s r ≠ 0) {v : V}
    (hv : v ∉ s) : tests r v = .any := by
  rcases r with _ | i | ⟨c,b,P,N⟩
  · rfl
  · have he : v ≠ i := by
      rintro rfl
      simp [weight,hv] at hw
    simp [tests,he]
  · rw [weight] at hw
    split at hw
    · rename_i h
      have hp : v ∉ P := fun h' => hv (h.2.1 h')
      have hn : v ∉ N := fun h' => hv (h.2.2.1 h')
      simp [tests,named,hp,hn]
    · contradiction

theorem slot_mass_congr (r : Index V C) (he : ∀ v ∈ s, x v = y v) :
    mass s x r = mass s y r := by
  by_cases hw : weight s r = 0
  · simp [mass,hw]
  have ht (v : V) : (tests r v).check (x v) = (tests r v).check (y v) := by
    by_cases hv : v ∈ s
    · rw [he v hv]
    · rw [untested_outside s r hw hv]
      rfl
  simp only [mass,ht]

omit [Fintype V] [DecidableEq V] in
theorem slot_legal_congr (he : ∀ v ∈ s, x v = y v) : legal s x = legal s y := by
  have h (c : C) : holders s x c = holders s y c :=
    filter_congr fun v hv => by rw [he v hv]
  simp only [legal,h]

theorem slot_ratio_congr (r : Index V C) (he : ∀ v ∈ s, x v = y v) :
    mass s x r / ((legal s x).card : ℝ) = mass s y r / ((legal s y).card : ℝ) := by
  rw [slot_mass_congr s x y r he,slot_legal_congr s x y he]

end Endpoint.Routing
