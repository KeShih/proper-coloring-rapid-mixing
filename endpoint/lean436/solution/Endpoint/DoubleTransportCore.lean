import Endpoint.FiberEnergy

/-! # Elimination and transport of the centred current -/

open Finset

namespace Endpoint.Forest

variable {S I K : Type*} [Fintype S] [Fintype I] [Fintype K] [DecidableEq I]

omit [Fintype I] [DecidableEq I] [Fintype S] in
private lemma optimize (F : Finset S) (τ : ℝ) (g z : S → ℝ)
    (hz : ∀ x ∈ F, z x =
      if τ = 1 ∧ F.card = 2 then (∑ y ∈ F, g y) - 2 * g x else 0) :
    (∑ x ∈ F, z x) = 0 ∧
    2 * (∑ x ∈ F, (g x + z x) ^ 2) - 2 * τ / F.card * ∑ x ∈ F, z x ^ 2 =
      fiberEnergy F τ g := by
  classical
  rw [sum_congr rfl hz,
    sum_congr rfl (fun x hx => congrArg (fun a => (g x + a) ^ 2) (hz x hx)),
    sum_congr rfl (fun x hx => congrArg (· ^ 2) (hz x hx)), fiberEnergy]
  by_cases h : τ = 1 ∧ F.card = 2
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h.2
    simp [h.1, hxy]
    ring
  · simp [h]

/-- On a two-point fibre with spare one the optimal correction exchanges
the two values of the total current. All other fibres use zero correction. -/
theorem Bracket.energy {A : K → S → ℝ} {b d : K → ℝ} {π : S → I} {τ : ℝ}
    (h : Bracket A b d π τ) (u : I → ℝ) :
    cost d (slow A b (u ∘ π)) ≤
      ∑ j, fiberEnergy (fiber π j) τ (total A (slow A b (u ∘ π))) := by
  let g := total A (slow A b (u ∘ π))
  let z := fun x => if τ = 1 ∧ (fiber π (π x)).card = 2 then
    (∑ y ∈ fiber π (π x), g y) - 2 * g x else 0
  have hf (j : I) := optimize (fiber π j) τ g z (fun x hx => by
    unfold z
    rw [(mem_filter.mp hx).2])
  refine (h u z (fun j => (hf j).1)).trans_eq ?_
  rw [← sum_fiberwise univ π (fun x => (g x + z x) ^ 2), mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => (hf j).2

variable {S' I' K' : Type*} [Fintype S'] [Fintype I'] [Fintype K'] [DecidableEq I']

omit [Fintype S] [Fintype I] [DecidableEq I] [Fintype S'] [Fintype I'] [DecidableEq I'] in
theorem quotient_equiv (s : S ≃ S') {π : S → I} {ρ : S' → I'}
    (hp : Function.Surjective π) (hq : Function.Surjective ρ)
    (he : ∀ x y, π x = π y ↔ ρ (s x) = ρ (s y)) :
    ∃ e : I ≃ I', ∀ x, e (π x) = ρ (s x) := by
  let f := fun i => ρ (s (hp i).choose)
  have hf (x) : f (π x) = ρ (s x) := (he _ _).mp (hp _).choose_spec
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro i j
    obtain ⟨x, rfl⟩ := hp i
    obtain ⟨y, rfl⟩ := hp j
    rw [hf, hf]
    exact (he x y).mpr
  · intro j
    obtain ⟨y, rfl⟩ := hq j
    obtain ⟨x, rfl⟩ := s.surjective y
    exact ⟨_, hf x⟩

/-- Reindex the energy inequality at once in the rows, colourings and
deletion states. The two projections need only have matching fibres. -/
theorem Bracket.transport_energy {A : K → S → ℝ} {A' : K' → S' → ℝ}
    {b d : K → ℝ} {b' d' : K' → ℝ} {π : S → I} {ρ : S' → I'} {τ : ℝ}
    (h : Bracket A' b' d' ρ τ) (k : K ≃ K') (s : S ≃ S')
    (hA : ∀ i x, A i x = A' (k i) (s x))
    (hb : ∀ i, b i = b' (k i)) (hd : ∀ i, d i = d' (k i))
    (hp : Function.Surjective π) (hq : Function.Surjective ρ)
    (he : ∀ x y, π x = π y ↔ ρ (s x) = ρ (s y)) (u : I → ℝ) :
    cost d (slow A b (u ∘ π)) ≤
      ∑ j, fiberEnergy (fiber π j) τ (total A (slow A b (u ∘ π))) := by
  obtain ⟨e, hπ⟩ := quotient_equiv s hp hq he
  let a := slow A b (u ∘ π)
  let a' := slow A' b' ((u ∘ e.symm) ∘ ρ)
  have ha (i) : a i = a' (k i) := by
    unfold a a' slow coeff
    rw [hb, ← Equiv.sum_comp s (fun x => A' (k i) x * ((u ∘ e.symm) ∘ ρ) x)]
    simp only [hA, Function.comp_apply, ← hπ, e.symm_apply_apply]
  have hg (x) : total A a x = total A' a' (s x) := by
    unfold total
    rw [← Equiv.sum_comp k (fun i => A' i (s x) * a' i)]
    simp only [hA, ha]
  have hf (j) : (fiber π j).map s.toEmbedding = fiber ρ (e j) := by
    ext y
    obtain ⟨x, rfl⟩ := s.surjective y
    simp [fiber, ← hπ]
  have hc : cost d a = cost d' a' := by
    unfold cost
    rw [← Equiv.sum_comp k (fun i => d' i * a' i ^ 2)]
    simp only [hd, ha]
  refine hc.trans_le ((h.energy (u ∘ e.symm)).trans_eq ?_)
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun j _ => ?_
  change fiberEnergy (fiber ρ (e j)) τ (total A' a') =
    fiberEnergy (fiber π j) τ (total A a)
  simp only [← hf, fiberEnergy, card_map, sum_map, Equiv.toEmbedding_apply, hg]

end Endpoint.Forest
