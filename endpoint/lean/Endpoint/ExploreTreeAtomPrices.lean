import Endpoint.ExploreTreeAtomSatellites

/-! # Prices for the island and satellite partition

On an ordinary singleton the only possible user is the entrance itself.
Hence neither an island moment nor a satellite budget enters its price.
-/

namespace Endpoint.Explore.BlockLayout

open Finset Real

variable {I V C : Type*} {U : I → Type*} [DecidableEq I] [DecidableEq V]
  [∀ i, Fintype (U i)] (T : I → Finset V) (O : Finset V)
  (hT : Set.PairwiseDisjoint Set.univ T) (hTO : ∀ i, Disjoint (T i) O)
  (P : Finset C) (w : ∀ i, U i → ℝ) (p : V → ℝ)
  (rows : ∀ i, U i → Finset V) (r : V → ℝ)

/-- It suffices to check prices on island rows, satellites and ordinary
singletons separately. The full satellite budget is charged at most once. -/
theorem LocalPrices.of_satellites (Y : I → Finset V) (u : ℝ) (L' : V → ℝ)
    (cap base M A L : I → ℝ)
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s) (hr : ∀ v, 0 ≤ r v)
    (hY : ∀ i t, rows i t ⊆ Y i)
    (hlo : ∀ i, ∀ v ∈ Y i, 0 ≤ L' v) (hcap : ∀ i, ∀ v ∈ Y i, L' v ≤ cap i)
    (hm : ∀ i, (∑ z, w i z * exp (u * (rows i z).card)) ≤ base i)
    (hh : ∀ i, ∀ v ∈ Y i, hit (w i) (rows i) (u + cap i) v ≤ M i)
    (hA : ∀ i, base i + M i * (∑ v ∈ Y i, L' v) ≤ A i)
    (hL : ∀ i, (∑ s ∈ T i, P.card * (p s * exp (u + L' s))) ≤ L i)
    (hi : ∀ i, ∀ v ∈ Y i, M i * exp (L i) ≤ r v)
    (hs : ∀ i, ∀ s ∈ T i,
      A i * (P.card * (p s * exp (u + L' s)) * exp (L i)) ≤ r s)
    (ho : ∀ s ∈ O, P.card * (p s * exp (u + L' s)) ≤ r s) :
    LocalPrices (ofSatellites T O hT hTO) P
      (fun i z => w i z * exp (u * (rows i z).card + ∑ v ∈ rows i z, L' v))
      (fun s => p s * exp (u + L' s)) rows (Function.Embedding.refl V) r := by
  have hT' (i : I) :
      (∑ s : ↥(T i), P.card * (p s * exp (u + L' s))) ≤ L i := by
    rw [← attach_eq_univ, sum_attach (T i) (fun s => P.card * (p s * exp (u + L' s)))]
    exact hL i
  refine LocalPrices.of_moments (ofSatellites T O hT hTO) P w p rows
    (Function.Embedding.refl V) r Y u L' cap base M
    (Sum.elim A fun _ => 1) (Sum.elim L fun _ => 0)
    hw hp hr hY (ofSatellites_card T O hT hTO) hlo hcap hm hh ?_ ?_ ?_ ?_ ?_
  · intro b
    rw [← attach_eq_univ, prod_attach _ (fun i => base i + M i * ∑ v ∈ Y i, L' v)]
    cases b with
    | inl i => simpa [ofSatellites] using hA i
    | inr s => simp [ofSatellites]
  · rintro (i | s) h
    · exact hT' i
    · simp [ofSatellites] at h
  · rintro (i | x) s
    · refine le_trans ?_ (hT' i)
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun t _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp t) (exp_pos _).le)
    · have he : univ.erase s = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun t ht => (mem_erase.mp ht).1 ?_
        exact Subtype.ext (card_le_one_iff.mp
          (show ((ofSatellites T O hT hTO).sites (.inr x)).card ≤ 1 by
            simp [ofSatellites]) t.property s.property)
      rw [he, sum_empty]
      exact le_rfl
  · rintro (i | s) ⟨j, hj⟩ v hv
    · obtain rfl : j = i := mem_singleton.mp hj
      exact hi j v hv
    · exact (notMem_empty j hj).elim
  · rintro (i | x) ⟨s, hs'⟩
    · exact hs i s hs'
    · obtain rfl : s = x.val := mem_singleton.mp hs'
      simpa using ho x x.property

end Endpoint.Explore.BlockLayout
