import Optimal.Base

/-!
# Independence across a cut without edges

Exchanging the colours of one side between two pinned colourings is an involution.
Averaging over pairs gives independence of the restrictions to the two sides.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal.Split

private lemma mean_product {α : Type*} (T : Finset α) (g h : α → ℝ) :
    finE (T ×ˢ T) (fun z => g z.1 * h z.2) = finE T g * finE T h := by
  unfold finE
  rw [sum_product, card_product, Nat.cast_mul, div_mul_div_comm, sum_mul]
  simp_rw [mul_sum]

variable {V : Type} [DecidableEq V]

/-- Data fixed when only the vertices of `a` may vary. -/
def outside (a : Finset V) (x : V → ℕ) (i : {v // v ∉ a}) := x i

private def combine (a : Finset V) (x y : V → ℕ) (v : V) :=
  if v ∈ a then y v else x v

private def exchange (a : Finset V) (p : (V → ℕ) × (V → ℕ)) :=
  (combine a p.1 p.2, combine a p.2 p.1)

private lemma exchange_twice (a : Finset V) (p : (V → ℕ) × (V → ℕ)) :
    exchange a (exchange a p) = p := by
  ext i <;> by_cases hi : i ∈ a <;> simp [exchange, combine, hi]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s a b : Finset V} {σ x y : V → ℕ}

lemma fiber (ha : a ⊆ s) (hx : x ∈ pinned G L s σ) :
    (pinned G L s σ).filter (fun y => outside a y = outside a x) = pinned G L a x := by
  ext y
  simp only [pinned, mem_filter]
  constructor
  · rintro ⟨⟨hy, -⟩, h⟩
    exact ⟨hy, fun i hi => congrFun h ⟨i, hi⟩⟩
  · rintro ⟨hy, h⟩
    refine ⟨⟨hy, fun i hi => ?_⟩, funext fun i => h i i.2⟩
    exact (h i (fun hia => hi (ha hia))).trans ((mem_filter.mp hx).2 i hi)

private lemma agree (hx : x ∈ pinned G L (a ∪ b) σ) (hy : y ∈ pinned G L (a ∪ b) σ)
    (i : V) (hia : i ∉ a) (hib : i ∉ b) : x i = y i := by
  have hi : i ∉ a ∪ b := by simp [hia, hib]
  exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm

private lemma combine_mem (hn : ∀ i ∈ a, ∀ j ∈ b, ¬ G.Adj i j)
    (hx : x ∈ pinned G L (a ∪ b) σ) (hy : y ∈ pinned G L (a ∪ b) σ) :
    combine a x y ∈ pinned G L (a ∪ b) σ := by
  have hpx := (mem_Ω_iff G L x).mp (mem_filter.mp hx).1
  have hpy := (mem_Ω_iff G L y).mp (mem_filter.mp hy).1
  refine mem_filter.mpr ⟨(mem_Ω_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact ite_mem.mpr ⟨fun _ => hpy.1 i, fun _ => hpx.1 i⟩
  · intro i j hij
    by_cases hi : i ∈ a
    · rw [combine, if_pos hi, combine]
      split
      · exact hpy.2 i j hij
      · rename_i hj
        rw [agree hx hy j hj (fun hjb => hn i hi j hjb hij)]
        exact hpy.2 i j hij
    · rw [combine, if_neg hi, combine]
      split
      · rename_i hj
        rw [agree hx hy i hi (fun hib => hn j hj i hib hij.symm)]
        exact hpy.2 i j hij
      · exact hpx.2 i j hij
  · intro i hi
    rw [combine, if_neg (fun hia => hi (mem_union_left _ hia))]
    exact (mem_filter.mp hx).2 i hi

/-- Conditional means over the two parts have zero covariance. -/
lemma mean_pair (hn : ∀ i ∈ a, ∀ j ∈ b, ¬ G.Adj i j) (f : (V → ℕ) → ℝ) :
    let T := pinned G L (a ∪ b) σ
    finE T (fun x => given T (outside a) f x * given T (outside b) f x) =
      finE T f * finE T f := by
  intro T
  let g := given T (outside a) f
  let h := given T (outside b) f
  have hmem (p) (hp : p ∈ T ×ˢ T) : exchange a p ∈ T ×ˢ T := by
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨combine_mem hn hx hy, combine_mem hn hy hx⟩
  have he (p) (hp : p ∈ T ×ˢ T) :
      g p.1 * h p.2 = (g (exchange a p).1 * h (exchange a p).1) * 1 := by
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have h₁ : outside a (exchange a p).1 = outside a p.1 := by
      funext i
      exact if_neg i.2
    have h₂ : outside b (exchange a p).1 = outside b p.2 := by
      funext i
      by_cases hi : i.val ∈ a
      · exact if_pos hi
      · exact (if_neg hi).trans (agree hx hy i hi i.2)
    simp only [g, h, given, h₁, h₂, mul_one]
  rcases T.eq_empty_or_nonempty with ht | ht
  · simp [ht, finE]
  calc
    _ = finE (T ×ˢ T) (fun p => (g p.1 * h p.1) * 1) := by
      rw [mean_product T (fun x => g x * h x) (fun _ => 1), finE_const T ht, mul_one]
    _ = finE (T ×ˢ T) (fun p => g p.1 * h p.2) := by
      unfold finE
      congr 1
      exact (sum_bij' (fun p _ => exchange a p) (fun p _ => exchange a p)
        hmem hmem (fun p _ => exchange_twice a p) (fun p _ => exchange_twice a p) he).symm
    _ = _ := by rw [mean_product, show finE T g = finE T f from finE_given T _ f,
      show finE T h = finE T f from finE_given T _ f]

end Optimal.Split
