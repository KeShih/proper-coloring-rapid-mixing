import Thermal.Factors
open Finset Potts Function
open Optimal.Split (outside)
noncomputable section
namespace Thermal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {x σ y : V → ℕ} {i : V} {B : ℝ}

lemma change_mem (hi : i ∈ s) (hx : x ∈ pin q s σ) {a : ℕ} (ha : a ∈ range q) :
    update x i a ∈ pin q s σ := by
  refine mem_filter.mpr ⟨in_space.mpr fun j => ?_,fun j hj => ?_⟩
  · by_cases h : j = i
    · simpa [h] using ha
    · rw [update_of_ne h]
      exact in_space.mp (mem_filter.mp hx).1 j
  · have h : j ≠ i := fun he => hj (he.symm ▸ hi)
    rw [update_of_ne h]
    exact (mem_filter.mp hx).2 j hj

lemma own (hx : x ∈ space V q) (s : Finset V) : x ∈ pin q s x :=
  mem_filter.mpr ⟨hx,fun _ _ => rfl⟩

lemma on_pin (hy : y ∈ pin q {i} x) : update x i (y i) = y := by
  ext j
  by_cases h : j = i
  · simp [h]
  · rw [update_of_ne h, (mem_filter.mp hy).2 j (by simpa using h)]

lemma change_sum (hx : x ∈ space V q) (i : V) (f : (V → ℕ) → ℝ) :
    (∑ y ∈ pin q {i} x, f y) = ∑ a ∈ range q, f (update x i a) := by
  symm
  apply sum_bij (fun a _ => update x i a)
  · exact fun a ha => change_mem (mem_singleton_self i) (own hx _) ha
  · intro a _ b _ h
    simpa only [update_self] using congrFun h i
  · exact fun y hy => ⟨y i,in_space.mp (mem_filter.mp hy).1 i,on_pin hy⟩
  · exact fun _ _ => rfl

lemma single_mono (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (x : V → ℕ) :
    mono (inside G {i}) x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  induction e using Sym2.ind with
  | h j k =>
    obtain ⟨⟨h,hj,hk⟩,_⟩ := Counting.mem_mono_mk.mp he
    exact h.ne ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm)

def norm (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ)
    (x : V → ℕ) (i : V) := ∑ a ∈ range q, score B (G.neighborFinset i) x a

def spare (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ) :=
  (q : ℝ) - (1 - B) * G.maxDegree

lemma norm_ge (hB : 0 < B) (h1 : B ≤ 1) (x : V → ℕ) (i : V) :
    spare G q B ≤ norm G q B x i := by
  apply le_trans _ (score_sum hB h1 _ _ _)
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (G.degree_le_maxDegree i)) (sub_nonneg.mpr h1)) _

lemma factor_single (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B)
    (hy : y ∈ pin q {i} x) :
    (law G hB).w y = B ^ (mono (inside G {i}ᶜ) x).card * score B (G.neighborFinset i) x (y i) := by
  have hh : G.neighborFinset i \ {i} = G.neighborFinset i := by
    ext j
    exact ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,fun hji =>
      ((G.mem_neighborFinset _ _).mp h).ne (mem_singleton.mp hji).symm⟩⟩
  rw [factor G hB hy, single_mono, card_empty, pow_zero, one_mul, prod_singleton, boundary,
    if_pos (mem_singleton_self i), hh]

lemma avg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B) (hx : x ∈ space V q)
    (i : V) (f : (V → ℕ) → ℝ) :
    P (law G hB) q i f x =
      (∑ a ∈ range q, score B (G.neighborFinset i) x a * f (update x i a)) /
        norm G q B x i := by
  unfold P E Z norm
  have hc : 0 < B ^ (mono (inside G {i}ᶜ) x).card := pow_pos hB _
  rw [change_sum hx,change_sum hx]
  have h (a : ℕ) (ha : a ∈ range q) :
      (law G hB).w (update x i a) = B ^ (mono (inside G {i}ᶜ) x).card *
        score B (G.neighborFinset i) x a := by
    rw [factor_single G hB (change_mem (mem_singleton_self i) (own hx _) ha),update_self]
  rw [sum_congr rfl (fun a ha => congrArg (· * f (update x i a)) (h a ha)), sum_congr rfl h]
  simp only [mul_assoc, ← mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

lemma E_P (μ : Mass (V → ℕ)) (hi : i ∈ s) (σ : V → ℕ) (q : ℕ)
    (f : (V → ℕ) → ℝ) : E μ (pin q s σ) (P μ q i f) = E μ (pin q s σ) f := by
  rw [← E_given μ (pin q s σ) (outside {i}) f]
  refine E_congr _ _ fun x hx => ?_
  rw [given,pin_fiber (singleton_subset_iff.mpr hi) hx]
  rfl

lemma avg_mul (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B) (hi : i ∈ s)
    (hx : x ∈ pin q s σ) {h : (V → ℕ) → ℝ}
    (hc : ∀ x ∈ pin q s σ, ∀ y ∈ pin q s σ, (∀ j, j ≠ i → x j = y j) → h x = h y)
    (g : ℕ → ℝ) :
    P (law G hB) q i (fun y => g (y i) * h y) x =
      P (law G hB) q i (fun y => g (y i)) x * h x := by
  rw [P, P, ← E_mul]
  refine E_congr _ _ fun y hy => ?_
  have hys : y ∈ pin q s σ := by
    rw [← pin_fiber (singleton_subset_iff.mpr hi) hx] at hy
    exact (mem_filter.mp hy).1
  rw [hc y hys x hx (fun j hj => (mem_filter.mp hy).2 j (by simpa using hj))]

end Thermal
