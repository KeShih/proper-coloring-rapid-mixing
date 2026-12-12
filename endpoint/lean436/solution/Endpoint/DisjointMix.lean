import Endpoint.Tree

/-! # Commutation of kernels on disjoint color sets

For each pair of endpoints there is at most one intermediate coloring in
either order. Combining the two restrictions gives the other intermediate
coloring, with no change to either kernel entry.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Palette

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L : V → Finset ℕ} {s : Finset V} {σ : V → ℕ}

/-- Only colors within `p` can change. -/
def rel (p : Finset ℕ) (x y : ↥(pinned G L s σ)) : Prop :=
  ∀ i, (x.val i ∈ p ∧ y.val i ∈ p) ∨ x.val i = y.val i

/-- The positions and values of the colors in `p` coincide. -/
def same (p : Finset ℕ) (x y : ↥(pinned G L s σ)) : Prop :=
  ∀ i, (x.val i ∈ p ↔ y.val i ∈ p) ∧ (x.val i ∈ p → x.val i = y.val i)

variable {p q : Finset ℕ} {x y z w : ↥(pinned G L s σ)}

theorem rel.symm (h : rel p x y) : rel p y x :=
  fun i => (h i).imp And.symm Eq.symm

theorem rel.mem_iff (h : rel p x y) (i : V) : x.val i ∈ p ↔ y.val i ∈ p := by
  rcases h i with ⟨hx, hy⟩ | he
  · exact iff_of_true hx hy
  · rw [he]

theorem rel.same_of_disjoint (h : rel p x y) (hd : Disjoint p q) : same q x y := by
  intro i
  rcases h i with ⟨hx, hy⟩ | he
  · exact ⟨iff_of_false (disjoint_left.mp hd hx) (disjoint_left.mp hd hy),
      fun hi => (disjoint_left.mp hd hx hi).elim⟩
  · simp [he]

theorem same.symm (h : same p x y) : same p y x :=
  fun i => ⟨(h i).1.symm, fun hi => ((h i).2 ((h i).1.mpr hi)).symm⟩

private theorem middle_unique (hd : Disjoint p q) (h₁ : rel p x z) (h₂ : rel q z y)
    (h₃ : rel p x w) (h₄ : rel q w y) : z = w := by
  apply Subtype.ext
  funext i
  by_cases hi : x.val i ∈ p
  · exact ((h₂.same_of_disjoint hd.symm i).2 ((h₁.mem_iff i).mp hi)).trans
      ((h₄.same_of_disjoint hd.symm i).2 ((h₃.mem_iff i).mp hi)).symm
  · exact ((h₁ i).resolve_left fun h => hi h.1).symm.trans
      ((h₃ i).resolve_left fun h => hi h.1)

private theorem reverse_middle (hd : Disjoint p q) (h₁ : rel p x z) (h₂ : rel q z y) :
    ∃ w, rel q x w ∧ rel p w y := by
  let f := fun i => if x.val i ∈ p then x.val i else y.val i
  have hp (i) : x.val i ∈ p ↔ y.val i ∈ p :=
    (h₁.mem_iff i).trans (h₂.same_of_disjoint hd.symm i).1
  have hf : f ∈ pinned G L s σ := by
    obtain ⟨hx, hx'⟩ := mem_filter.mp x.property
    obtain ⟨hy, hy'⟩ := mem_filter.mp y.property
    rw [mem_Ω_iff] at hx hy
    rw [pinned, mem_filter, mem_Ω_iff]
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun i hi => ?_⟩
    · exact (by unfold f; split; exact hx.1 i; exact hy.1 i)
    · unfold f
      split_ifs with hi hj hj'
      · exact hx.2 i j hij
      · exact fun e => hj ((hp j).mpr (e ▸ hi))
      · exact fun e => hi ((hp i).mpr (e.symm ▸ hj'))
      · exact hy.2 i j hij
    · simp [f, hx' i hi, hy' i hi]
  refine ⟨⟨f, hf⟩, fun i => ?_, fun i => ?_⟩
  · by_cases hi : x.val i ∈ p
    · exact Or.inr (if_pos hi).symm
    · have he := (h₁ i).resolve_left fun h => hi h.1
      change (x.val i ∈ q ∧ f i ∈ q) ∨ x.val i = f i
      simpa only [f, if_neg hi, he] using h₂ i
  · by_cases hi : x.val i ∈ p
    · exact Or.inl ⟨by simpa only [f, if_pos hi] using hi, (hp i).mp hi⟩
    · exact Or.inr (if_neg hi)

variable {A B : ↥(pinned G L s σ) → ↥(pinned G L s σ) → ℝ}

private theorem reduce_kernel (hd : Disjoint p q)
    (hA : ∀ x y, ¬ rel p x y → A x y = 0) (hB : ∀ x y, ¬ rel q x y → B x y = 0)
    (h₁ : rel p x z) (h₂ : rel q z y) :
    (∑ w, A x w * B w y) = A x z * B z y := by
  apply sum_eq_single_of_mem z (mem_univ _)
  intro w _ hw
  by_cases h : rel p x w
  · rw [hB w y (fun h' => hw (middle_unique hd h₁ h₂ h h').symm), mul_zero]
  · rw [hA x w h, zero_mul]

private theorem zero_kernel (hA : ∀ x y, ¬ rel p x y → A x y = 0)
    (hB : ∀ x y, ¬ rel q x y → B x y = 0)
    (h : ¬ ∃ z, rel p x z ∧ rel q z y) : ∑ w, A x w * B w y = 0 := by
  refine sum_eq_zero fun w _ => ?_
  by_cases h' : rel p x w
  · rw [hB w y (fun h'' => h ⟨w, h', h''⟩), mul_zero]
  · rw [hA x w h', zero_mul]

/-- Kernels supported on changes of disjoint color sets commute when their
entries depend only on the positions and assignments of their own colors. -/
theorem kernel_commute (hd : Disjoint p q)
    (hA : ∀ x y, ¬ rel p x y → A x y = 0)
    (hA' : ∀ x y x' y', rel p x y → rel p x' y' → same p x x' → same p y y' → A x y = A x' y')
    (hB : ∀ x y, ¬ rel q x y → B x y = 0)
    (hB' : ∀ x y x' y', rel q x y → rel q x' y' → same q x x' → same q y y' → B x y = B x' y')
    (x y : ↥(pinned G L s σ)) : ∑ z, A x z * B z y = ∑ z, B x z * A z y := by
  by_cases h : ∃ z, rel p x z ∧ rel q z y
  · obtain ⟨z, hxz, hzy⟩ := h
    obtain ⟨w, hxw, hwy⟩ := reverse_middle hd hxz hzy
    rw [reduce_kernel hd hA hB hxz hzy, reduce_kernel hd.symm hB hA hxw hwy]
    rw [hA' x z w y hxz hwy (hxw.same_of_disjoint hd.symm) (hzy.same_of_disjoint hd.symm),
      hB' z y x w hzy hxw (hxz.symm.same_of_disjoint hd) (hwy.symm.same_of_disjoint hd),
      mul_comm]
  · have h' : ¬ ∃ w, rel q x w ∧ rel p w y := by
      rintro ⟨w, hxw, hwy⟩
      exact h (reverse_middle hd.symm hxw hwy)
    rw [zero_kernel hA hB h, zero_kernel hB hA h']

end Endpoint.Palette
