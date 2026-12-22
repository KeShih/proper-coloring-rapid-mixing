import Endpoint.LinkDefects

/-! # Moving singleton colors across a missing edge

For a nonedge (v,w), we exchange the unique colors at w and z. If the
color at z is listed at v, its new position w makes it available there.
The inverse recovers w from that color and the new assignment.
-/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.Link

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

noncomputable section

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- Rows across a missing edge from v. -/
def missing (v : V) : Finset V :=
  univ.filter fun w => v ≠ w ∧ ¬G.Adj v w

/-- A donor color must be permitted at both ends, and the donor must
admit the color being moved away from w. -/
def donors (x : V → C) (v w : V) : Finset V :=
  univ.filter fun z => usable L x z ∧ x z ∈ L v ∧ x z ∈ L w ∧ x w ∈ L z

/-- Possible endpoints w with donor z and test row v fixed. -/
def endpoints (x : V → C) (v z : V) : Finset V :=
  (missing G v).filter fun w => usable L x w ∧ z ∈ donors L x v w

def exchange (x : V → C) (w z : V) : V → C :=
  fun i => Equiv.swap (x w) (x z) (x i)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem exchange_left (x : V → C) (w z : V) : exchange x w z w = x z :=
  Equiv.swap_apply_left _ _

omit [Fintype V] [DecidableEq V] in
@[simp] theorem exchange_right (x : V → C) (w z : V) : exchange x w z z = x w :=
  Equiv.swap_apply_right _ _

omit [Fintype V] [DecidableEq V] in
@[simp] theorem exchange_twice (x : V → C) (w z : V) :
    exchange (exchange x w z) w z = x := by
  funext u
  simp only [exchange, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [Equiv.swap_comm (x z) (x w), Equiv.swap_apply_self]

omit [DecidableEq V] in
theorem exchange_other {x : V → C} {w z u : V}
    (hw : usable L x w) (hz : usable L x z) (huw : u ≠ w) (huz : u ≠ z) :
    exchange x w z u = x u :=
  Equiv.swap_apply_of_ne_of_ne (mt (hw.1 u) huw) (mt (hz.1 u) huz)

theorem exchange_mem {x : V → C} {v w z : V} (hx : x ∈ Ω G L)
    (hw : w ∈ endpoints G L x v z) : exchange x w z ∈ Ω G L := by
  obtain ⟨_, hw', hz⟩ := mem_filter.mp hw
  obtain ⟨_, hz', _, hzw, hwz⟩ := mem_filter.mp hz
  rw [mem_Ω_iff] at hx ⊢
  refine ⟨fun u => ?_, fun a b hab he => hx.2 a b hab ((Equiv.swap (x w) (x z)).injective he)⟩
  by_cases h : u = w
  · rw [h, exchange_left]
    exact hzw
  by_cases h' : u = z
  · rw [h', exchange_right]
    exact hwz
  rw [exchange_other L hw' hz' h h']
  exact hx.1 u

/-- The incoming color has a unique holder, even when the donor is w itself. -/
theorem exchange_holder {x : V → C} {v w z : V}
    (hw : w ∈ endpoints G L x v z) (u : V) (he : exchange x w z u = x z) : u = w := by
  have h := (mem_filter.mp hw).2.1
  apply h.1
  apply (Equiv.swap (x w) (x z)).injective
  exact he.trans (Equiv.swap_apply_left _ _).symm

theorem exchange_available {x : V → C} {v w z : V}
    (hw : w ∈ endpoints G L x v z) : x z ∈ avail G L (exchange x w z) v := by
  obtain ⟨hm, _, hz⟩ := mem_filter.mp hw
  have hn := (mem_filter.mp hm).2.2
  refine mem_filter.mpr ⟨(mem_filter.mp hz).2.2.1, fun u hu he => ?_⟩
  exact hn (exchange_holder G L hw u he ▸ hu)

/-- The inverse needs only the output, donor index, and incoming color. -/
theorem exchange_injective {x y : V → C} {v w t z : V}
    (hw : w ∈ endpoints G L x v z) (ht : t ∈ endpoints G L y v z)
    (he : exchange x w z = exchange y t z) (hc : x z = y z) :
    x = y ∧ w = t := by
  have het : t = w := exchange_holder G L hw t (by rw [he, exchange_left, hc])
  subst t
  exact ⟨by simpa only [exchange_twice] using congrArg (fun a => exchange a w z) he, rfl⟩

/-- A two-site multiplicative bound suffices for every exchange. -/
theorem exchange_weight {x : V → C} {v w z : V}
    {m : (V → C) → ℝ} {R : ℝ}
    (htilt : ∀ a ∈ Ω G L, ∀ b ∈ Ω G L, (univ.filter fun i => a i ≠ b i).card ≤ 2 →
      m a ≤ R * m b)
    (hx : x ∈ Ω G L) (hw : w ∈ endpoints G L x v z) :
    m x ≤ R * m (exchange x w z) := by
  apply htilt _ hx _ (exchange_mem G L hx hw)
  have hsub : (univ.filter fun i => x i ≠ exchange x w z i) ⊆ ({w,z} : Finset V) := by
    intro i hi
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    obtain ⟨_, hu, hz⟩ := mem_filter.mp hw
    exact (mem_filter.mp hi).2 (exchange_other L hu (mem_filter.mp hz).2.1 hn.1 hn.2).symm
  exact (card_le_card hsub).trans ((card_insert_le w {z}).trans (by simp))

/-- For a fixed test row and donor, the image data are an assignment and
one available color. This counts each image at most once. -/
theorem exchange_sum (v z : V) {m : (V → C) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hm : ∀ x ∈ Ω G L, 0 ≤ m x)
    (htilt : ∀ a ∈ Ω G L, ∀ b ∈ Ω G L, (univ.filter fun i => a i ≠ b i).card ≤ 2 →
      m a ≤ R * m b) :
    ∑ x ∈ Ω G L, ((endpoints G L x v z).card : ℝ) * m x ≤
      R * ∑ y ∈ Ω G L, (availCard G L y v : ℝ) * m y := by
  let S : Finset (Σ _ : V → C, V) := (Ω G L).sigma fun x => endpoints G L x v z
  let T : Finset (Σ _ : V → C, C) := (Ω G L).sigma fun y => avail G L y v
  let F : (Σ _ : V → C, V) → (Σ _ : V → C, C) :=
    fun p => ⟨exchange p.1 p.2 z, p.1 z⟩
  have hmap : S.image F ⊆ T := by
    intro b hb
    obtain ⟨⟨x,w⟩, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨hx, hw⟩ := mem_sigma.mp ha
    exact mem_sigma.mpr ⟨exchange_mem G L hx hw, exchange_available G L hw⟩
  have hinj : Set.InjOn F (↑S : Set (Σ _ : V → C, V)) := by
    rintro ⟨x,w⟩ hw ⟨y,t⟩ ht he
    have h1 : exchange x w z = exchange y t z := congrArg Sigma.fst he
    have h2 : x z = y z := congrArg (fun a : (Σ _ : V → C, C) => a.2) he
    obtain ⟨rfl, rfl⟩ := exchange_injective G L (mem_sigma.mp hw).2 (mem_sigma.mp ht).2 h1 h2
    rfl
  calc
    _ = ∑ p ∈ S, m p.1 := by simp [S, sum_sigma]
    _ ≤ ∑ p ∈ S, R * m (F p).1 := by
      refine sum_le_sum fun p hp => ?_
      exact exchange_weight G L htilt (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
    _ = ∑ p ∈ S.image F, R * m p.1 := by rw [sum_image hinj]
    _ ≤ ∑ p ∈ T, R * m p.1 :=
      sum_le_sum_of_subset_of_nonneg hmap fun p hp _ => mul_nonneg hR (hm _ (mem_sigma.mp hp).1)
    _ = _ := by rw [← mul_sum]; simp [T, sum_sigma, availCard]

end

end Endpoint.Link
