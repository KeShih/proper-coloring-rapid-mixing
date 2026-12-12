import Endpoint.LeafEnergyTransfer

/-! # Deletion-energy induction at isolated sites and full-list leaves -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.LeafEnergy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v : V} {c : ℕ}

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "K" => {k // k ∈ modes G L s σ T e}
local notation "H" => G.deleteIncidenceSet v
local notation "U" => Function.update σ v c
local notation "E" => Function.update e v (some c)
local notation "R" => localSpare H L (s.erase v) U T E
local notation "Z" => B H L (s.erase v) U
local notation "Q" => {x // x ∈ pinned H L (s.erase v) U}
local notation "Y" => {x // x ∈ child G L s σ T e v c}

theorem norm_transfer (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T.card = 3) (hr : 0 < localSpare G L s σ T e v)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (f : P → ℝ) (g : Y → ℝ) (h : ∀ x, f x = g (reduce hc x)) :
    2 * (∑ x, (f x) ^ 2) = localSpare G L s σ T e v * (2 * ∑ y, (g y) ^ 2) := by
  rw [mul_left_comm, ← sum_fiberwise univ (reduce hc : P → Y)]
  apply congrArg (2 * ·)
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change ∑ x ∈ fiber (reduce hc : P → Y) y, (f x) ^ 2 = _
  have he (x : P) (hx : x ∈ fiber (reduce hc : P → Y) y) :
      (f x) ^ 2 = (g y) ^ 2 := by rw [h x,(mem_filter.mp hx).2]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_reduce hv hvs hc hT hr hcase]

theorem saturated (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T.card = 3) (hr : 0 < localSpare G L s σ T e v)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (f : P → ℝ) :
    (∑ j, fiberEnergy (fiber (project G L s σ T e v) j) (localSpare G L s σ T e v) f) =
      2 * ∑ x, (f x) ^ 2 := by
  rw [← sum_fiberwise univ (project G L s σ T e v), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : ((fiber (project G L s σ T e v) j).card : ℝ) = localSpare G L s σ T e v := by
    obtain ⟨x,hx,hj⟩ := mem_image.mp j.property
    let z : P := ⟨x,hx⟩
    have hz : project G L s σ T e v z = j := Subtype.ext hj
    have he : fiber (project G L s σ T e v) j = fiber (reduce hc : P → Y) (reduce hc z) := by
      ext y
      simp only [fiber,mem_filter,← hz,project_eq,reduce_eq]
      exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
        rw [reduce_val, Function.update_of_ne hi]
    rw [he,card_reduce hv hvs hc hT hr hcase]
  have hn : ¬ (localSpare G L s σ T e v = 1 ∧ (fiber (project G L s σ T e v) j).card = 2) := by
    rintro ⟨h₁,h₂⟩
    norm_num [h₁,h₂] at he
  rw [fiberEnergy, if_neg hn]
  rfl

theorem transfer_step (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T.card = 3) (hr : 0 < localSpare G L s σ T e v)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (ih : SectorBound H L (s.erase v) U T E R w)
    (f : S → ℝ) (g : Q → ℝ) (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y) :
    let a := slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i) (fun z => f z.val)
    cost (fun k => ∑ i ∈ d k, localSpare G L s σ T e i) a ≤
      ∑ j, fiberEnergy (fiber (project G L s σ T e v) j) (localSpare G L s σ T e v)
        (total (psi G L s σ T e) a) := by
  intro a
  let d' := fun k : ↥(modes H L (s.erase v) U T E) => chooseMin w (Walsh.trees Z k.val)
  have hd' : Wins (fun k => Walsh.trees Z k.val) (fun D => ∑ i ∈ D, w i) d' :=
    fun k => choose_spec w (Walsh.trees_nonempty Z k.val)
  let b := slow (psi H L (s.erase v) U T E) (fun k => ∑ i ∈ d' k, w i) (fun z => g z.val)
  have hn := norm_transfer hv hvs hc hT hr hcase (total (psi G L s σ T e) a)
    (total (psi H L (s.erase v) U T E) b)
    (fun x => total_eq hv hcase w hw d hd d' hd' f g hfg (matches_reduce hc x))
  rw [saturated hv hvs hc hT hr hcase, hn]
  exact (cost_transfer hv hvs hc hT hr hcase w hw hu d hd f g hfg).le.trans
    (mul_le_mul_of_nonneg_left (ih d' hd' (fun z => g z.val)) hr.le)

/-- Isolated sites and full-list leaves reduce to the same bound on the
strictly smaller deletion graph, at positive generic masses. -/
theorem deletion_step (hv : e v = none) (hT : T.card = 3) (hr : 0 < localSpare G L s σ T e v)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (ih : ∀ c ∈ L v, (s.erase v).card < s.card → ∀ w' : V → ℝ,
      (∀ i, 0 < w' i) → Generic w' →
      SectorBound H L (s.erase v) (Function.update σ v c) T (Function.update e v (some c))
        (localSpare H L (s.erase v) (Function.update σ v c) T (Function.update e v (some c))) w')
    (w : V → ℝ) (hw : w v = 0) (hp : ∀ i, i ≠ v → 0 < w i)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (u : ↥(deleted G L s σ T e v) → ℝ) :
    let a := current G L s σ T e v w d u
    cost (fun k => ∑ i ∈ d k, localSpare G L s σ T e i) a ≤
      ∑ j, fiberEnergy (fiber (project G L s σ T e v) j) (localSpare G L s σ T e v)
        (total (psi G L s σ T e) a) := by
  rcases isEmpty_or_nonempty (↥(sector G L s σ T e)) with h | hn
  · have hz : IsEmpty (↥(deleted G L s σ T e v)) := by
      constructor
      intro y
      obtain ⟨x,hx,_⟩ := mem_image.mp y.property
      exact h.false ⟨x,hx⟩
    simp [current, cost, slow, coeff]
  obtain ⟨x⟩ := hn
  have hvs := (live_of_key hv x).1
  let b := x.val.val v
  have hb : b ∈ L v := ((mem_Ω_iff ..).mp (mem_filter.mp x.val.property).1).1 v
  have hc := child_bound (ih b hb (card_erase_lt_of_mem hvs)) w hw hp hu
  let F (z : V → ℕ) := if hz : Function.update z v 0 ∈ deleted G L s σ T e v then
    u ⟨_,hz⟩ else 0
  let f : S → ℝ := fun z => F z.val
  let g := fun z : ↥(pinned H L (s.erase v) (Function.update σ v b)) => F z.val
  have hfg : ∀ x y, Matches G L s σ T e v b x y → f x = g y := by
    intro x y hm
    have he : Function.update x.val v 0 = Function.update y.val v 0 := by
      funext i
      by_cases hi : i = v <;> simp [hi,hm.2.2]
    unfold f g F
    simp only [he]
  have hf : (fun z : P => f z.val) = u ∘ project G L s σ T e v := by
    funext z
    have hz : Function.update z.val.val v 0 ∈ deleted G L s σ T e v :=
      (project G L s σ T e v z).property
    simp only [f,F,dif_pos hz]
    rfl
  have h := transfer_step hv hvs hb hT hr hcase w hw hu d hd hc f g hfg
  rw [hf] at h
  exact h

end

end Endpoint.Palette.LeafEnergy
