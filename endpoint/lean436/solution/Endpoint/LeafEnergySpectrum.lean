import Endpoint.Leaf
import Endpoint.DeletionEnergy

/-! # Intertwining pair operators by their tree projections -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.LeafEnergy

noncomputable section

section Spectral

variable {K S K' S' D : Type*} [Fintype S] [Fintype S'] [DecidableEq K] [DecidableEq K']
    [DecidableEq D]

def Ortho (ψ : K → S → ℝ) (P : Finset K) :=
  ∀ i ∈ P, ∀ j ∈ P, ∑ x, ψ i x * ψ j x = if i = j then (1 : ℝ) else 0

def Intertwine (R : S → S' → Prop) (ψ : K → S → ℝ) (φ : K' → S' → ℝ)
    (A : Finset K) (A' : Finset K') :=
  ∀ f g, (∀ x y, R x y → f x = g y) → ∀ x y, R x y → proj ψ A f x = proj φ A' g y

variable {R : S → S' → Prop} {ψ : K → S → ℝ} {φ : K' → S' → ℝ}
    {P A : Finset K} {Q B : Finset K'} {m : K → Finset D} {n : K' → Finset D}

theorem tighten (hp : Ortho ψ P) (hq : Ortho φ Q)
    (h : ∀ d, Intertwine R ψ φ (P.filter fun k => d ∈ m k) (Q.filter fun k => d ∈ n k))
    (ha : A ⊆ P) (hb : B ⊆ Q) (hi : Intertwine R ψ φ A B) (d : D) (b : Prop) :
    Intertwine R ψ φ (A.filter fun k => (d ∈ m k ↔ b)) (B.filter fun k => (d ∈ n k ↔ b)) := by
  have ht : Intertwine R ψ φ (A.filter fun k => d ∈ m k) (B.filter fun k => d ∈ n k) := by
    have he : A.filter (fun k => d ∈ m k) = A ∩ P.filter (fun k => d ∈ m k) := by
      ext k
      simp only [mem_filter, mem_inter]
      exact ⟨fun e => ⟨e.1, ha e.1, e.2⟩, fun e => ⟨e.1, e.2.2⟩⟩
    have he' : B.filter (fun k => d ∈ n k) = B ∩ Q.filter (fun k => d ∈ n k) := by
      ext k
      simp only [mem_filter, mem_inter]
      exact ⟨fun e => ⟨e.1, hb e.1, e.2⟩, fun e => ⟨e.1, e.2.2⟩⟩
    intro f g hf x y hxy
    rw [he, he', intersection hp ha (filter_subset _ _), intersection hq hb (filter_subset _ _)]
    exact hi _ _ (h d _ _ hf) x y hxy
  by_cases hh : b
  · simpa [hh] using ht
  simp only [hh, iff_false]
  intro f g hf x y hxy
  apply add_left_cancel (a := proj ψ (A.filter fun k => d ∈ m k) f x)
  conv_rhs => lhs; rw [ht f g hf x y hxy]
  unfold proj
  rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  exact hi f g hf x y hxy

theorem exact_marks [Fintype D] (hp : Ortho ψ P) (hq : Ortho φ Q)
    (hm : ∀ k, (m k).Nonempty) (hn : ∀ k, (n k).Nonempty)
    (h : ∀ d, Intertwine R ψ φ (P.filter fun k => d ∈ m k) (Q.filter fun k => d ∈ n k))
    (F : Finset D) :
    Intertwine R ψ φ (P.filter fun k => m k = F) (Q.filter fun k => n k = F) := by
  rcases F.eq_empty_or_nonempty with hF | ⟨d, hd⟩
  · have he : P.filter (fun k => m k = F) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun k hk => (hm k).ne_empty ((mem_filter.mp hk).2.trans hF)
    have he' : Q.filter (fun k => n k = F) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun k hk => (hn k).ne_empty ((mem_filter.mp hk).2.trans hF)
    rw [he, he']
    intro _ _ _ _ _ _
    simp [proj]
  let E := fun A : Finset D => P.filter fun k => d ∈ m k ∧ ∀ j ∈ A, (j ∈ m k ↔ j ∈ F)
  let E' := fun A : Finset D => Q.filter fun k => d ∈ n k ∧ ∀ j ∈ A, (j ∈ n k ↔ j ∈ F)
  have ha (A) : Intertwine R ψ φ (E A) (E' A) := by
    induction A using Finset.induction_on with
    | empty => simpa [E,E'] using h d
    | @insert a A _ ih =>
      convert tighten hp hq h (filter_subset _ _) (filter_subset _ _) ih a (a ∈ F) using 1 <;>
        ext k <;> simp [E,E',and_comm,and_left_comm]
  have he : E univ = P.filter fun k => m k = F := by
    ext k
    simp only [E, mem_filter, mem_univ, forall_true_left]
    exact ⟨fun h => ⟨h.1, Finset.ext h.2.2⟩, fun h =>
      ⟨h.1, h.2.symm ▸ hd, fun _ => by rw [h.2]⟩⟩
  have he' : E' univ = Q.filter fun k => n k = F := by
    ext k
    simp only [E', mem_filter, mem_univ, forall_true_left]
    exact ⟨fun h => ⟨h.1, Finset.ext h.2.2⟩, fun h =>
      ⟨h.1, h.2.symm ▸ hd, fun _ => by rw [h.2]⟩⟩
  rw [← he, ← he']
  exact ha _

def mix (ψ : K → S → ℝ) (P : Finset K) (m : K → Finset D) (w : Finset D → ℝ)
    (f : S → ℝ) (x : S) : ℝ :=
  ∑ k ∈ P, ψ k x * (coeff ψ f k * w (m k))

omit [DecidableEq K] in
theorem mix_eq [Fintype D] (ψ : K → S → ℝ) (P : Finset K) (m : K → Finset D)
    (w : Finset D → ℝ) (f : S → ℝ) (x : S) :
    mix ψ P m w f x = ∑ F : Finset D, proj ψ (P.filter fun k => m k = F) f x * w F := by
  unfold mix
  rw [← sum_fiberwise P m]
  refine sum_congr rfl fun F _ => ?_
  rw [proj, sum_mul]
  exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2, mul_assoc]

theorem combine [Fintype D] (hp : Ortho ψ P) (hq : Ortho φ Q)
    (hm : ∀ k, (m k).Nonempty) (hn : ∀ k, (n k).Nonempty)
    (h : ∀ d, Intertwine R ψ φ (P.filter fun k => d ∈ m k) (Q.filter fun k => d ∈ n k))
    (w : Finset D → ℝ) (f : S → ℝ) (g : S' → ℝ) (hf : ∀ x y, R x y → f x = g y)
    {x : S} {y : S'} (hr : R x y) :
    mix ψ P m w f x = mix φ Q n w g y := by
  rw [mix_eq, mix_eq]
  exact sum_congr rfl fun F _ => by rw [exact_marks hp hq hm hn h F f g hf x y hr]


end Spectral

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v : V}

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "K" => {k // k ∈ modes G L s σ T e}

def evalAt (A : M → ℝ) (p : Finset ℕ) (f : S → ℝ) (x : S) : ℝ :=
  ∑ k ∈ pairRows G L s σ p, Walsh.rows W k x * (coeff (Walsh.rows W) f k * A k)

/-- Express a sum of squared currents as a state sum. Each mode has a
coefficient that can be extended to a state-dependent formula wherever
its Walsh row is nonzero. -/
theorem state_sum (A : K → ℝ) (f : S → ℝ) (α : S → M → ℝ)
    (he : ∀ x : P, ∀ k : K, Walsh.rows W k.val x.val ≠ 0 → α x.val k.val = A k) :
    (∑ k : K, A k * (coeff (psi G L s σ T e) (fun z => f z.val) k) ^ 2) =
      ∑ x : P, (∑ p ∈ T.powersetCard 2, evalAt (α x.val) p f x.val) * f x.val := by
  let ψ := psi G L s σ T e
  let z := fun x : P => f x.val
  let u := fun k => coeff ψ z k * A k
  calc
    _ = ∑ k, coeff ψ z k * u k := by
      refine sum_congr rfl fun k _ => ?_
      change A k * (coeff ψ z k) ^ 2 = _
      unfold u
      ring
    _ = ∑ x, total ψ u x * z x := pairing _ _ _
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      apply congrArg (· * z x)
      unfold evalAt pairRows
      rw [sum_pairs, ← restrict_total G L s σ T e
        (fun k => coeff (Walsh.rows W) f k * α x.val k) x]
      refine sum_congr rfl fun k _ => ?_
      change Walsh.rows W k.val x.val * (coeff (psi G L s σ T e) z k * A k) =
        Walsh.rows W k.val x.val * _
      by_cases h : Walsh.rows W k.val x.val = 0
      · simp [h]
      · dsimp only
        rw [he x k h, show coeff (psi G L s σ T e) z k = _ from restrict_coeff G L s σ T e f k]

/-- A state in a nonzero Walsh row has all of the marked components active. -/
theorem active_at {k : M} {x : S} (hx : Walsh.rows W k x ≠ 0)
    {d : Finset V} (hd : d ∈ Walsh.trees W k) :
    Cube.Active G L s x.val k.1.val.2.1 k.1.val.2.2 d := by
  obtain ⟨t,ht,_⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [← (mem_filter.mp ht).2]
  apply Cube.mem_trees.mp
  change d ∈ Cube.trees G L s (Cube.orient t) _ _
  erw [Cube.stable t]
  exact Cube.mem_trees.mpr (active_mark hd)


def chooseMin (w : V → ℝ) (A : Finset (Finset V)) : Finset V :=
  if h : A.Nonempty then (exists_min_image A (fun d => ∑ i ∈ d, w i) h).choose else ∅

omit [Fintype V] [DecidableEq V] in
theorem choose_spec (w : V → ℝ) {A : Finset (Finset V)} (ha : A.Nonempty) :
    chooseMin w A ∈ A ∧ ∀ D ∈ A, ∑ i ∈ chooseMin w A, w i ≤ ∑ i ∈ D, w i := by
  rw [chooseMin, dif_pos ha]
  exact (exists_min_image A (fun d => ∑ i ∈ d, w i) ha).choose_spec

omit [Fintype V] in
theorem erase_mass (w : V → ℝ) (hw : w v = 0) (d : Finset V) :
    (∑ i ∈ d.erase v, w i) = ∑ i ∈ d, w i := by
  by_cases h : v ∈ d
  · simp [sum_erase_eq_sub h,hw]
  · rw [erase_eq_of_notMem h]

theorem selected (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (k : K) : chooseMin w (Leaf.marks v k.val) = (d k).erase v := by
  have hn : (Leaf.marks v k.val).Nonempty := (Walsh.trees_nonempty W k.val).image _
  obtain ⟨hm,hlo⟩ := choose_spec w hn
  obtain ⟨D,hD,hE⟩ := mem_image.mp hm
  apply hu _ _ (hE ▸ notMem_erase _ _) (notMem_erase _ _)
  apply le_antisymm (hlo _ (mem_image_of_mem _ (hd k).1))
  rw [← hE,erase_mass _ hw,erase_mass _ hw]
  exact (hd k).2 _ hD

def factor (w : V → ℝ) (A : Finset (Finset V)) : ℝ :=
  (∑ i ∈ chooseMin w A, w i)⁻¹

theorem pair_ortho (p : Finset ℕ) :
    Ortho (Walsh.rows W) (pairRows G L s σ p) :=
  fun _ hi _ hj => orthogonal ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem weighted_cost (r w : V → ℝ) (d : K → Finset V) (f : S → ℝ)
    (α : S → M → ℝ)
    (he : ∀ x : P, ∀ k : K, Walsh.rows W k.val x.val ≠ 0 →
      α x.val k.val = (∑ i ∈ d k, r i) * ((∑ i ∈ d k, w i)⁻¹) ^ 2) :
    cost (fun k => ∑ i ∈ d k, r i) (slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i)
      (fun z => f z.val)) =
      ∑ x : P, (∑ p ∈ T.powersetCard 2, evalAt (α x.val) p f x.val) * f x.val := by
  rw [← state_sum _ f α he]
  unfold cost slow
  exact sum_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring

end

end Endpoint.Palette.LeafEnergy
