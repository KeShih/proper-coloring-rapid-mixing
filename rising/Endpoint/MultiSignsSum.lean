import Endpoint.MultiSignsSlices
import Endpoint.MultiChargesWinner
import Endpoint.DoubleOutside
import Endpoint.MultiSignsSumCubes

/-! # Summing the identification estimate over the orientation slices -/

open Finset ColoringFiveQuarters Endpoint.Palette.Separate
open scoped Classical

namespace Endpoint.Multi
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {x y : V} (h : x ≠ y) (hxy : ¬ M.support.Adj x y)
  (L : V → Finset ℕ) (σ : V → ℕ) (τ : {i : V // i ≠ y} → ℕ)
  (w : V → ℝ) {p : Finset ℕ} (g : (V → ℕ) → ℝ)

local notation "X" => {s // s ∈ Ω M.support L}
local notation "U" => {t // t ∈ Ω (support (contract M h hxy)) (contractList h L)}
local notation "z₀" => (Subtype.mk x h : {i : V // i ≠ y})

private lemma missing_pair (he : ¬ ∃ a b, Valid L a b ∧ ({a,b} : Finset ℕ) = p) :
    M.pairRows L σ p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  exact he ⟨_,_,is_home k.1.1,(mem_filter.mp hk).2⟩

private lemma valid_unmerge {a b : ℕ} (ha : Valid (contractList h L) a b) :
    Valid L a b := by
  have hs : univ.biUnion (contractList h L) ⊆ univ.biUnion L := by
    intro r hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact mem_biUnion.mpr ⟨i.val,mem_univ _,(mem_contractList ..).mp hi _ (by simp)⟩
  exact ⟨ha.1,ha.2.1,hs ha.2.2.1,hs ha.2.2.2⟩

private lemma sum_pull (F : U → ℝ) :
    ∃ P : X → ℝ, (∀ s, s.val x ≠ s.val y → P s = 0) ∧
      (∀ t, P (contractPull h hxy L t) = F t) ∧
      ∀ p : Finset ℕ, (∑ s : X with s.val x ∈ p ∧ s.val y ∈ p, P s) =
        ∑ t : U with t.val z₀ ∈ p, F t := by
  let P := fun s : X => ∑ t : U, if contractPull h hxy L t = s then F t else 0
  refine ⟨P,?_,?_,?_⟩
  · intro s hs
    exact sum_eq_zero fun t _ => if_neg (fun he => hs ((contractPull_range h hxy L s).mp ⟨t,he⟩))
  · intro t
    simp [P, (contractPull_injective h hxy L).eq_iff]
  · intro p
    unfold P
    rw [sum_comm, sum_filter (fun t : U => t.val z₀ ∈ p)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_ite_eq]
    simp [contractPull]

private theorem charge_sum (i j : V) (f : X → ℝ) :
    M.winCharge L σ w p i j f =
      ∑ s : X with s.val i ∈ p ∧ s.val j ∈ p,
        (Signs.charged M L σ w p f i s)^2 :=
  M.winCharge_eq L σ w p i j f

private lemma sum_filtered_slices {a b : ℕ} (ha : Valid L a b) (P Q : X → ℝ)
    (hk : ∀ j : M.Slice L σ, ({j.1.val.2.1,j.1.val.2.2} : Finset ℕ) = {a,b} →
      (∀ t, (lift j t).val x ∈ ({a,b} : Finset ℕ) ∧ (lift j t).val y ∈ ({a,b} : Finset ℕ)) →
      (∑ t, P (lift j t)) ≤ ∑ t, Q (lift j t)) :
    (∑ s : X with s.val x ∈ ({a,b} : Finset ℕ) ∧ s.val y ∈ ({a,b} : Finset ℕ), P s) ≤
      ∑ s : X with s.val x ∈ ({a,b} : Finset ℕ) ∧ s.val y ∈ ({a,b} : Finset ℕ), Q s := by
  rw [sum_filter, sum_filter, M.sum_slices L σ ha, M.sum_slices L σ ha]
  refine sum_le_sum fun j hj => ?_
  have he := (mem_filter.mp hj).2
  have hm (t : M.Direction L σ j → Bool) (i : V) :
      (lift j t).val i ∈ ({a,b} : Finset ℕ) ↔ j.1.val.1 i ∈ ({a,b} : Finset ℕ) := by
    rw [← he]
    simp only [mem_insert, mem_singleton]
    exact Pinning.Cube.in_pair (join j t) i
  by_cases hh : j.1.val.1 x ∈ ({a,b} : Finset ℕ) ∧ j.1.val.1 y ∈ ({a,b} : Finset ℕ)
  · simp only [hm,if_pos hh]
    exact hk j he (fun t => ⟨(hm t x).mpr hh.1,(hm t y).mpr hh.2⟩)
  · simp only [hm,if_neg hh,le_refl]

/-- Summing the slice inequalities gives the comparison with the two winning charges. -/
theorem signs_of_slices (hp : p.card = 2) (g : (V → ℕ) → ℝ)
    (hs : Signs.slices h hxy L σ τ w p g) :
    2 * (∑ t : U, ((M.contract h hxy).doubleAction (contractList h L) τ (contractMass h w) p
      (fun u => g (u.val ∘ merge h)) t -
      M.doubleAction L σ w p (fun s => g s.val) (contractPull h hxy L t)) ^ 2) +
      2 * (M.contract h hxy).winCharge (contractList h L) τ (contractMass h w) p z₀ z₀
        (fun u => g (u.val ∘ merge h)) ≤
      M.winCharge L σ w p x y (fun s => g s.val) +
        M.winCharge L σ w p y x (fun s => g s.val) := by
  by_cases he : ∃ a b, Valid L a b ∧ ({a,b} : Finset ℕ) = p
  case neg =>
    have he' : ¬ ∃ a b, Valid (contractList h L) a b ∧ ({a,b} : Finset ℕ) = p := by
      rintro ⟨a,b,ha,hb⟩
      exact he ⟨a,b,valid_unmerge h L ha,hb⟩
    simp [doubleAction, winCharge, missing_pair L σ he, missing_pair (contractList h L) τ he']
  obtain ⟨a,b,ha,rfl⟩ := he
  let q : Finset ℕ := {a,b}
  let D := fun t : U => ((M.contract h hxy).doubleAction (contractList h L) τ
    (contractMass h w) q (fun u => g (u.val ∘ merge h)) t -
    M.doubleAction L σ w q (fun s => g s.val) (contractPull h hxy L t)) ^ 2
  let W := fun t : U => (Signs.charged (M.contract h hxy) (contractList h L) τ
    (contractMass h w) q (fun u => g (u.val ∘ merge h)) z₀ t)^2
  let Q := fun i (s : X) => (Signs.charged M L σ w q (fun s => g s.val) i s)^2
  obtain ⟨P,hP,hP',hsum⟩ := sum_pull h hxy L (Signs.loss h hxy L σ τ w q g)
  have hle := sum_filtered_slices (x := x) (y := y) L σ ha P
    (fun s => Q x s + Q y s) (hs P hP hP')
  have hD : (∑ t, D t) = ∑ t : U with t.val z₀ ∈ q, D t := by
    rw [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t.val z₀ ∈ q
    · rw [if_pos ht]
    rw [if_neg ht]
    unfold D
    rw [contract_outside h hxy L σ τ w (p := q) hp g t ht,sub_self,zero_pow (by decide : 2 ≠ 0)]
  rw [charge_sum, charge_sum, charge_sum]
  change 2 * (∑ t, D t) + 2 * (∑ t : U with t.val z₀ ∈ q ∧ t.val z₀ ∈ q, W t) ≤
    (∑ s : X with s.val x ∈ q ∧ s.val y ∈ q, Q x s) +
      ∑ s : X with s.val y ∈ q ∧ s.val x ∈ q, Q y s
  rw [hD]
  simp only [and_self, show ∀ s : X, (s.val y ∈ q ∧ s.val x ∈ q) ↔
    (s.val x ∈ q ∧ s.val y ∈ q) from fun _ => and_comm]
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact (hsum q).symm.le.trans hle

end
end Endpoint.Multi
