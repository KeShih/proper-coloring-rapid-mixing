import Endpoint.OrderCount
import Endpoint.Insertion

/-! # Reordering the last site and its recorded report -/

namespace Endpoint.Order

open Finset Insertion

noncomputable section

variable {S Y X : Type*} {t : ℕ}

abbrev History (S Y : Type*) (t : ℕ) := (Fin t ↪ S) × (Fin t → Y)

/-- The new position `r` reads the old last entry. Other entries retain
their relative order. -/
def move (r : Fin (t+1)) : Fin (t+1) → Fin (t+1) :=
  @Fin.insertNth t (fun _ => Fin (t+1)) r (Fin.last t) Fin.castSucc

@[simp] lemma move_self (r : Fin (t+1)) : move r r = Fin.last t := by
  simp [move]

@[simp] lemma move_other (r : Fin (t+1)) (j : Fin t) :
    move r (r.succAbove j) = j.castSucc := by simp [move]

lemma move_bijective (r : Fin (t+1)) : Function.Bijective (move r) := by
  apply Finite.surjective_iff_bijective.mp
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact ⟨r, move_self r⟩
  · exact ⟨r.succAbove k, move_other r k⟩

@[simp] lemma move_last (j : Fin (t+1)) : move (Fin.last t) j = j := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact move_self _
  · simpa using move_other (Fin.last t) k

def reorder (r : Fin (t+1)) (p : History S Y (t+1)) : History S Y (t+1) :=
  (⟨p.1 ∘ move r, p.1.injective.comp (move_bijective r).1⟩, p.2 ∘ move r)

@[simp] lemma reorder_last (p : History S Y (t+1)) : reorder (Fin.last t) p = p := by
  ext <;> simp [reorder]

lemma reorder_injective (r : Fin (t+1)) : Function.Injective (reorder (S := S) (Y := Y) r) := by
  intro p q h
  apply Prod.ext
  · ext j
    obtain ⟨k,rfl⟩ := (move_bijective r).2 j
    exact congrArg (fun z : History S Y (t+1) => z.1 k) h
  · funext j
    obtain ⟨k,rfl⟩ := (move_bijective r).2 j
    exact congrArg (fun z : History S Y (t+1) => z.2 k) h

def selected [DecidableEq S] (u : Fin t ↪ S) : Finset S := univ.image u

@[simp] lemma selected_reorder [DecidableEq S] (r : Fin (t+1)) (p : History S Y (t+1)) :
    selected (reorder r p).1 = selected p.1 := by
  ext i
  simp only [selected, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨move r j,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨k,rfl⟩ := (move_bijective r).2 j
    exact ⟨k,rfl⟩

/-- Fixed-schedule history weights and laws. Equal joint masses on a
marked branch suffice, including equality on zero-probability labels. -/
structure Branches (S Y X : Type*) [Fintype X] (t : ℕ) where
  marked : History S Y (t+1) → Prop
  mass : History S Y (t+1) → ℝ
  law : History S Y (t+1) → Law X
  nonneg : ∀ p, 0 ≤ mass p
  possible : ∀ p, marked p → 0 < mass p
  agree : ∀ p, marked p → ∀ r x, mass (reorder r p) * (law (reorder r p)).prob x =
    mass p * (law p).prob x

namespace Branches

variable [Fintype X] (A : Branches S Y X t)

abbrev Mark := {p // A.marked p}

lemma mass_eq (r : Fin (t+1)) (p : A.Mark) : A.mass (reorder r p.val) = A.mass p.val := by
  have he := sum_congr (s₁ := univ) rfl (fun x _ => A.agree p.val p.property r x)
  simpa only [← mul_sum, Law.total, mul_one] using he

lemma law_eq (r : Fin (t+1)) (p : A.Mark) : A.law (reorder r p.val) = A.law p.val := by
  have he : (A.law (reorder r p.val)).prob = (A.law p.val).prob := by
    funext x
    have h := A.agree p.val p.property r x
    rw [A.mass_eq r p] at h
    exact mul_left_cancel₀ (A.possible _ p.property).ne' h
  revert he
  cases A.law (reorder r p.val)
  cases A.law p.val
  simp

variable [Fintype S]

/-- Marked weights use the length-t parent tuple probability, since the
marked site was summed over. Ordinary weights use length t+1. -/
def pairing (ht : t < Fintype.card S) :
    Pairing A.Mark (History S Y (t+1)) X t where
  put r := ⟨fun p => reorder r p.val, (reorder_injective r).comp Subtype.val_injective⟩
  ord c := tupleWeight S (t+1) * A.mass c
  nonneg c := mul_nonneg (tuple_nonneg _ _) (A.nonneg c)
  B := (Fintype.card S : ℝ) - t
  B_nonneg := sub_nonneg.mpr (Nat.cast_le.mpr ht.le)
  mass p := tupleWeight S t * A.mass p.val
  weight r p := by
    change tupleWeight S t * A.mass p.val = _ * (tupleWeight S (t+1) * A.mass (reorder r p.val))
    rw [tuple_ratio S ht, A.mass_eq r p, mul_assoc]
  law := A.law
  same r p := by
    change A.law (reorder r p.val) = A.law (reorder (Fin.last t) p.val)
    rw [reorder_last, A.law_eq]

@[simp] lemma last (ht : t < Fintype.card S) (p : A.Mark) :
    (A.pairing ht).last p = p.val := reorder_last p.val

variable [DecidableEq S] (Good : Finset S → Prop) [DecidablePred Good]
    (F d : History S Y (t+1) → X → ℝ)

/-- On omitted schedules there are no marked costs. Setting the reference
observable to the actual projection removes their contribution. -/
def reference (p : History S Y (t+1)) : X → ℝ :=
  if Good (selected p.1) then d p else F p

lemma shared (ht : t < Fintype.card S)
    (hm : ∀ p, A.marked p → Good (selected p.1))
    (he : ∀ r (p : A.Mark), d (reorder r p.val) = d p.val) (r : Fin (t+1)) (p : A.Mark) :
    reference Good F d ((A.pairing ht).put r p) =
      reference Good F d ((A.pairing ht).last p) := by
  rw [A.last]
  change reference Good F d (reorder r p.val) = _
  simp [reference, hm _ p.property, he r p]

variable [Fintype Y]

lemma distance (ht : t < Fintype.card S) {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ u : Fin (t+1) ↪ S, Good (selected u) →
      ∑ y, A.mass (u,y) * (A.law (u,y)).second (fun x => F (u,y) x - d (u,y) x) ≤ L) :
    ∑ c, (A.pairing ht).ord c * ((A.pairing ht).law c).second
      (fun x => F c x - reference Good F d c x) ≤ L := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin (t+1) ↪ S, tupleWeight S (t+1) * L := by
      refine sum_le_sum fun u _ => ?_
      simp only [pairing, mul_assoc, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (tuple_nonneg _ _)
      by_cases h : Good (selected u)
      · simpa [reference, h] using hd u h
      · simpa [reference, h, Law.second, Law.mean] using hL
    _ = L := by rw [← sum_mul, tuple_total S ht, one_mul]

variable {V T : Type*} [DecidablePred A.marked]

/-- The common-child covariance bound with the exact finite schedule
ratio. Only a fixed-order estimate is needed for good schedules. -/
theorem average (ht : t < Fintype.card S) (G : Forest (History S Y (t+1)) X V T t)
    (H : A.Mark → X → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ p, A.marked p → Good (selected p.1))
    (he : ∀ r (p : A.Mark), d (reorder r p.val) = d p.val)
    (hd : ∀ u : Fin (t+1) ↪ S, Good (selected u) →
      ∑ y, A.mass (u,y) * (A.law (u,y)).second (fun x => F (u,y) x - d (u,y) x) ≤ L)
    (hp : G.Preserves (A.pairing ht)) (hs : G.LocalScore (A.pairing ht) H)
    (hc : G.Curvature (A.pairing ht)) :
    |(A.pairing ht).bracket F H (Fin.last t)| ≤
      √(((Fintype.card S : ℝ) - t) * (A.pairing ht).Vnext F /
        (2 * (t + 1 : ℝ)) * G.L (A.pairing ht) H) +
      √(4 * ((Fintype.card S : ℝ) - t) * L * (A.pairing ht).Q H) :=
  G.order_averaging (A.pairing ht) F (reference Good F d) H
    (A.shared Good F d ht hm he) (A.distance Good F d ht hL hd) hp hs hc

end Branches

end

end Endpoint.Order

