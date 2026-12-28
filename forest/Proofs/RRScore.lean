import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Scores of vertex sets in a weighted graph. Low scores certify small sets with small
boundary weight, and independent retention makes the scores small on average. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Forest.RR

variable {n : ℕ} (J : Fin n → Fin n → ℝ) (a e : ℝ)

/-- Total weight from F to j. -/
def reach (F : Finset (Fin n)) (j : Fin n) : ℝ := ∑ i ∈ F, J i j

def sc (U : Finset (Fin n)) : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 1
  | k+1, F => e + a * ∑ j ∈ U \ F, reach J F j * sc U k (insert j F)

def score (m : ℕ) (U F : Finset (Fin n)) : ℝ := sc J a e U (m + 1 - F.card) F

def low (m : ℕ) (U : Finset (Fin n)) (i : Fin n) : ℝ :=
  if h : i ∈ U then (U.powerset.filter (i ∈ ·)).inf'
    ⟨U, mem_filter.mpr ⟨mem_powerset_self U, h⟩⟩ (score J a e m U) else 1

variable {J a e}

theorem reach_nn (hJ : ∀ i j, 0 ≤ J i j) (F : Finset (Fin n)) (j : Fin n) : 0 ≤ reach J F j :=
  sum_nonneg fun i _ => hJ i j

theorem sc_pos (hJ : ∀ i j, 0 ≤ J i j) (ha : 0 ≤ a) (he : 0 < e) (U : Finset (Fin n)) (k : ℕ)
    (F : Finset (Fin n)) : 0 < sc J a e U k F := by
  induction k generalizing F with
  | zero => exact one_pos
  | succ k ih =>
    have : 0 ≤ ∑ j ∈ U \ F, reach J F j * sc J a e U k (insert j F) :=
      sum_nonneg fun j _ => mul_nonneg (reach_nn hJ F j) (ih _).le
    simp only [sc]
    have := mul_nonneg ha this
    linarith

theorem score_unfold {m : ℕ} {U F : Finset (Fin n)} (hF : F.card ≤ m) :
    score J a e m U F = e + a * ∑ j ∈ U \ F, reach J F j * score J a e m U (insert j F) := by
  unfold score
  rw [show m + 1 - F.card = (m - F.card) + 1 by omega, sc]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [card_insert_of_notMem (mem_sdiff.mp hj).2]
  congr 2
  omega

theorem score_big {m : ℕ} {U F : Finset (Fin n)} (hF : m < F.card) : score J a e m U F = 1 := by
  unfold score
  rw [show m + 1 - F.card = 0 by omega]; rfl

theorem low_le {m : ℕ} {U F : Finset (Fin n)} (hFU : F ⊆ U) {i : Fin n} (hi : i ∈ F) :
    low J a e m U i ≤ score J a e m U F := by
  unfold low
  rw [dif_pos (hFU hi)]
  exact inf'_le _ (mem_filter.mpr ⟨mem_powerset.mpr hFU, hi⟩)

theorem exists_core (m : ℕ) {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) :
    ∃ D ⊆ U, i ∈ D ∧ score J a e m U D = low J a e m U i := by
  unfold low
  rw [dif_pos hi]
  obtain ⟨D, hD, h⟩ := exists_mem_eq_inf' (s := U.powerset.filter (i ∈ ·))
    ⟨U, mem_filter.mpr ⟨mem_powerset_self U, hi⟩⟩ (score J a e m U)
  obtain ⟨h1, h2⟩ := mem_filter.mp hD
  exact ⟨D, mem_powerset.mp h1, h2, h.symm⟩

theorem low_pos (hJ : ∀ i j, 0 ≤ J i j) (ha : 0 ≤ a) (he : 0 < e) (m : ℕ)
    (U : Finset (Fin n)) (i : Fin n) : 0 < low J a e m U i := by
  by_cases hi : i ∈ U
  · obtain ⟨D, -, -, h⟩ := exists_core (J := J) (a := a) (e := e) m hi
    rw [← h]; exact sc_pos hJ ha he U _ _
  · rw [low, dif_neg hi]; exact one_pos

/-- Blocks: classes of sites of low score with the same membership in all selected cores. -/
theorem blocks (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (ha : 0 < a) (he : 0 < e)
    (m : ℕ) (U : Finset (Fin n)) :
    ∃ P : Finset (Finset (Fin n)), P.card ≤ n ∧
      (∀ F ∈ P, F ⊆ U ∧ F.Nonempty ∧ F.card ≤ m ∧
        (∀ i ∈ F, ∀ i' ∈ F, low J a e m U i = low J a e m U i') ∧
        ∑ j ∈ U \ F, reach J F j ≤ (1 + (m:ℝ)^2)/a ∧
        ∀ i ∈ F, ∑ j ∈ U \ F, reach J F j * low J a e m U j ≤
          (1 + (m:ℝ)^2)/a * low J a e m U i) ∧
      (∀ F ∈ P, ∀ F' ∈ P, F ≠ F' → Disjoint F F') ∧
      ∀ i ∈ U, low J a e m U i < 1 → ∃ F ∈ P, i ∈ F := by
  set z := low J a e m U with hz
  have z0 : ∀ i, 0 < z i := low_pos hJ ha.le he m U
  choose! D hDU hiD hDs using fun i (hi : i ∈ U) => exists_core (J := J) (a := a) (e := e) m hi
  let A := U.filter fun i => z i < 1
  have hDm : ∀ i ∈ A, (D i).card ≤ m := by
    intro i hi
    obtain ⟨hiU, h1⟩ := mem_filter.mp hi
    by_contra hc
    have := score_big (J := J) (a := a) (e := e) (U := U) (not_le.mp hc)
    rw [hDs i hiU] at this
    exact absurd this h1.ne
  have hle : ∀ i ∈ U, ∀ j ∈ D i, z j ≤ z i := fun i hi j hj => by
    rw [show z i = low J a e m U i from rfl, ← hDs i hi]; exact low_le (hDU i hi) hj
  -- Weighted boundary of a core.
  have bd : ∀ i ∈ A, a * ∑ j ∈ U \ D i, reach J (D i) j * score J a e m U (insert j (D i)) ≤ z i := by
    intro i hi
    have h1 := score_unfold (J := J) (a := a) (e := e) (U := U) (hDm i hi)
    rw [hDs i (mem_filter.mp hi).1] at h1
    linarith
  have hins : ∀ i ∈ U, ∀ j ∈ U \ D i, insert j (D i) ⊆ U := fun i hi j hj =>
    insert_subset (mem_sdiff.mp hj).1 (hDU i hi)
  have bz : ∀ i ∈ A, ∑ j ∈ U \ D i, reach J (D i) j * z j ≤ z i / a := by
    intro i hi
    rw [le_div_iff₀' ha]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) ha.le) (bd i hi)
    exact mul_le_mul_of_nonneg_left (low_le (hins i (mem_filter.mp hi).1 j hj)
      (mem_insert_self _ _)) (reach_nn hJ _ _)
  have b1 : ∀ i ∈ A, ∑ j ∈ U \ D i, reach J (D i) j ≤ 1 / a := by
    intro i hi
    have hiU := (mem_filter.mp hi).1
    rw [le_div_iff₀' ha]
    have h1 : a * ((∑ j ∈ U \ D i, reach J (D i) j) * z i) ≤ z i := by
      rw [sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) ha.le) (bd i hi)
      exact mul_le_mul_of_nonneg_left (low_le (hins i hiU j hj)
        (mem_insert_of_mem (hiD i hiU))) (reach_nn hJ _ _)
    rw [← mul_assoc] at h1
    exact le_of_mul_le_mul_right (by linarith) (z0 i)
  -- The classes.
  let B : Fin n → Finset (Fin n) := fun i => U.filter fun j => ∀ k ∈ A, (j ∈ D k ↔ i ∈ D k)
  have hself : ∀ i ∈ A, i ∈ B i := fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1, fun _ _ => Iff.rfl⟩
  have hBD : ∀ i ∈ A, B i ⊆ D i := by
    intro i hi j hj
    exact ((mem_filter.mp hj).2 i hi).mpr (hiD i (mem_filter.mp hi).1)
  have hBA : ∀ i ∈ A, ∀ j ∈ B i, j ∈ A := by
    intro i hi j hj
    have := hle i (mem_filter.mp hi).1 j (hBD i hi hj)
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, this.trans_lt (mem_filter.mp hi).2⟩
  have hBB : ∀ i, ∀ j ∈ B i, B j = B i := by
    intro i j hj
    have hj' := (mem_filter.mp hj).2
    ext k
    simp only [B, mem_filter]
    refine and_congr_right fun _ => forall₂_congr fun l hl => ?_
    rw [hj' l hl]
  have hzz : ∀ i ∈ A, ∀ j ∈ B i, z j = z i := by
    intro i hi j hj
    have hjA := hBA i hi j hj
    refine le_antisymm (hle i (mem_filter.mp hi).1 j (hBD i hi hj)) ?_
    refine hle j (mem_filter.mp hjA).1 i (hBD j hjA ?_)
    rw [hBB i j hj]; exact hself i hi
  -- Weights between different classes are small.
  have hsep : ∀ i ∈ A, ∀ i' ∈ B i, ∀ j ∈ U, j ∉ B i → J i' j ≤ 1/a := by
    intro i hi i' hi' j hj hjB
    have : ∃ k ∈ A, ¬ (j ∈ D k ↔ i ∈ D k) := by
      by_contra hc
      push Not at hc
      exact hjB (mem_filter.mpr ⟨hj, hc⟩)
    obtain ⟨k, hk, hne⟩ := this
    have hi'k := (mem_filter.mp hi').2 k hk
    have hi'U := (mem_filter.mp hi').1
    have single : ∀ u ∈ D k, ∀ v ∈ U \ D k, J u v ≤ 1/a := fun u hu v hv =>
      ((single_le_sum (f := fun i => J i v) (fun i _ => hJ i v) hu).trans
        (single_le_sum (f := fun j => reach J (D k) j) (fun j _ => reach_nn hJ _ j) hv)).trans
          (b1 k hk)
    by_cases hik : i ∈ D k
    · have hjk : j ∉ D k := fun h => hne ⟨fun _ => hik, fun _ => h⟩
      exact single i' (hi'k.mpr hik) j (mem_sdiff.mpr ⟨hj, hjk⟩)
    · have hjk : j ∈ D k := by
        by_contra h; exact hne ⟨fun h' => absurd h' h, fun h' => absurd h' hik⟩
      rw [hs]
      exact single j hjk i' (mem_sdiff.mpr ⟨hi'U, fun h => hik (hi'k.mp h)⟩)
  have hBc : ∀ i ∈ A, (B i).card ≤ m := fun i hi => (card_le_card (hBD i hi)).trans (hDm i hi)
  -- Splitting the boundary of a class at its core.
  have hsplit : ∀ i ∈ A, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → ∀ c : ℝ, 0 ≤ c →
      (∀ j ∈ D i, w j ≤ c) → ∑ j ∈ U \ D i, reach J (D i) j * w j ≤ c / a →
      ∑ j ∈ U \ B i, reach J (B i) j * w j ≤ (1 + (m:ℝ)^2)/a * c := by
    intro i hi w hw c hc hwc hout
    have hiU := (mem_filter.mp hi).1
    have e1 : U \ B i = (U \ D i) ∪ (D i \ B i) := by
      ext j
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : j ∈ D i
        · exact Or.inr ⟨h3, h2⟩
        · exact Or.inl ⟨h1, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, fun h => h2 (hBD i hi h)⟩
        · exact ⟨hDU i hiU h1, h2⟩
    have hdis : Disjoint (U \ D i) (D i \ B i) :=
      disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
    rw [e1, sum_union hdis]
    have p1 : ∑ j ∈ U \ D i, reach J (B i) j * w j ≤ c / a := by
      refine le_trans (sum_le_sum fun j _ => ?_) hout
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (hBD i hi)
        fun k _ _ => hJ k j) (hw j)
    have p2 : ∑ j ∈ D i \ B i, reach J (B i) j * w j ≤ (m:ℝ)^2/a * c := by
      have hmB : ((B i).card : ℝ) ≤ m := by exact_mod_cast hBc i hi
      have hmD : ((D i \ B i).card : ℝ) ≤ m := by
        exact_mod_cast (card_le_card sdiff_subset).trans (hDm i hi)
      have hterm : ∀ j ∈ D i \ B i, reach J (B i) j * w j ≤ (m:ℝ)/a * c := by
        intro j hj
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
        have h3 : reach J (B i) j ≤ (m:ℝ)/a := by
          calc reach J (B i) j ≤ ∑ _k ∈ B i, 1/a :=
                sum_le_sum fun k hk => hsep i hi k hk j (hDU i hiU h1) h2
            _ = (B i).card * (1/a) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ m * (1/a) := mul_le_mul_of_nonneg_right hmB (by positivity)
            _ = _ := by ring
        exact mul_le_mul h3 (hwc j h1) (hw j) (by positivity)
      calc _ ≤ ∑ _j ∈ D i \ B i, (m:ℝ)/a * c := sum_le_sum hterm
        _ = (D i \ B i).card * ((m:ℝ)/a * c) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ m * ((m:ℝ)/a * c) := mul_le_mul_of_nonneg_right hmD (by positivity)
        _ = _ := by ring
    calc _ ≤ c/a + (m:ℝ)^2/a * c := add_le_add p1 p2
      _ = _ := by ring
  refine ⟨A.image B, ?_, ?_, ?_, ?_⟩
  · exact card_image_le.trans ((card_le_univ A).trans_eq (Fintype.card_fin n))
  · intro F hF
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hF
    have hiU := (mem_filter.mp hi).1
    refine ⟨filter_subset _ _, ⟨i, hself i hi⟩, hBc i hi, ?_, ?_, ?_⟩
    · intro j hj j' hj'
      exact (hzz i hi j hj).trans (hzz i hi j' hj').symm
    · have := hsplit i hi (fun _ => 1) (fun _ => zero_le_one) 1 zero_le_one (fun _ _ => le_rfl)
        (by simpa using b1 i hi)
      simpa using this
    · intro j hj
      rw [hzz i hi j hj]
      exact hsplit i hi z (fun j => (z0 j).le) (z i) (z0 i).le (hle i hiU) (bz i hi)
  · intro F hF F' hF' hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hF
    obtain ⟨i', hi', rfl⟩ := mem_image.mp hF'
    refine disjoint_left.mpr fun j h1 h2 => hne ?_
    rw [← hBB i j h1, ← hBB i' j h2]
  · intro i hi h1
    have hiA : i ∈ A := mem_filter.mpr ⟨hi, h1⟩
    exact ⟨B i, mem_image_of_mem B hiA, hself i hiA⟩

/-! ### Independent retention -/

/-- Expectation over a random subset with inclusion probability p. -/
def mean (p : ℝ) (I : Finset (Fin n)) (g : Finset (Fin n) → ℝ) : ℝ :=
  ∑ U ∈ I.powerset, p^U.card * (1-p)^(I.card - U.card) * g U

theorem mean_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {I : Finset (Fin n)}
    {f g : Finset (Fin n) → ℝ} (h : ∀ U ⊆ I, f U ≤ g U) : mean p I f ≤ mean p I g :=
  sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (h U (mem_powerset.mp hU))
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))

theorem mean_add (p : ℝ) (I : Finset (Fin n)) (f g : Finset (Fin n) → ℝ) :
    mean p I (fun U => f U + g U) = mean p I f + mean p I g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_smul (p : ℝ) (I : Finset (Fin n)) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    mean p I (fun U => c * f U) = c * mean p I f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun U _ => by ring

theorem mean_sum (p : ℝ) (I : Finset (Fin n)) {ι : Type} (S : Finset ι)
    (f : ι → Finset (Fin n) → ℝ) :
    mean p I (fun U => ∑ s ∈ S, f s U) = ∑ s ∈ S, mean p I (f s) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

theorem mean_split (p : ℝ) {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I)
    (g : Finset (Fin n) → ℝ) :
    mean p (insert j I) g = (1-p) * mean p I g + p * mean p I (fun U => g (insert j U)) := by
  unfold mean
  rw [sum_powerset_insert hj, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun U hU => ?_
    have h1 := card_le_card (mem_powerset.mp hU)
    rw [card_insert_of_notMem hj, show I.card + 1 - U.card = (I.card - U.card) + 1 by omega]
    ring
  · refine sum_congr rfl fun U hU => ?_
    have h2 : j ∉ U := fun h => hj (mem_powerset.mp hU h)
    rw [card_insert_of_notMem hj, card_insert_of_notMem h2,
      show I.card + 1 - (U.card + 1) = I.card - U.card by omega]
    ring

theorem mean_const (p : ℝ) (I : Finset (Fin n)) (c : ℝ) : mean p I (fun _ => c) = c := by
  induction I using Finset.induction_on with
  | empty => simp [mean]
  | insert j s hj ih => rw [mean_split p hj, ih]; ring

/-- Restriction to subsets containing j. -/
theorem mean_mem (p : ℝ) {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I)
    (g : Finset (Fin n) → ℝ) :
    mean p I (fun U => if j ∈ U then g U else 0) =
      p * mean p (I.erase j) (fun U => g (insert j U)) := by
  have h := mean_split p (notMem_erase j I) (fun U => if j ∈ U then g U else 0)
  rw [insert_erase hj] at h
  rw [h]
  have h0 : mean p (I.erase j) (fun U => if j ∈ U then g U else 0) = 0 := by
    refine sum_eq_zero fun U hU => ?_
    have : j ∉ U := fun hc => notMem_erase j I (mem_powerset.mp hU hc)
    simp only [if_neg this, mul_zero]
  rw [h0, mul_zero, zero_add]
  simp only [mem_insert_self, if_true]

def growth (a L : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 + a * ((m:ℝ)+1) * L * growth a L m k

theorem growth_nn {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (m k : ℕ) : 0 ≤ growth a L m k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => unfold growth; positivity

theorem mean_sc (hJ : ∀ i j, 0 ≤ J i j) (ha : 0 ≤ a) {L p : ℝ} (hrow : ∀ i, ∑ j, J i j ≤ L)
    (hL : 0 ≤ L) (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) (I : Finset (Fin n)) :
    ∀ (k : ℕ) (F : Finset (Fin n)), k ≤ m → F.card ≤ m + 1 →  F.card + k ≤ m + 1 →
      mean p (I \ F) (fun U => sc J a (p^m) (U ∪ F) k F) ≤ growth a L m k * p^k := by
  intro k
  induction k with
  | zero =>
    intro F _ _ _
    simp only [sc, mean_const, growth, pow_zero, mul_one, le_refl]
  | succ k ih =>
    intro F hk hF hFk
    have hstep : ∀ U ⊆ I \ F, sc J a (p^m) (U ∪ F) (k+1) F =
        p^m + a * ∑ j ∈ I \ F, reach J F j *
          (if j ∈ U then sc J a (p^m) (U ∪ F) k (insert j F) else 0) := by
      intro U hU
      have e1 : (U ∪ F) \ F = U := by
        rw [union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint]
        exact disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp (hU h1)).2 h2
      simp only [sc, e1, mul_ite, mul_zero]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hU]
    have hcongr : mean p (I \ F) (fun U => sc J a (p^m) (U ∪ F) (k+1) F) =
        mean p (I \ F) (fun U => p^m + a * ∑ j ∈ I \ F, reach J F j *
          (if j ∈ U then sc J a (p^m) (U ∪ F) k (insert j F) else 0)) :=
      sum_congr rfl fun U hU => by beta_reduce; rw [hstep U (mem_powerset.mp hU)]
    rw [hcongr, mean_add, mean_const, mean_smul, mean_sum]
    simp only [mean_smul]
    have hterm : ∀ j ∈ I \ F, mean p (I \ F)
        (fun U => if j ∈ U then sc J a (p^m) (U ∪ F) k (insert j F) else 0) ≤
          p * (growth a L m k * p^k) := by
      intro j hj
      rw [mean_mem p hj]
      refine mul_le_mul_of_nonneg_left ?_ hp
      have e2 : (I \ F).erase j = I \ insert j F := by
        ext x; simp only [mem_erase, mem_sdiff, mem_insert, not_or]; tauto
      have e3 : ∀ U : Finset (Fin n), insert j U ∪ F = U ∪ insert j F := by
        intro U; ext x; simp only [mem_union, mem_insert]; tauto
      simp only [e2, e3]
      have hc := card_insert_of_notMem (mem_sdiff.mp hj).2
      exact ih (insert j F) (by omega) (by omega) (by omega)
    have hreach : ∑ j ∈ I \ F, reach J F j ≤ ((m:ℝ)+1) * L := by
      calc ∑ j ∈ I \ F, reach J F j ≤ ∑ j, reach J F j :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => reach_nn hJ F j
        _ = ∑ i ∈ F, ∑ j, J i j := sum_comm
        _ ≤ ∑ _i ∈ F, L := sum_le_sum fun i _ => hrow i
        _ = F.card * L := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((m:ℝ)+1) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hF) hL
    have hg := growth_nn ha hL m k
    have hpk : 0 ≤ p * (growth a L m k * p^k) := by positivity
    calc p^m + a * ∑ j ∈ I \ F, reach J F j * mean p (I \ F)
          (fun U => if j ∈ U then sc J a (p^m) (U ∪ F) k (insert j F) else 0)
        ≤ p^(k+1) + a * ∑ j ∈ I \ F, reach J F j * (p * (growth a L m k * p^k)) := by
          refine add_le_add (pow_le_pow_of_le_one hp hp1 hk) (mul_le_mul_of_nonneg_left
            (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (reach_nn hJ F j)) ha)
      _ ≤ p^(k+1) + a * ((((m:ℝ)+1) * L) * (p * (growth a L m k * p^k))) := by
          rw [← sum_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hreach hpk) ha)
      _ = growth a L m (k+1) * p^(k+1) := by
          rw [show growth a L m (k+1) = 1 + a * ((m:ℝ)+1) * L * growth a L m k from rfl]; ring

/-- The average low score of a retained site. -/
theorem mean_low (hJ : ∀ i j, 0 ≤ J i j) (ha : 0 ≤ a) {L p : ℝ} (hrow : ∀ i, ∑ j, J i j ≤ L)
    (hL : 0 ≤ L) (hp : 0 < p) (hp1 : p ≤ 1) (m : ℕ) {I : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ I) :
    mean p I (fun U => if i ∈ U then low J a (p^m) m U i else 0) ≤ growth a L m m * p^m := by
  have h1 : mean p I (fun U => if i ∈ U then low J a (p^m) m U i else 0) ≤
      mean p I (fun U => if i ∈ U then sc J a (p^m) U m {i} else 0) := by
    refine mean_mono hp.le hp1 fun U _ => ?_
    split_ifs with h
    · have := low_le (J := J) (a := a) (e := p^m) (m := m) (singleton_subset_iff.mpr h)
        (mem_singleton_self i)
      simpa only [score, card_singleton, Nat.add_sub_cancel] using this
    · exact le_rfl
  refine h1.trans ?_
  rw [mean_mem p hi]
  have h2 := mean_sc hJ ha hrow hL hp.le hp1 m I m {i} le_rfl (by simp) (by simp; omega)
  have e1 : I.erase i = I \ {i} := (sdiff_singleton_eq_erase i I).symm
  have e2 : ∀ U : Finset (Fin n), insert i U = U ∪ {i} := by
    intro U; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  simp only [e1, e2]
  have h3 : 0 ≤ mean p (I \ {i}) (fun U => sc J a (p^m) (U ∪ {i}) m {i}) := by
    rw [← mean_const p (I \ {i}) 0]
    exact mean_mono hp.le hp1 fun U _ => (sc_pos hJ ha (pow_pos hp m) _ _ _).le
  exact (mul_le_of_le_one_left h3 hp1).trans h2

end Forest.RR
