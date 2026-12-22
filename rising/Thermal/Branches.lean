import Thermal.Partition
import Thermal.SumTape
import Potts.Counting.FinalRelabel
/-! A single fair tape for all exceptional assignments, including empty lists. -/
open Finset Potts Potts.Final
noncomputable section
namespace Thermal.Exceptions
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (L : V → Finset ℕ) (β : Sym2 V → ℚ) (η δ : ℚ)

def splitError := δ / ((Fintype.card (Branch S L) : ℚ) + 1)

def lengthAt (i : Branch S L) :=
  finalLenNames (splitGraph G S) (splitList S L i.val) (splitFactor β) η (splitError S L δ)

def runAt (i : Branch S L) (w : Fin (lengthAt G S L β η δ i) → Bool) :=
  finalAlgNames (splitGraph G S) (splitList S L i.val) (splitFactor β) η (splitError S L δ) w

def bits := ∑ i, lengthAt G S L β η δ i

def estimate (w : Fin (bits G S L β η δ) → Bool) :=
  total (lengthAt G S L β η δ) (runAt G S L β η δ) w

def test : Bool :=
  decide (∃ d : Branch S L,
    Rotor.rotorTest (zeroGraph (splitGraph G S) (splitFactor β)) (splitList S L d.val) = true)

def branchSize : ℝ := (Fintype.card V : ℝ) * (Fintype.card V + 1) +
  G.edgeFinset.card + (univ.biUnion L).card + 3

def riskCost (r : ℕ) (δ : ℚ) : ℝ := Real.log (1 / (δ : ℝ)) + r + 1

def bitBound (r : ℕ) : ℝ :=
  r * (2 ^ 256 * branchSize G L ^ 80 * (1 / (η : ℝ)) ^ 32 * riskCost r δ)

lemma size_bound (d : Branch S L) :
    (Fintype.card (Copy V) : ℝ) + (splitGraph G S).edgeFinset.card +
      (univ.biUnion (splitList S L d.val)).card + 2 ≤ branchSize G L := by
  have hs : univ.biUnion (splitList S L d.val) ⊆ insert 0 (univ.biUnion L) := by
    intro a ha
    obtain ⟨u,_,ha⟩ := mem_biUnion.mp ha
    by_cases hi : u.1 ∈ S
    · have hc := Fintype.mem_piFinset.mp d.property u.1
      have he : a = d.val u.1 := by simpa [splitList,hi] using ha
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨u.1,mem_univ _,by simpa [he,hi] using hc⟩)
    by_cases hj : u.2 = none
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u.1,mem_univ _,by simpa [splitList,hi,hj] using ha⟩)
    · simp only [splitList,if_neg hi,if_neg hj,mem_singleton] at ha
      exact mem_insert.mpr (Or.inl ha)
  have hk : ((univ.biUnion (splitList S L d.val)).card : ℝ) ≤
      (univ.biUnion L).card + (1:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_insert_le _ _)
  rw [edge_count,branchSize,Fintype.card_prod,Fintype.card_option]
  push_cast
  linarith

variable {G S L β η δ}

lemma splitError_ok (S : Finset V) (L : V → Finset ℕ) (hd : 0 < δ) (hd1 : δ < 1) :
    0 < splitError S L δ ∧ splitError S L δ < 1 := by
  unfold splitError
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr
    (hd1.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩

lemma risk_bound (S : Finset V) (L : V → Finset ℕ) (hd : 0 < δ) :
    Real.log (1 / (splitError S L δ : ℝ)) + 1 ≤ riskCost (Fintype.card (Branch S L)) δ := by
  have hp : 0 < (δ : ℝ) := by exact_mod_cast hd
  unfold splitError riskCost
  push_cast
  rw [div_div_eq_mul_div,← div_mul_eq_mul_div, Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos
    (show 0 < (Fintype.card (Branch S L) : ℝ) + 1 by positivity)]

lemma Z_nn (A : V → Finset ℕ) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) :
    0 ≤ Z G A β := by
  refine sum_nonneg fun x _ => prod_nonneg fun e he => ?_
  exact_mod_cast (hβ e (mem_filter.mp he).1).1

theorem branches (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i ∉ S, ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ((L i).card : ℚ))
    (hη : 0 < η) (hη1 : η < 1) (hd : 0 < δ) (hd1 : δ < 1) :
    (test G S L β = true ↔ 0 < Z G L β) ∧
    Estimate (bits G S L β η δ) (estimate G S L β η δ) (Z G L β) η δ ∧
    (bits G S L β η δ : ℝ) ≤ bitBound G L η δ (∏ i ∈ S, (L i).card) := by
  let z := fun i : Branch S L => Z (splitGraph G S) (splitList S L i.val) (splitFactor β)
  have hb := split_factor_ok G S β hβ
  have hz (i : Branch S L) : 0 ≤ z i := Z_nn _ hb
  have hsum : ∑ i, z i = Z G L β := sum_Z G S L β
  obtain ⟨he,he1⟩ := splitError_ok S L hd hd1
  have hall (i : Branch S L) :=
    list_potts_fpras_names (splitGraph G S) (splitList S L i.val) (splitFactor β)
      hb (spare_ok G S L β hβ hs _) η (splitError S L δ) hη hη1 he he1 (z i) rfl
  refine ⟨?_,?_,?_⟩
  · rw [test,decide_eq_true_eq,← hsum]
    constructor
    · rintro ⟨i,h⟩
      exact lt_of_lt_of_le ((hall i).1.mp h) (single_le_sum (fun j _ => hz j) (mem_univ i))
    · intro hp
      by_contra he'
      apply (not_le.mpr hp)
      exact sum_nonpos fun i _ => le_of_not_gt fun h => he' ⟨i,(hall i).1.mpr h⟩
  · rw [← hsum]
    refine add_estimates _ _ z (by exact_mod_cast hd.le) fun i => ?_
    obtain ⟨_,h0,hp,ha,_⟩ := hall i
    refine ⟨hz i,h0,hp,?_⟩
    have herr : (splitError S L δ : ℝ) = (δ:ℝ) / ((Fintype.card (Branch S L) : ℝ)+1) := by
      unfold splitError
      push_cast
      rfl
    rw [← herr]
    exact ha
  · rw [← count_branches S L,bits,Nat.cast_sum,bitBound,← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun i _ => ?_
    apply (hall i).2.2.2.2.trans
    have he' : 0 < (splitError S L δ : ℝ) := by exact_mod_cast he
    have he1' : (splitError S L δ : ℝ) ≤ 1 := by exact_mod_cast he1.le
    have hp := Real.log_nonneg ((one_le_div he').mpr he1')
    have hr := risk_bound S L hd
    refine mul_le_mul ?_ hr (by linarith) ?_
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (size_bound G S L i) _)
          (by positivity)) (by positivity)
    · positivity

end Thermal.Exceptions
