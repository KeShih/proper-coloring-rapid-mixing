import Endpoint.UniformLine
import ColoringFiveQuarters.Consequences

/-! # Hamming contraction on a list-colouring space

All comparisons hold for arbitrary pairs of proper colourings. The argument
does not use paths through other colourings, or extend test functions away
from their domain. -/

open Finset ColoringFiveQuarters

namespace Endpoint

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def dis (x y : V → C) (v : V) : ℝ := if x v = y v then 0 else 1

def ham (x y : V → C) : ℝ := ∑ v, dis x y v

omit [Fintype V] [DecidableEq V] in
lemma dis_nonneg (x y : V → C) (v : V) : 0 ≤ dis x y v := by
  unfold dis
  split <;> norm_num

omit [DecidableEq V] in
lemma ham_nonneg (x y : V → C) : 0 ≤ ham x y :=
  sum_nonneg fun v _ => dis_nonneg _ _ v

omit [DecidableEq V] in
lemma ham_le (x y : V → C) : ham x y ≤ Fintype.card V := by
  simpa [ham] using (sum_le_sum (s := univ) (f := dis x y) (g := fun _ => (1 : ℝ))
    fun i _ => by unfold dis; split <;> simp)

omit [DecidableEq V] in
lemma ham_self (x : V → C) : ham x x = 0 := by simp [ham, dis]

omit [DecidableEq V] in
lemma ham_one {x y : V → C} (h : x ≠ y) : 1 ≤ ham x y := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp h
  calc
    1 = dis x y v := by simp [dis, hv]
    _ ≤ _ := single_le_sum (f := dis x y) (fun i _ => dis_nonneg _ _ i) (mem_univ v)

lemma ham_change (x y : V → C) (v : V) (a b : C) :
    ham (recolor x v a) (recolor y v b) = ham x y - dis x y v + if a = b then 0 else 1 := by
  unfold ham
  rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ (dis x y) (mem_univ v)]
  have he : ∑ i ∈ univ.erase v, dis (recolor x v a) (recolor y v b) i =
      ∑ i ∈ univ.erase v, dis x y i := by
    apply sum_congr rfl
    intro i hi
    simp [dis, recolor, (mem_erase.mp hi).1]
  rw [he, add_sub_cancel_left, add_comm]
  simp [dis, recolor]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

def badNbr (x y : V → C) (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, dis x y u

omit [DecidableEq V] in
lemma badNbr_nonneg (x y : V → C) (v : V) : 0 ≤ badNbr G x y v :=
  sum_nonneg fun i _ => dis_nonneg _ _ i

omit [DecidableEq V] in
lemma badNbr_comm (x y : V → C) (v : V) : badNbr G x y v = badNbr G y x v := by
  simp only [badNbr, dis, @eq_comm _ (x _) (y _)]

omit [DecidableEq V] in
lemma sum_badNbr (x y : V → C) (D : ℝ) (hD : ∀ i, (G.degree i : ℝ) ≤ D) :
    ∑ v, badNbr G x y v ≤ D * ham x y := by
  have h : ∀ v, badNbr G x y v = ∑ u : V, if G.Adj u v then dis x y u else 0 := by
    intro v
    rw [← sum_filter]
    have he : univ.filter (fun u => G.Adj u v) = G.neighborFinset v := by
      ext u
      simp [SimpleGraph.adj_comm]
    rw [he]
    rfl
  simp_rw [h]
  rw [sum_comm, ham, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter]
  have he : univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
  rw [he, sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  exact mul_le_mul_of_nonneg_right (hD _) (dis_nonneg _ _ _)

omit [DecidableEq V] in
lemma avail_sdiff_le (x y : V → C) (v : V) :
    ((avail G L x v \ avail G L y v).card : ℝ) ≤ badNbr G x y v := by
  let S := (G.neighborFinset v).filter fun u => x u ≠ y u
  have hsub : avail G L x v \ avail G L y v ⊆ S.image y := by
    intro c hc
    simp only [mem_sdiff, avail, mem_filter] at hc
    have hnot : ¬ ∀ u, G.Adj v u → y u ≠ c := fun h => hc.2 ⟨hc.1.1, h⟩
    push Not at hnot
    obtain ⟨u, hu, huc⟩ := hnot
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hu,
      fun hxy => hc.1.2 u hu (hxy.trans huc)⟩, huc⟩
  have hcard := (card_le_card hsub).trans card_image_le
  have he : badNbr G x y v = (S.card : ℝ) := by
    unfold badNbr dis S
    rw [← sum_boole]
    simp
  rw [he]
  exact_mod_cast hcard

/-- A Lipschitz estimate confined to the set of legal states. -/
def HamBound (f : (V → C) → ℝ) (K : ℝ) : Prop :=
  ∀ x ∈ Ω G L, ∀ y ∈ Ω G L, |f x - f y| ≤ K * ham x y

lemma site_bound {f : (V → C) → ℝ} {K s : ℝ} (hf : HamBound G L f K)
    (hK : 0 ≤ K) (hs : 0 < s)
    (hsize : ∀ x ∈ Ω G L, ∀ i, s ≤ (availCard G L x i : ℝ))
    {x y : V → C} (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (v : V) :
    |Pv G L v f x - Pv G L v f y| ≤
      K * (ham x y - dis x y v) + badNbr G x y v / s * K := by
  have hm : ∀ z ∈ Ω G L, ∀ w,
      ((avail G L z v \ avail G L w v).card : ℝ) / (avail G L z v).card ≤
      badNbr G z w v / s := by
    intro z hz w
    exact (div_le_div_of_nonneg_right (avail_sdiff_le G L z w v)
      (hs.le.trans (hsize z hz v))).trans
      (div_le_div_of_nonneg_left (badNbr_nonneg G z w v) hs (hsize z hz v))
  apply line_comparison ⟨x v, self_mem_avail hx v⟩ ⟨y v, self_mem_avail hy v⟩
    (fun c => f (recolor x v c)) (fun d => f (recolor y v d)) _ _ _ hK
    (hm x hx y) (by rw [badNbr_comm]; exact hm y hy x)
  · intro c hc hc'
    simpa [ham_change] using hf _ (recolor_mem_Ω hx hc) _ (recolor_mem_Ω hy hc')
  · intro c hc d hd
    apply (hf _ (recolor_mem_Ω hx hc) _ (recolor_mem_Ω hy hd)).trans
    rw [ham_change]
    split <;> linarith

variable [Nonempty V]

/-- The column sum of disagreements yields the exact Dobrushin factor. -/
lemma heat_contraction {f : (V → C) → ℝ} {K s D : ℝ} (hf : HamBound G L f K)
    (hK : 0 ≤ K) (hs : 0 < s) (hD : ∀ i, (G.degree i : ℝ) ≤ D)
    (hsize : ∀ x ∈ Ω G L, ∀ i, s ≤ (availCard G L x i : ℝ)) :
    HamBound G L (markovApply (Ω G L) (heatBathKernel G L) f)
      ((1 - (1 - D / s) / Fintype.card V) * K) := by
  intro x hx y hy
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [markovApply_heatBathKernel f hx, markovApply_heatBathKernel f hy,
    PheatBath, PheatBath, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn]
  apply (div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => site_bound G L hf hK hs hsize hx hy v))
    hn.le).trans
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← sum_div]
  change (K * ((Fintype.card V : ℝ) * ham x y - ham x y) +
    (∑ v, badNbr G x y v) / s * K) / _ ≤ _
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sum_badNbr G x y D hD) hs.le) hK) _) hn.le)
  exact le_of_eq (by field_simp; ring)

end

end Endpoint
