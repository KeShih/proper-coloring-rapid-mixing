import Endpoint.Tree
import Endpoint.Thinning

/-! # Slot counts for marked child inversions -/

namespace Endpoint.ScoreSlots
open Finset Pinning ReportLaw Thinning Erasure
open scoped Classical
noncomputable section

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {live : Finset V} {σ x : V → C} {E : Finset (V → C)}

/-- The tree family may be restricted to an arbitrary subfamily. -/
structure Outgoing (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (live : Finset V) (σ x : V → C) (E : Finset (V → C)) : Prop where
  start : x ∈ pinned G L live σ
  finish : ∀ z ∈ E, z ∈ pinned G L live σ
  tree : ∀ z ∈ E, TreeFlip G live x z

namespace Outgoing
variable (h : Outgoing G L live σ x E)
include h

omit [Fintype C] in
lemma unique {z z' : V → C} (hz : z ∈ E) (hz' : z' ∈ E) {i : V}
    (hne : x i ≠ z i) (he : z i = z' i) : z = z' := by
  have hi : i ∈ live := by
    by_contra hi
    exact hne (((mem_filter.mp h.start).2 i hi).trans
      ((mem_filter.mp (h.finish z hz)).2 i hi).symm)
  exact treeFlip_unique h.start (h.finish z hz) (h.finish z' hz')
    (h.tree z hz) (h.tree z' hz') hi hne he

lemma changed_count (i : V) :
    (E.filter fun z => x i ≠ z i).card ≤ Fintype.card C := by
  rw [← card_univ]
  apply card_le_card_of_injOn (fun z => z i) (fun _ _ => mem_univ _)
  intro z hz z' hz' he
  exact h.unique (mem_filter.mp hz).1 (mem_filter.mp hz').1 (mem_filter.mp hz).2 he

omit [Fintype C] in
lemma forbidden_count (i : V) (c : C) :
    (E.filter fun z => x i ≠ z i ∧ z i = c).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz z' hz'
  obtain ⟨hz,hne,he⟩ := mem_filter.mp hz
  obtain ⟨hz',_,he'⟩ := mem_filter.mp hz'
  exact h.unique hz hz' hne (he.trans he'.symm)

/-- Summed marked-slot counts in the tree difference estimates. -/
lemma total_count (S : Finset V) (hS : S.card ≤ Fintype.card C) :
    ∑ z ∈ E, ((changed S x z).card : ℝ) ≤ (Fintype.card C : ℝ) ^ 2 := by
  simp only [changed, ← sum_boole]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S, (Fintype.card C : ℝ) := sum_le_sum fun i _ => by
      rw [sum_boole]
      exact_mod_cast h.changed_count i
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, sq]
      gcongr

end Outgoing

/-- Fixed assignments at all non-live slots, including virtual positions. -/
def readSlots (v : V → Option C) (S : Finset V) (x : V → C) (i : V) :=
  if i ∈ S then some (x i) else v i

def positives : Index V C → Finset V
  | .inr (.inr (_,_,P,_)) => P
  | _ => ∅

def length (y : Index V C) : ℝ := (positives y).card + (1 : ℝ)

omit [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C] in
lemma length_pos (y : Index V C) : 0 < length y := by unfold length; positivity

def price (y : Index V C) (i : V) (x z : V → C) : ℝ :=
  if x i = z i then 0 else
  match y with
  | .inr (.inr (c,_,P,N)) => if i ∈ P ∨ (i ∈ N ∧ z i = c) then 1 else 0
  | _ => 0

omit [Fintype V] [Fintype C] in
lemma price_nonneg (y : Index V C) (i : V) (x z : V → C) :
    0 ≤ price y i x z := by
  rcases y with _|_|⟨c,b,P,N⟩ <;> simp only [price] <;> split_ifs <;> norm_num

lemma price_sum (h : Outgoing G L live σ x E) (y : Index V C) (i : V) :
    ∑ z ∈ E, price y i x z ≤
      if i ∈ positives y then (Fintype.card C : ℝ) else 1 := by
  rcases y with _|_|⟨c,b,P,N⟩
  · simp [price, positives]
  · simp [price, positives]
  by_cases hi : i ∈ P
  · simp [positives, hi]
    have hc : ((E.filter fun z => x i ≠ z i).card : ℝ) ≤ Fintype.card C :=
      by exact_mod_cast h.changed_count i
    simpa [price, hi, ← sum_boole, Ne, ite_not] using hc
  · simp [positives, hi]
    have hc : ((E.filter fun z => x i ≠ z i ∧ z i = c).card : ℝ) ≤ 1 :=
      by exact_mod_cast h.forbidden_count i c
    rw [← sum_boole] at hc
    refine le_trans (sum_le_sum fun z _ => ?_) hc
    by_cases hne : x i = z i <;> by_cases hn : i ∈ N <;>
      by_cases hzc : z i = c <;> simp [price, hi, hne, hn, hzc]
    split <;> norm_num

omit [Fintype V] [Fintype C] in
lemma price_break (v : V → Option C) (S : Finset V) (y : Index V C)
    (x z : V → C) (i : V)
    (hx : (tests y i).check (readSlots v S x i) = true)
    (hz : (tests y i).check (readSlots v S z i) ≠ true) :
    i ∈ changed S x z ∧ price y i x z = 1 := by
  have hi : i ∈ S := by
    by_contra h
    exact hz (by simpa [readSlots,h] using hx)
  have he : x i ≠ z i := by
    intro he
    exact hz (by simpa [readSlots,hi,he] using hx)
  refine ⟨mem_filter.mpr ⟨hi,he⟩,?_⟩
  rcases y with _|j|⟨c,b,P,N⟩
  · simp [tests,Test.check] at hz
  · by_cases h : i = j
    · subst j
      simp [tests,Test.check,readSlots,hi] at hx
    · simp [tests,Test.check,h] at hz
  · by_cases hp : i ∈ P
    · simp [price,he,hp]
    by_cases hn : i ∈ N
    · have he' : z i = c := by
        simpa [tests,named,Test.check,hp,hn,readSlots,hi] using hz
      simp [price,hp,hn,he']
      exact fun h => he (h.trans he'.symm)
    · simp [tests,named,Test.check,hp,hn] at hz

variable (s Q S : Finset V) (v : V → Option C)

def raw (x : V → C) (y : Index V C) :=
  fullMass s (7/8) (readSlots v S x) Q y

lemma raw_nonneg (x : V → C) (y : Index V C) : 0 ≤ raw s Q S v x y := by
  unfold raw fullMass
  split
  · exact fullWeight_nonneg _ _ (by norm_num) _ _
  · exact le_rfl

lemma raw_lost (x z : V → C) (y : Index V C) :
    max (raw s Q S v x y - raw s Q S v z y) 0 ≤
      (∑ i ∈ changed S x z, price y i x z) * raw s Q S v x y := by
  have hx := raw_nonneg s Q S v x y
  have hz := raw_nonneg s Q S v z y
  have hn := mul_nonneg (sum_nonneg (s := changed S x z)
    (fun i _ => price_nonneg y i x z)) hx
  apply max_le _ hn
  by_cases h : raw s Q S v x y ≤ raw s Q S v z y
  · exact (sub_nonpos.mpr h).trans hn
  have h₁ : ∀ i, (tests y i).check (readSlots v S x i) = true := by
    by_contra hc
    exact h (by simpa [raw,fullMass,hc] using hz)
  have h₂ : ¬ ∀ i, (tests y i).check (readSlots v S z i) = true := by
    intro hc
    exact h (by simp [raw,fullMass,h₁,hc])
  obtain ⟨i,hi⟩ := not_forall.mp h₂
  obtain ⟨hmem,he⟩ := price_break v S y x z i (h₁ i) hi
  have hs := single_le_sum (f := fun i => price y i x z) (fun i _ => price_nonneg y i x z) hmem
  rw [he] at hs
  exact (sub_le_self _ hz).trans (le_mul_of_one_le_left hx hs)

theorem loss_bound (h : Outgoing G L live σ x E) (hS : S.card ≤ Fintype.card C)
    (y : Index V C) :
    ∑ z ∈ E, max (raw s Q S v x y - raw s Q S v z y) 0 ≤
      length y * Fintype.card C * raw s Q S v x y := by
  refine (sum_le_sum (fun z _ => raw_lost s Q S v x z y)).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (raw_nonneg s Q S v x y)
  calc
    _ ≤ ∑ z ∈ E, ∑ i ∈ S, price y i x z := sum_le_sum fun z _ =>
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => price_nonneg y i x z)
    _ ≤ ∑ i ∈ S, ((if i ∈ positives y then (1 : ℝ) else 0) * Fintype.card C + 1) := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      refine (price_sum h y i).trans ?_
      split <;> simp
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul, mul_one]
      unfold length
      rw [add_mul, one_mul]
      have hp : (S.filter fun i => i ∈ positives y).card ≤ (positives y).card :=
        card_le_card fun i hi => (mem_filter.mp hi).2
      gcongr

/-- The price of one slot is the incident positive mass plus the mass
testing the new color negatively. -/
def incident (x z : V → C) (i : V) := ∑ y,
  length y * (price y i x z * raw s Q S v x y)

lemma variation_one_side (x z : V → C) :
    ∑ y, length y * max (raw s Q S v x y - raw s Q S v z y) 0 ≤
      ∑ i ∈ changed S x z, incident s Q S v x z i := by
  unfold incident
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← mul_sum, ← sum_mul]
  exact mul_le_mul_of_nonneg_left (raw_lost s Q S v x z y) (length_pos y).le

theorem variation (x z : V → C) {K : ℝ}
    (hx : ∀ i ∈ changed S x z, incident s Q S v x z i ≤ K)
    (hz : ∀ i ∈ changed S x z, incident s Q S v z x i ≤ K) :
    ∑ y, length y * |raw s Q S v z y - raw s Q S v x y| ≤
      2 * K * (changed S x z).card := by
  have he : changed S z x = changed S x z := by ext; simp [changed,ne_comm]
  have h₁ := (variation_one_side s Q S v x z).trans (sum_le_sum hx)
  have h₂ := variation_one_side s Q S v z x
  rw [he] at h₂
  have h := add_le_add h₁ (h₂.trans (sum_le_sum hz))
  rw [← sum_add_distrib, sum_const, nsmul_eq_mul] at h
  refine le_trans ?_ (h.trans_eq (by ring))
  apply sum_le_sum
  intro y _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (length_pos y).le
  rw [abs_le]
  constructor <;> linarith [le_max_left (raw s Q S v x y - raw s Q S v z y) 0,
    le_max_right (raw s Q S v x y - raw s Q S v z y) 0,
    le_max_left (raw s Q S v z y - raw s Q S v x y) 0,
    le_max_right (raw s Q S v z y - raw s Q S v x y) 0]

lemma weighted_w (k : ℕ) : ((k : ℝ) + 1) * Reports.w k ≤ 4 := by
  have hk : 2 * (k : ℝ) * (k+1) ≤ 4 * 3 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      by_cases h : k = 0
      · norm_num [h]
      have ht : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      nlinarith
  have ha : (-1 : ℝ) ^ k ≤ 1 := by
    simpa using (le_abs_self ((-1 : ℝ) ^ k)).trans_eq (by simp [abs_pow] : |(-1 : ℝ)^k| = 1)
  unfold Reports.w
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ k + 1 by positivity)]

omit [Fintype V] in
private lemma sampled (P N : Finset V) (hp : P ∪ N ⊆ Q) :
    sample s (7/8) Q P N (3/4) (3/4) = prob Q (6/7) (P ∪ N) := by
  have hi (i : V) (h : i ∈ s \ Q) : i ∉ P ∪ N := fun hx => (mem_sdiff.mp h).2 (hp hx)
  unfold sample prob
  rw [prod_eq_one (s := s \ Q) (fun i h => if_neg (hi i h)), mul_one]
  rw [← prod_sdiff hp]
  rw [mul_comm]
  congr 1
  · rw [← prod_const]
    apply prod_congr rfl
    intro i hi'
    rcases mem_union.mp hi' with h|h
    · rw [if_pos h]
      norm_num
    · rw [if_pos h]
      split <;> norm_num
  · rw [← prod_const]
    apply prod_congr rfl
    intro i hi'
    have hm := (mem_sdiff.mp hi').2
    rw [if_neg (fun h => hm (mem_union_left _ h)), if_neg (fun h => hm (mem_union_right _ h))]
    norm_num

def exactIndex (c : C) (e : Finset V × Finset V) : Index V C :=
  .inr (.inr (c,false,e.1,e.2))

private lemma exact_data (x : V → C) (c : C) (P N : Finset V)
    (h : raw s Q S v x (exactIndex c (P,N)) ≠ 0) :
    P ∪ N ⊆ Q ∧
    P = (P ∪ N).filter (fun i => readSlots v S x i = some c) ∧
    N = (P ∪ N).filter (fun i => readSlots v S x i ≠ some c) ∧
    raw s Q S v x (exactIndex c (P,N)) = prob Q (6/7) (P ∪ N) * Reports.w P.card := by
  simp only [raw,fullMass,exactIndex,tests,fullWeight,Bool.false_eq_true,if_false] at h ⊢
  split_ifs at h with ht hs
  · obtain ⟨hok,hp,hn,hd⟩ := hs
    have hq : P ∪ N ⊆ Q := by
      intro i hi
      by_contra hno
      have him := mem_sdiff.mpr ⟨(union_subset hp hn) hi,hno⟩
      apply h
      unfold exactRecord sample
      have hm : ∏ j ∈ s \ Q, (if j ∈ P ∪ N then (0 : ℝ) else 1) = 0 := by
        apply prod_eq_zero him
        exact if_pos hi
      rw [hm, mul_zero, zero_mul]
    have hP : ∀ i ∈ P, readSlots v S x i = some c := by
      intro i hi
      simpa [named,hi,Test.check] using ht i
    have hN : ∀ i ∈ N, readSlots v S x i ≠ some c := by
      intro i hi
      simpa [named,hi,disjoint_left.mp hd.symm hi,Test.check] using ht i
    refine ⟨hq,?_,?_,?_⟩
    · ext i
      simp only [mem_filter,mem_union]
      exact ⟨fun hi => ⟨Or.inl hi,hP i hi⟩,fun ⟨h₁,h₂⟩ => h₁.resolve_right
        (fun h => hN i h h₂)⟩
    · ext i
      simp only [mem_filter,mem_union]
      exact ⟨fun hi => ⟨Or.inr hi,hN i hi⟩,fun ⟨h₁,h₂⟩ => h₁.resolve_left
        (fun h => h₂ (hP i h))⟩
    · simp [ht,hok,hp,hn,hd,exactRecord,sampled s Q P N hq]
  all_goals contradiction

/-- A sampled subset determines its eligible exact record at a fixed
color. Hence the sum with the positive-count factor is at most four. -/
theorem exact_bound (x : V → C) (c : C) :
    ∑ e, length (exactIndex c e) * raw s Q S v x (exactIndex c e) ≤ 4 := by
  let A := univ.filter fun e => raw s Q S v x (exactIndex c e) ≠ 0
  let f (e : Finset V × Finset V) := e.1 ∪ e.2
  have hsub : A.image f ⊆ Q.powerset := by
    intro R h
    obtain ⟨⟨P,N⟩,he,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (exact_data s Q S v x c P N (mem_filter.mp he).2).1
  have hinj : Set.InjOn f (↑A) := by
    rintro ⟨P,N⟩ he ⟨P',N'⟩ he' h
    obtain ⟨_,hP,hN,_⟩ := exact_data s Q S v x c P N (mem_filter.mp he).2
    obtain ⟨_,hP',hN',_⟩ := exact_data s Q S v x c P' N' (mem_filter.mp he').2
    change P ∪ N = P' ∪ N' at h
    rw [h] at hP hN
    exact Prod.ext (hP.trans hP'.symm) (hN.trans hN'.symm)
  calc
    _ = ∑ e ∈ A, length (exactIndex c e) * raw s Q S v x (exactIndex c e) := by
      symm
      exact sum_subset (subset_univ _) fun e _ he => by
        have hz : raw s Q S v x (exactIndex c e) = 0 := by simpa [A] using he
        rw [hz, mul_zero]
    _ ≤ ∑ R ∈ A.image f, prob Q (6/7) R * 4 := by
      rw [sum_image hinj]
      apply sum_le_sum
      rintro ⟨P,N⟩ he
      have h := (exact_data s Q S v x c P N (mem_filter.mp he).2).2.2.2
      rw [h, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (weighted_w P.card)
        (prob_nonneg Q _ (by norm_num) (by norm_num) _)
    _ ≤ ∑ R ∈ Q.powerset, prob Q (6/7) R * 4 :=
      sum_le_sum_of_subset_of_nonneg hsub fun R _ _ => mul_nonneg
        (prob_nonneg Q _ (by norm_num) (by norm_num) _) (by norm_num)
    _ = _ := avg_const Q (6/7) 4

def namedCharge (x z : V → C) (i : V) (c : C) (b : Bool)
    (e : Finset V × Finset V) : ℝ :=
  let y : Index V C := .inr (.inr (c,b,e))
  length y * (price y i x z * raw s Q S v x y)

lemma named_exact (x z : V → C) (i : V) (c : C) :
    ∑ e, namedCharge s Q S v x z i c false e ≤ 4 := by
  refine le_trans ?_ (exact_bound s Q S v x c)
  apply sum_le_sum
  rintro ⟨P,N⟩ _
  let y := exactIndex c (P,N)
  have h : price y i x z ≤ 1 := by
    unfold y exactIndex
    simp only [price]
    split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (raw_nonneg s Q S v x y) h) (length_pos y).le

private lemma named_zero (x z : V → C) (i : V) (hi : i ∈ S)
    (c : C) (hx : x i ≠ c) (hz : z i ≠ c) (b : Bool) (e : Finset V × Finset V) :
    namedCharge s Q S v x z i c b e = 0 := by
  rcases e with ⟨P,N⟩
  by_cases hp : i ∈ P
  · have ht : ¬ ∀ j, (named c P N j).check (readSlots v S x j) = true := by
      intro h
      simpa [named,hp,Test.check,readSlots,hi,hx] using h i
    simp [namedCharge, raw, fullMass, tests, ht]
  · simp [namedCharge, price, hp, hz]

lemma incident_bound (x z : V → C) (i : V) (hi : i ∈ S) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ c ∈ ({x i, z i} : Finset C), ∑ e, namedCharge s Q S v x z i c true e ≤ B) :
    incident s Q S v x z i ≤ 2 * (B + 4) := by
  let f (c : C) := ∑ b, ∑ e, namedCharge s Q S v x z i c b e
  have he : incident s Q S v x z i = ∑ c, f c := by
    unfold incident
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [price, ite_self, zero_mul, mul_zero, sum_const_zero, zero_add,
      Fintype.sum_prod_type, f, namedCharge]
  rw [he]
  let R : Finset C := {x i,z i}
  have hr : R.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  calc
    _ = ∑ c ∈ R, f c := by
      symm
      apply sum_subset (subset_univ _)
      intro c _ hc
      have hn : x i ≠ c ∧ z i ≠ c := by simpa [R,ne_comm] using hc
      exact sum_eq_zero fun b _ => sum_eq_zero fun e _ =>
        named_zero s Q S v x z i hi c hn.1 hn.2 b e
    _ ≤ ∑ _ ∈ R, (B + 4) := by
      apply sum_le_sum
      intro c hc
      unfold f
      rw [Fintype.sum_bool]
      exact add_le_add (hp c hc) (named_exact s Q S v x z i c)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

/-- Variation for real full reports, leaving only the type-3 incident
pair bound at a single slot as input. -/
theorem variation_of_pair (x z : V → C) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ a b : V → C, ∀ i ∈ S, ∀ c ∈ ({a i,b i} : Finset C),
      ∑ e, namedCharge s Q S v a b i c true e ≤ B) :
    ∑ y, length y * |raw s Q S v z y - raw s Q S v x y| ≤
      2 * (2 * (B + 4)) * (changed S x z).card := by
  apply variation
  · intro i hi
    have hm := (mem_filter.mp hi).1
    exact incident_bound s Q S v x z i hm hB (hp x z i hm)
  · intro i hi
    have hm := (mem_filter.mp hi).1
    exact incident_bound s Q S v z x i hm hB (hp z x i hm)

end
end Endpoint.ScoreSlots
