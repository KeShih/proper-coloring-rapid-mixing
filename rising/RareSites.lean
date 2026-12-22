import WeightedPins
import WarmUp

/-!
# Relative thresholds for rare list entries

A color is rare if its activity is below a fixed fraction of another
entry at the same site. This definition is invariant under sitewise
rescaling, even when all activities at a site are very small.
-/

open Finset ColoringFiveQuarters Potts Potts.Loc
namespace Rising.Fields.Warm
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {β : Sym2 V → ℝ} {h : V → ℕ → ℝ} {b : ℝ} {q : ℕ}

def rare (L : V → Finset ℕ) (h : V → ℕ → ℝ) (s : ℝ) (i : V) (x : V → ℕ) : ℝ := by
  classical
  exact if ∃ a ∈ L i, h i (x i) < s * h i a then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma rare_le (s : ℝ) (i : V) (x : V → ℕ) : rare L h s i x ≤ 1 := by
  classical
  unfold rare
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma rare_ge (s : ℝ) (i : V) (x : V → ℕ) : 0 ≤ rare L h s i x := by
  classical
  unfold rare
  split_ifs <;> norm_num

lemma tilt_bounds (hb : 0 < b) (hb1 : b ≤ 1)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) :
    b ^ G.edgeFinset.card * (∏ i, h i (x i)) ≤ weight G β h x ∧
      weight G β h x ≤ ∏ i, h i (x i) := by
  have hsub : mono G x ⊆ G.edgeFinset := filter_subset _ _
  have hf : 0 ≤ ∏ i, h i (x i) :=
    prod_nonneg fun i _ => (hh i _ (Fintype.mem_piFinset.mp hx i)).1.le
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hf
    refine (pow_le_pow_of_le_one hb.le hb1 (card_le_card hsub)).trans ?_
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => hb.le) fun e he => (hB e (hsub he)).1
  · exact mul_le_of_le_one_left hf (prod_le_one
      (fun e he => hb.le.trans (hB e (hsub he)).1) fun e he => (hB e (hsub he)).2)

lemma weight_pos (hb : 0 < b) (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1) :
    ∀ x ∈ Fintype.piFinset L, 0 < weight G β h x :=
  fun _ hx => mul_pos (prod_pos fun e he => hb.trans_le (hB e (mem_filter.mp he).1).1)
    (prod_pos fun i _ => (hh i _ (Fintype.mem_piFinset.mp hx i)).1)

private lemma factor_at (h : V → ℕ → ℝ) (x : V → ℕ) (i : V) (a : ℕ) :
    (∏ j, h j (Function.update x i a j)) = h i a * ∏ j ∈ univ.erase i, h j (x j) := by
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  refine congrArg (h i a * ·) (prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma conditional_rare {s : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : ∀ v, L v ⊆ range q) (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) (i : V) :
    condE (Fintype.piFinset L) (weight G β h) (rare L h s i) (univ.erase i) x ≤
      q * (s / b ^ G.edgeFinset.card) := by
  classical
  let w := weight G β h
  let y := Function.update x i
  let Z := ∑ a ∈ L i, w (y a)
  have hp : ∀ a ∈ L i, 0 < w (y a) :=
    fun a ha => weight_pos hb hB hh _ (update_mem_piFinset hx ha)
  have hZ : 0 < Z := sum_pos hp ⟨x i,Fintype.mem_piFinset.mp hx i⟩
  let M := b ^ G.edgeFinset.card
  have hM : 0 < M := pow_pos hb _
  have hterm : ∀ a ∈ L i, w (y a) * rare L h s i (y a) ≤ s / M * Z := by
    intro a ha
    unfold rare
    split_ifs with hr
    · obtain ⟨d,hd,hda⟩ := hr
      simp only [y, Function.update_self] at hda
      have hD : w (y d) ≤ Z := single_le_sum (fun z hz => (hp z hz).le) hd
      have h₁ := (tilt_bounds hb hb1 hB hh (update_mem_piFinset hx ha)).2
      have h₂ := (tilt_bounds hb hb1 hB hh (update_mem_piFinset hx hd)).1
      rw [factor_at] at h₁ h₂
      have hrest : 0 ≤ ∏ j ∈ univ.erase i, h j (x j) :=
        prod_nonneg fun j _ => (hh _ _ (Fintype.mem_piFinset.mp hx j)).1.le
      rw [mul_one, div_mul_eq_mul_div, le_div_iff₀ hM]
      calc w (y a) * M ≤ (s * h i d * ∏ j ∈ univ.erase i, h j (x j)) * M :=
              mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right hda.le hrest)) hM.le
           _ = s * (M * (h i d * ∏ j ∈ univ.erase i, h j (x j))) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (h₂.trans hD) hs
    · rw [mul_zero]
      exact mul_nonneg (div_nonneg hs hM.le) hZ.le
  rw [condE_eq_update hx, div_le_iff₀ hZ]
  calc _ ≤ ∑ _a ∈ L i, s / M * Z := sum_le_sum hterm
       _ = (L i).card * (s / M * Z) := by rw [sum_const,nsmul_eq_mul]
       _ ≤ q * (s / M) * Z := by
         rw [mul_assoc (q : ℝ)]
         have hcard : ((L i).card : ℝ) ≤ q := by
           exact_mod_cast (card_le_card (hL i)).trans (card_range q).le
         exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (div_nonneg hs hM.le) hZ.le)

lemma rare_drift [Nonempty V] {s : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hb1 : b ≤ 1)
    (hL : ∀ v, L v ⊆ range q) (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) (i : V) :
    Kop (Fintype.piFinset L) (weight G β h) (rare L h s i) x -
      q * (s / b ^ G.edgeFinset.card) ≤ (1 - 1 / (Fintype.card V : ℝ)) *
       (rare L h s i x - q * (s / b ^ G.edgeFinset.card)) := by
  classical
  let Ω := Fintype.piFinset L
  let w := weight G β h
  let R := rare L h s i
  let n : ℝ := Fintype.card V
  let r : ℝ := q * (s / b ^ G.edgeFinset.card)
  have hp := weight_pos hb hB hh
  have hn : 0 < n := by unfold n; positivity
  have off : ∀ j ∈ univ.erase i, condE Ω w R (univ.erase j) x = R x := by
    intro j hj
    have hne := (mem_erase.mp hj).1.symm
    refine Eq.trans ?_ (condE_const (fun y hy => (hp y hy).le) hx (hp x hx) (R x) (univ.erase j))
    rw [condE_eq_update hx, condE_eq_update hx]
    refine congrArg (· / ∑ a ∈ L j, w (Function.update x j a))
      (sum_congr rfl fun a _ => ?_)
    simp only [R, w, rare, Function.update_of_ne hne]
  have hstep : ∑ j, condE Ω w R (univ.erase j) x ≤ r + (n * R x - R x) := by
    rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl off]
    have id : R x + ∑ _j ∈ univ.erase i, R x = n * R x := by
      calc _ = ∑ _j : V, R x := add_sum_erase _ (fun _ => R x) (mem_univ i)
           _ = _ := by simp [n]
    refine add_le_add (conditional_rare hs hb hb1 hL hB hh hx i) ?_
    linarith
  change n⁻¹ * (∑ j, condE Ω w R (univ.erase j) x) - r ≤ (1 - 1 / n) * (R x - r)
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hn.le)) (le_refl r)).trans ?_
  apply le_of_eq
  field_simp
  ring

lemma good_mass {s : ℝ} (hs : 0 < s) (hb : 0 < b) (hb1 : b ≤ 1)
    (hq : 0 < q) (hL : ∀ v, L v ⊆ range q)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i, ∀ a ∈ L i, 0 < h i a ∧ h i a ≤ 1)
    {x : V → ℕ} (hx : x ∈ Fintype.piFinset L)
    (hgood : ∀ i, ∀ a ∈ L i, s * h i a ≤ h i (x i)) :
    b ^ G.edgeFinset.card * s ^ Fintype.card V / (q : ℝ) ^ Fintype.card V ≤
      normLaw (Fintype.piFinset L) (weight G β h) x := by
  let Ω := Fintype.piFinset L
  let w := weight G β h
  let M := b ^ G.edgeFinset.card
  let n := Fintype.card V
  have hM : 0 < M := pow_pos hb _
  have hp := weight_pos hb hB hh
  have hZ : 0 < ∑ y ∈ Ω, w y :=
    (hp _ hx).trans_le (single_le_sum (fun y hy => (hp y hy).le) hx)
  have hcard : (Ω.card : ℝ) ≤ (q : ℝ) ^ n := by
    unfold Ω n
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ i, ((L i).card : ℝ) ≤ ∏ _i : V, (q : ℝ) :=
           prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => by
             exact_mod_cast (card_le_card (hL i)).trans (card_range q).le
         _ = _ := by rw [prod_const,card_univ]
  have step : ∀ y ∈ Ω, M * s ^ n * w y ≤ w x := by
    intro y hy
    have hm : s ^ n * ∏ i, h i (y i) ≤ ∏ i, h i (x i) := by
      rw [show s ^ n = ∏ _i : V, s by simp [n], ← prod_mul_distrib]
      exact prod_le_prod (fun i _ => mul_nonneg hs.le
        (hh i _ (Fintype.mem_piFinset.mp hy i)).1.le)
        (fun i _ => hgood i _ (Fintype.mem_piFinset.mp hy i))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (tilt_bounds hb hb1 hB hh hy).2 (pow_nonneg hs.le n)).trans hm)
      hM.le).trans (tilt_bounds hb hb1 hB hh hx).1
  unfold normLaw
  rw [div_le_div_iff₀ (by positivity : 0 < (q : ℝ) ^ Fintype.card V) hZ, mul_sum]
  refine (sum_le_sum step).trans ?_
  rw [sum_const,nsmul_eq_mul]
  change (Ω.card : ℝ) * w x ≤ w x * (q : ℝ) ^ n
  rw [mul_comm (w x)]
  exact mul_le_mul_of_nonneg_right hcard (hp x hx).le

end
end Rising.Fields.Warm

