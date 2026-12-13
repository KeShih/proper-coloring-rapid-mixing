import NoSpare.Partition
import SpareOne.EdgeProduct

/-! # Inserting edges into the blank model

Keep the vertex set and insert the edges in a fixed order. Before inserting
`uv`, the event `x u ≠ x v` has weighted probability at least `a/(1+a)`:
blanking `u` maps each failure injectively to a success of weight `a` times
larger. The initial edgeless partition function is `∏ (|A v| + a)`.
-/

open Finset ColoringFiveQuarters SpareOne
open scoped Classical

namespace NoSpare

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (O : EdgeOrder G) (A : V → Finset ℕ) (p : ℕ)

noncomputable section

/-- Partition function after the first `j` insertions. -/
def Zs (a : ℝ) (j : ℕ) : ℝ := Z (O.F j) A p a

/-- Weighted probability that the next inserted edge is properly colored. -/
def prob (a : ℝ) (i : Fin G.edgeFinset.card) : ℝ :=
  (∑ x ∈ Ω (O.F i.val) (fullList A p),
    if x (O.x i.val) ≠ x (O.y i.val) then wt p a x else 0) / Zs O A p a i.val

variable {O A p}

omit [DecidableEq V] in
/-- The weight of a partial coloring as a product of one factor per site. -/
theorem wt_eq_prod (a : ℝ) (x : V → ℕ) :
    wt p a x = ∏ v, (if x v = blank p v then a else 1) := by
  rw [prod_ite, prod_const_one, mul_one, prod_const, wt, blanks]

theorem Zs_zero (hA : ∀ v, A v ⊆ range p) (a : ℝ) :
    Zs O A p a 0 = ∏ v, (((A v).card : ℝ) + a) := by
  have hΩ : Ω (O.F 0) (fullList A p) = Fintype.piFinset (fullList A p) := by
    ext σ
    simp [Ω, O.h0]
  unfold Zs Z
  rw [hΩ]
  simp_rw [wt_eq_prod]
  rw [← prod_univ_sum (fullList A p) (fun v c => if c = blank p v then a else 1)]
  refine prod_congr rfl fun v _ => ?_
  rw [fullList, sum_insert (blank_notMem hA v v), if_pos rfl, add_comm,
    sum_congr rfl (fun c hc => if_neg (fun h : c = blank p v => blank_notMem hA v v (h ▸ hc)))]
  simp

theorem Zs_last (a : ℝ) : Zs O A p a G.edgeFinset.card = Z G A p a := by
  have he : Ω (O.F G.edgeFinset.card) (fullList A p) = Ω G (fullList A p) := by
    ext σ
    simp only [mem_Ω_iff, O.hlast]
  unfold Zs Z
  rw [he]

theorem prob_ratio {a : ℝ} (ha : 0 < a) (i : Fin G.edgeFinset.card) :
    prob O A p a i = Zs O A p a (i.val + 1) / Zs O A p a i.val := by
  unfold prob
  congr 1
  rw [← sum_filter, (O.step i.val i.isLt).filter_ne]
  rfl

/-- A site other than `u` never carries the private blank of `u`. -/
theorem ne_blank_of_ne (hA : ∀ v, A v ⊆ range p) {H : SimpleGraph V} [DecidableRel H.Adj]
    {x : V → ℕ} (hx : x ∈ Ω H (fullList A p)) {z u : V} (hz : z ≠ u) :
    x z ≠ blank p u := by
  intro h
  rcases mem_fullList.mp (((mem_Ω_iff _ _ _).mp hx).1 z) with h' | h'
  · exact hz (blank_injective p (h'.symm.trans h))
  · exact blank_notMem hA u z (h ▸ h')

/-- Blanking a site keeps a partial coloring proper. -/
theorem update_blank_mem (hA : ∀ v, A v ⊆ range p) {H : SimpleGraph V} [DecidableRel H.Adj]
    {x : V → ℕ} (hx : x ∈ Ω H (fullList A p)) (u : V) :
    Function.update x u (blank p u) ∈ Ω H (fullList A p) := by
  have hne := fun z (hz : z ≠ u) => ne_blank_of_ne hA hx hz
  rw [mem_Ω_iff] at hx ⊢
  obtain ⟨hL, hP⟩ := hx
  refine ⟨fun v => ?_, fun s t hst => ?_⟩
  · by_cases hv : v = u
    · subst hv
      rw [Function.update_self]
      exact mem_fullList.mpr (Or.inl rfl)
    · rw [Function.update_of_ne hv]
      exact hL v
  · by_cases hs : s = u
    · subst hs
      have ht : t ≠ s := hst.ne.symm
      rw [Function.update_self, Function.update_of_ne ht]
      exact (hne t ht).symm
    · by_cases ht : t = u
      · subst ht
        rw [Function.update_self, Function.update_of_ne hs]
        exact hne s hs
      · rw [Function.update_of_ne hs, Function.update_of_ne ht]
        exact hP s t hst

/-- Blanking a non-blank site multiplies the weight by `a`. -/
theorem wt_update_blank {a : ℝ} {x : V → ℕ} {u : V} (hu : x u ≠ blank p u) :
    wt p a (Function.update x u (blank p u)) = a * wt p a x := by
  have hb : blanks p (Function.update x u (blank p u)) = insert u (blanks p x) := by
    ext z
    by_cases hz : z = u
    · subst hz
      simp
    · simp [hz]
  have hu' : u ∉ blanks p x := fun h => hu (mem_blanks.mp h)
  rw [wt, wt, hb, card_insert_of_notMem hu', pow_succ']

theorem prob_lower (hA : ∀ v, A v ⊆ range p) {a : ℝ} (ha : 0 < a) (i : Fin G.edgeFinset.card) :
    a / (1 + a) ≤ prob O A p a i := by
  have hstep := O.step i.val i.isLt
  have huw : O.x i.val ≠ O.y i.val := hstep.adj.ne
  set u := O.x i.val
  set w := O.y i.val
  set S := Ω (O.F i.val) (fullList A p)
  set good := S.filter (fun x => x u ≠ x w)
  set bad := S.filter (fun x => ¬ x u ≠ x w)
  let f : (V → ℕ) → (V → ℕ) := fun x => Function.update x u (blank p u)
  have hnum : (∑ x ∈ S, if x u ≠ x w then wt p a x else 0) = ∑ x ∈ good, wt p a x :=
    (sum_filter _ _).symm
  have hZ : Zs O A p a i.val = ∑ x ∈ good, wt p a x + ∑ x ∈ bad, wt p a x :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ∀ x ∈ bad, x ∈ S ∧ x u = x w := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact ⟨h1, not_not.mp h2⟩
  have hnb : ∀ x ∈ bad, x u ≠ blank p u := fun x hx h =>
    ne_blank_of_ne hA (hbad x hx).1 huw.symm ((hbad x hx).2.symm.trans h)
  have hmaps : ∀ x ∈ bad, f x ∈ good := by
    intro x hx
    refine mem_filter.mpr ⟨update_blank_mem hA (hbad x hx).1 u, ?_⟩
    simp only [f, Function.update_self, Function.update_of_ne huw.symm]
    exact (ne_blank_of_ne hA (hbad x hx).1 huw.symm).symm
  have hinj : Set.InjOn f bad := by
    intro x hx y hy hxy
    funext z
    by_cases hz : z = u
    · subst hz
      have hw := congrFun hxy w
      simp only [f, Function.update_of_ne huw.symm] at hw
      exact (hbad x hx).2.trans (hw.trans (hbad y hy).2.symm)
    · simpa [f, Function.update_of_ne hz] using congrFun hxy z
  have hkey : a * ∑ x ∈ bad, wt p a x ≤ ∑ x ∈ good, wt p a x := by
    rw [mul_sum, ← sum_congr rfl (fun x hx => wt_update_blank (a := a) (hnb x hx)),
      ← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps)
      (fun x _ _ => (wt_pos ha p x).le)
  have hpos : 0 < Zs O A p a i.val := Z_pos _ _ _ ha
  have hpos' : 0 < 1 + a := by linarith
  unfold prob
  rw [hnum, le_div_iff₀ hpos, div_mul_eq_mul_div, div_le_iff₀ hpos', hZ]
  nlinarith

theorem exact_product (hA : ∀ v, A v ⊆ range p) {a : ℝ} (ha : 0 < a) :
    (∏ v, (((A v).card : ℝ) + a)) * ∏ i, prob O A p a i = Z G A p a := by
  rw [← Zs_zero (O := O) hA a, ← Zs_last (O := O) (A := A) (p := p) a,
    funext (prob_ratio (O := O) (A := A) (p := p) ha)]
  exact product_ratios _ (Zs O A p a) (fun j _ => Z_pos _ _ _ ha)

/-- The relative error of a partial product grows by at most `t` per factor
when every factor is at least `β` and the total error budget is at most one. -/
private theorem partial_product_accuracy_lower {m : ℕ} {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 < β)
    (hbudget : m * t ≤ 1) (pr est : Fin m → ℝ) (hp : ∀ i, β ≤ pr i)
    (ha : ∀ i, |est i - pr i| ≤ t * β / 16) (s : Finset (Fin m)) :
    |(∏ i ∈ s, est i) - ∏ i ∈ s, pr i| ≤ (s.card * t) * ∏ i ∈ s, pr i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    set E := ∏ j ∈ s, est j
    set P := ∏ j ∈ s, pr j
    have hpi : 0 ≤ pr i := hβ.le.trans (hp i)
    have hP : 0 ≤ P := prod_nonneg fun j _ => hβ.le.trans (hp j)
    have hs : (s.card : ℝ) ≤ m := by
      exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin m)
    have hle : s.card * t ≤ (1 : ℝ) := (mul_le_mul_of_nonneg_right hs ht).trans hbudget
    have hE : |E| ≤ 2 * P := by
      calc
        |E| = |E - P + P| := by rw [sub_add_cancel]
        _ ≤ |E - P| + |P| := abs_add_le _ _
        _ ≤ s.card * t * P + P := add_le_add ih (abs_of_nonneg hP).le
        _ ≤ 2 * P := by linarith [mul_le_mul_of_nonneg_right hle hP]
    have htb : 0 ≤ t * β / 16 := div_nonneg (mul_nonneg ht hβ.le) (by norm_num)
    have hstep : |est i - pr i| * |E| ≤ t * (pr i * P) := by
      calc
        _ ≤ (t * β / 16) * (2 * P) := mul_le_mul (ha i) hE (abs_nonneg _) htb
        _ = t * ((β / 8) * P) := by ring
        _ ≤ t * (pr i * P) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [hp i]) hP) ht
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    calc
      |est i * E - pr i * P| = |(est i - pr i) * E + pr i * (E - P)| := by congr 1; ring
      _ ≤ |(est i - pr i) * E| + |pr i * (E - P)| := abs_add_le _ _
      _ = |est i - pr i| * |E| + pr i * |E - P| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpi]
      _ ≤ t * (pr i * P) + pr i * (s.card * t * P) :=
        add_le_add hstep (mul_le_mul_of_nonneg_left ih hpi)
      _ = _ := by ring

/-- Product accuracy when every factor is at least `β`. -/
theorem product_accuracy_lower {m : ℕ} {ε β : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hβ : 0 < β)
    (pr est : Fin m → ℝ) (hp : ∀ i, β ≤ pr i)
    (ha : ∀ i, |est i - pr i| ≤ ε * β / (16 * m)) :
    |(∏ i, est i) - ∏ i, pr i| ≤ ε * ∏ i, pr i := by
  by_cases hm : m = 0
  · subst m
    simpa using hε.le
  have hpos : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have heq : (m : ℝ) * (ε / m) = ε := mul_div_cancel₀ _ hpos
  have hb : (m : ℝ) * (ε / m) ≤ 1 := heq.le.trans hε'.le
  have ha' (i : Fin m) : |est i - pr i| ≤ ε / m * β / 16 := by
    convert ha i using 1
    field_simp
  have h := partial_product_accuracy_lower (div_nonneg hε.le (Nat.cast_nonneg m)) hβ hb
    pr est hp ha' univ
  simpa only [card_univ, Fintype.card_fin, heq] using h

/-- Simultaneous additive accuracy `ε a / (16 m (1+a))` of the edge
probabilities gives relative accuracy `ε` for the partition function. -/
theorem Z_accuracy (hA : ∀ v, A v ⊆ range p) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hε' : ε < 1) (est : Fin G.edgeFinset.card → ℝ)
    (h : ∀ i, |est i - prob O A p a i| ≤ ε * (a / (1 + a)) / (16 * G.edgeFinset.card)) :
    |(∏ v, (((A v).card : ℝ) + a)) * (∏ i, est i) - Z G A p a| ≤ ε * Z G A p a := by
  have h0 : 0 < ∏ v, (((A v).card : ℝ) + a) := prod_pos fun v _ => by positivity
  rw [← exact_product (O := O) hA ha, ← mul_sub, abs_mul, abs_of_pos h0, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left
    (product_accuracy_lower hε hε' (div_pos ha (by linarith)) (prob O A p a) est
      (prob_lower hA ha) h) h0.le

end
end NoSpare
