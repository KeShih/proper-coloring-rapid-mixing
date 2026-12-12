import Endpoint.Pinning
import Endpoint.Dobrushin

/-! # The common exterior projection in the order comparison

We identify the conditional law given the exterior with the uniform law
on a list problem on the induced graph, preserving each single-site line.
-/

namespace Endpoint.Order

open Finset ColoringFiveQuarters Pinning

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (s : Finset V) (x : V → C)

abbrev inside := G.induce (↑s : Set V)

def lists (i : ↥s) : Finset C :=
  (L i).filter fun c => ∀ j, j ∉ s → G.Adj i j → x j ≠ c

def paste (y : ↥s → C) (v : V) : C := if h : v ∈ s then y ⟨v,h⟩ else x v

omit [Fintype V] [DecidableEq C] in
@[simp] lemma paste_in (y : ↥s → C) (i : ↥s) : paste s x y i = y i := by
  simp [paste, i.property]

omit [Fintype V] [DecidableEq C] in
lemma paste_out (y : ↥s → C) {v : V} (h : v ∉ s) : paste s x y v = x v := by
  simp [paste, h]

omit [Fintype V] [DecidableEq C] in
lemma paste_injective : Function.Injective (paste s x) := by
  intro y z he
  funext i
  simpa using congrFun he i.val

lemma paste_mem (hx : x ∈ Ω G L) {y : ↥s → C} (hy : y ∈ Ω (inside G s) (lists G L s x)) :
    paste s x y ∈ pinned G L s x := by
  obtain ⟨hxl,hxg⟩ := (mem_Ω_iff _ _ _).mp hx
  obtain ⟨hyl,hyg⟩ := (mem_Ω_iff _ _ _).mp hy
  refine mem_filter.mpr ⟨(mem_Ω_iff _ _ _).mpr ⟨?_, ?_⟩, fun _ h => paste_out _ _ _ h⟩
  · intro v
    by_cases h : v ∈ s
    · simpa [paste, h] using (mem_filter.mp (hyl ⟨v,h⟩)).1
    · rw [paste_out _ _ _ h]
      exact hxl v
  · intro v w hvw
    by_cases hv : v ∈ s <;> by_cases hw : w ∈ s
    · simpa [paste, hv, hw] using hyg ⟨v,hv⟩ ⟨w,hw⟩ hvw
    · simpa [paste, hv, hw] using ((mem_filter.mp (hyl ⟨v,hv⟩)).2 w hw hvw).symm
    · simpa [paste, hv, hw] using (mem_filter.mp (hyl ⟨w,hw⟩)).2 v hv hvw.symm
    · simpa [paste, hv, hw] using hxg v w hvw

lemma pinned_eq (hx : x ∈ Ω G L) :
    pinned G L s x = (Ω (inside G s) (lists G L s x)).image (paste s x) := by
  ext z
  rw [mem_image]
  constructor
  · intro hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hzl,hzg⟩ := (mem_Ω_iff _ _ _).mp hz
    refine ⟨fun i => z i, (mem_Ω_iff _ _ _).mpr ⟨fun i => ?_, fun i j h => hzg i j h⟩, ?_⟩
    · refine mem_filter.mpr ⟨hzl i, fun j hj hij => ?_⟩
      rw [← he j hj]
      exact (hzg i j hij).symm
    · funext v
      by_cases h : v ∈ s
      · simp [paste,h]
      · simp [paste,h,he v h]
  · rintro ⟨y, hy, rfl⟩
    exact paste_mem G L s x hx hy

lemma pinned_mean (hx : x ∈ Ω G L) (f : (V → C) → ℝ) :
    finE (pinned G L s x) f =
      finE (Ω (inside G s) (lists G L s x)) (f ∘ paste s x) := by
  rw [pinned_eq G L s x hx]
  unfold finE
  rw [sum_image (paste_injective s x).injOn, card_image_of_injective _ (paste_injective s x)]
  rfl

lemma pinned_variance (hx : x ∈ Ω G L) (f : (V → C) → ℝ) :
    finVar (pinned G L s x) f =
      finVar (Ω (inside G s) (lists G L s x)) (f ∘ paste s x) := by
  unfold finVar finNormSq finInner
  rw [pinned_mean G L s x hx, pinned_mean G L s x hx]
  rfl

lemma avail_inside (y : ↥s → C) (i : ↥s) :
    avail (inside G s) (lists G L s x) y i = avail G L (paste s x y) i := by
  ext c
  simp only [avail, lists, mem_filter]
  constructor
  · rintro ⟨⟨hc,he⟩,hi⟩
    refine ⟨hc, fun j hj => ?_⟩
    by_cases h : j ∈ s
    · simpa [paste,h] using hi ⟨j,h⟩ hj
    · rw [paste_out _ _ _ h]
      exact he j h hj
  · rintro ⟨hc,h⟩
    refine ⟨⟨hc,fun j hj hij => ?_⟩, fun j hj => ?_⟩
    · simpa [paste,hj] using h j hij
    · simpa using h j hj

omit [Fintype V] [DecidableEq C] in
lemma paste_recolor (y : ↥s → C) (i : ↥s) (c : C) :
    paste s x (recolor y i c) = recolor (paste s x y) i c := by
  funext j
  by_cases he : j = i.val
  · subst j
    simp [recolor]
  unfold recolor
  rw [Function.update_of_ne he]
  by_cases hj : j ∈ s
  · have hi : (⟨j,hj⟩ : ↥s) ≠ i := fun h => he (congrArg Subtype.val h)
    simp [paste, hj, hi]
  · simp [paste, hj]

lemma line (f : (V → C) → ℝ) (y : ↥s → C) (i : ↥s) :
    Qv (inside G s) (lists G L s x) i (f ∘ paste s x) y =
      Qv G L i f (paste s x y) := by
  simp only [Qv, Pv, availCard, avail_inside, Function.comp_apply]
  congr 2
  exact sum_congr rfl fun c _ => congrArg f (paste_recolor s x y i c)

lemma energy (hx : x ∈ Ω G L) (f : (V → C) → ℝ) :
    finInner (Ω (inside G s) (lists G L s x)) (f ∘ paste s x)
        (Lop (inside G s) (lists G L s x) (f ∘ paste s x)) =
      ∑ i ∈ s, finNormSq (pinned G L s x) (Qv G L i f) := by
  rw [finInner_Lop_eq_sum_normSq, sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun i _ => ?_
  unfold finNormSq finInner
  rw [pinned_mean G L s x hx]
  refine finE_congr _ fun y _ => ?_
  rw [line G L s x f y i]
  rfl

/-- When the exterior leaves at least `D + b` colours on each selected
site, all internal lines have size at least `b`. -/
lemma good_fiber [Nonempty ↥s] (hx : x ∈ Ω G L) (f : (V → C) → ℝ)
    {D b : ℝ} (hD : ∀ i : ↥s, ((inside G s).degree i : ℝ) ≤ D)
    (hb : 2 ≤ b) (hDb : 2 * D ≤ b)
    (hgood : ∀ i, D + b ≤ ((lists G L s x i).card : ℝ)) :
    finVar (pinned G L s x) f ≤
      2 * ∑ i ∈ s, finNormSq (pinned G L s x) (Qv G L i f) := by
  have hb' : 0 < b := by linarith
  have hp (i : ↥s) : ((inside G s).degree i : ℝ) + b ≤ (lists G L s x i).card :=
    (add_le_add_left (hD i) _).trans (hgood i)
  have hs : ∀ i : ↥s, (inside G s).degree i + 2 ≤ (lists G L s x i).card := by
    intro i
    exact_mod_cast (show ((inside G s).degree i : ℝ) + 2 ≤ (lists G L s x i).card by
      linarith [hp i])
  have hl : ∀ y ∈ Ω (inside G s) (lists G L s x), ∀ i,
      b ≤ (availCard (inside G s) (lists G L s x) y i : ℝ) := by
    intro y _ i
    have hk := availCard_ge_sub_degree (inside G s) (lists G L s x) y i
    have hk' : ((lists G L s x i).card : ℝ) ≤
        availCard (inside G s) (lists G L s x) y i + ((inside G s).degree i : ℝ) := by
      exact_mod_cast Nat.sub_le_iff_le_add.mp hk
    linarith [hp i]
  have hgap := dobrushin hs hD hb' (by linarith) hl (f ∘ paste s x)
  rw [energy G L s x hx f, ← pinned_variance G L s x hx f] at hgap
  have hhalf : 1 / 2 ≤ 1 - D / b := by
    have : D / b ≤ 1 / 2 := (div_le_iff₀ hb').mpr (by linarith)
    linarith
  linarith [mul_le_mul_of_nonneg_right hhalf (finVar_nonneg (pinned G L s x) f)]

/-- Every extension has at most as many available colours as the
exterior palette. The bad event can be enlarged arbitrarily. -/
lemma extension_le {y : V → C} (hy : y ∈ pinned G L s x) (i : ↥s) :
    availCard G L y i ≤ (lists G L s x i).card := by
  apply card_le_card
  intro c hc
  obtain ⟨hl,ha⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hl,fun j hj hij => ?_⟩
  rw [← (mem_filter.mp hy).2 j hj]
  exact ha j hij

def exception (bad : (V → C) → Prop) [DecidablePred bad] (f : (V → C) → ℝ)
    (y : V → C) : ℝ := if bad y then f y ^ 2 else 0

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
lemma exception_nonneg (bad : (V → C) → Prop) [DecidablePred bad] (f : (V → C) → ℝ)
    (y : V → C) : 0 ≤ exception bad f y := by
  unfold exception
  split <;> positivity

lemma fiber_bound (hx : x ∈ Ω G L) (f : (V → C) → ℝ)
    (bad : (V → C) → Prop) [DecidablePred bad]
    {D b : ℝ} (hD : ∀ i : ↥s, ((inside G s).degree i : ℝ) ≤ D)
    (hb : 2 ≤ b) (hDb : 2 * D ≤ b)
    (hbad : ∀ y ∈ Ω G L, ∀ i ∈ s, (availCard G L y i : ℝ) < D + b → bad y) :
    finVar (pinned G L s x) f ≤
      2 * (∑ i ∈ s, finNormSq (pinned G L s x) (Qv G L i f)) +
      finE (pinned G L s x) (exception bad f) := by
  have hn := finE_nonneg (pinned G L s x) (fun y _ => exception_nonneg bad f y)
  by_cases h : s.Nonempty
  · let _ : Nonempty ↥s := h.to_subtype
    by_cases hg : ∀ i, D + b ≤ ((lists G L s x i).card : ℝ)
    · exact (good_fiber G L s x hx f hD hb hDb hg).trans (le_add_of_nonneg_right hn)
    · push Not at hg
      obtain ⟨i,hi⟩ := hg
      have he : finE (pinned G L s x) (exception bad f) = finNormSq (pinned G L s x) f := by
        refine finE_congr _ fun y hy => ?_
        have ha := Nat.cast_le (α := ℝ) |>.mpr (extension_le G L s x hy i)
        exact (if_pos (hbad y (mem_filter.mp hy).1 i i.property (ha.trans_lt hi))).trans (sq _)
      rw [he, finVar_eq_sub_sq _ (pinned_nonempty hx s)]
      exact (sub_le_self _ (sq_nonneg _)).trans (le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => finNormSq_nonneg _ _)))
  · obtain rfl : s = ∅ := not_nonempty_iff_eq_empty.mp h
    have he : pinned G L ∅ x = {x} := by
      ext y
      simp only [pinned, mem_filter, mem_singleton]
      exact ⟨fun h => funext fun v => h.2 v (notMem_empty _),
        by rintro rfl; exact ⟨hx, fun _ _ => rfl⟩⟩
    rw [he] at hn ⊢
    simpa [finVar, finNormSq, finInner, finE] using hn

def exterior (s : Finset V) (y : V → C) : ↥sᶜ → C := fun v => y v

lemma exterior_fiber :
    ((Ω G L).filter fun y => exterior s y = exterior s x) = pinned G L s x := by
  ext y
  simp only [pinned, mem_filter, and_congr_right_iff]
  intro _
  constructor
  · exact fun h v hv => congrFun h ⟨v,mem_compl.mpr hv⟩
  · exact fun h => funext fun v => h v (mem_compl.mp v.property)

lemma average_fiber (f : (V → C) → ℝ) :
    finE (Ω G L) (fun y => finE (pinned G L s y) f) = finE (Ω G L) f := by
  have h := finE_given (Ω G L) (exterior s) f
  unfold given at h
  simp only [exterior_fiber] at h
  exact h

/-- The original conditional mean given the exterior of the selected set. -/
def project (f : (V → C) → ℝ) (y : V → C) : ℝ := finE (pinned G L s y) f

lemma project_eq (f : (V → C) → ℝ) {y z : V → C}
    (h : ∀ v ∉ s, y v = z v) : project G L s f y = project G L s f z := by
  have he : exterior s y = exterior s z :=
    funext fun i => h i (mem_compl.mp i.property)
  unfold project
  rw [← exterior_fiber, ← exterior_fiber, he]

lemma project_variance (f : (V → C) → ℝ) :
    finE (Ω G L) (fun y => (f y - project G L s f y) ^ 2) =
    finE (Ω G L) (fun y => finVar (pinned G L s y) f) := by
  rw [← average_fiber G L s (fun y => (f y - project G L s f y) ^ 2)]
  refine finE_congr _ fun z _ => finE_congr _ fun y hy => ?_
  rw [project_eq G L s f (mem_filter.mp hy).2, sq]
  rfl

lemma average_energy (f : (V → C) → ℝ) :
    finE (Ω G L) (fun y => ∑ i ∈ s, finNormSq (pinned G L s y) (Qv G L i f)) ≤
      finInner (Ω G L) f (Lop G L f) := by
  rw [finInner_Lop_eq_sum_normSq]
  have he : finE (Ω G L) (fun y => ∑ i ∈ s, finNormSq (pinned G L s y) (Qv G L i f)) =
      ∑ i ∈ s, finE (Ω G L) (fun y => finNormSq (pinned G L s y) (Qv G L i f)) := by
    unfold finE
    rw [sum_comm, sum_div]
  rw [he]
  unfold finNormSq finInner
  simp_rw [average_fiber]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => finNormSq_nonneg _ _)

/-- The fixed-schedule exterior projection estimate (9). `D` bounds the
internal degree and `b` is the line-size threshold on good exteriors. -/
theorem projection (f : (V → C) → ℝ)
    (bad : (V → C) → Prop) [DecidablePred bad]
    {D b : ℝ} (hD : ∀ i : ↥s, ((inside G s).degree i : ℝ) ≤ D)
    (hb : 2 ≤ b) (hDb : 2 * D ≤ b)
    (hbad : ∀ y ∈ Ω G L, ∀ i ∈ s, (availCard G L y i : ℝ) < D + b → bad y) :
    finE (Ω G L) (fun y => (f y - project G L s f y) ^ 2) ≤
      2 * finInner (Ω G L) f (Lop G L f) + finE (Ω G L) (exception bad f) := by
  rw [project_variance]
  refine (finE_mono _ fun y hy => fiber_bound G L s y hy f bad hD hb hDb hbad).trans ?_
  rw [finE_add, finE_smul, average_fiber]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (average_energy G L s f) (by norm_num)) _

omit [DecidableEq C] in
lemma degree_inside (i : ↥s) :
    (inside G s).degree i = ((G.neighborFinset i) ∩ s).card := by
  have he : ((inside G s).neighborFinset i).image Subtype.val = G.neighborFinset i ∩ s := by
    ext v
    rw [mem_image, mem_inter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(G.mem_neighborFinset i j).mpr
        (((inside G s).mem_neighborFinset i j).mp hj), j.property⟩
    · rintro ⟨hv,hs⟩
      exact ⟨⟨v,hs⟩, ((inside G s).mem_neighborFinset i _).mpr
        ((G.mem_neighborFinset i v).mp hv), rfl⟩
  rw [← he, card_image_of_injective _ Subtype.val_injective,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Ordinary colourings with the constants of the reveal theorem.
The event may include further failures such as excessive multiplicity. -/
theorem ordinary_projection (q : ℕ) (S : Finset V) (hs : s ⊆ S)
    (f : (V → ℕ) → ℝ) (bad : (V → ℕ) → Prop) [DecidablePred bad]
    {a l : ℝ} (hlarge : 2 ≤ 5 * a * q) (hl : l ≤ a)
    (hcap : ∀ v, (((G.neighborFinset v) ∩ s).card : ℝ) ≤ l * q)
    (hbad : ∀ y ∈ Ω G (unifList q), ∀ i ∈ S,
      (availCard G (unifList q) y i : ℝ) < 10 * a * q → bad y) :
    finE (Ω G (unifList q)) (fun y => (f y - project G (unifList q) s f y) ^ 2) ≤
      2 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) +
      finE (Ω G (unifList q)) (exception bad f) := by
  have hle := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg q)
  apply projection G (unifList q) s f bad (D := l * q) _ hlarge (by linarith)
  · intro y hy i hi h
    exact hbad y hy i (hs hi) (by linarith)
  · intro i
    rw [degree_inside]
    exact hcap i

section Observations

variable {Y : Type*} [Fintype Y]
    (k : (V → C) → Y → ℝ) (f : (V → C) → ℝ)

/-- The posterior mean under a uniform original law. A zero-mass
observation can have any assigned value. -/
def posterior (z : Y) : ℝ :=
  (∑ y ∈ Ω G L, k y z * f y) / ∑ y ∈ Ω G L, k y z

omit [Fintype Y] in
lemma centered (hk : ∀ y ∈ Ω G L, ∀ z, 0 ≤ k y z) (z : Y) :
    ∑ y ∈ Ω G L, k y z * (f y - posterior G L k f z) = 0 := by
  by_cases hz : ∑ y ∈ Ω G L, k y z = 0
  · have h := (sum_eq_zero_iff_of_nonneg (fun y hy => hk y hy z)).mp hz
    exact sum_eq_zero fun y hy => by rw [h y hy, zero_mul]
  · simp only [posterior, mul_sub, sum_sub_distrib, ← sum_mul, mul_div_cancel₀ _ hz, sub_self]

/-- Pythagoras for the observation, including channels with overlapping
fibres. The conditional law of an erased label is immaterial. -/
theorem split_loss (hk : ∀ y ∈ Ω G L, ∀ z, 0 ≤ k y z) (g : Y → ℝ) :
    finE (Ω G L) (fun y => ∑ z, k y z * (f y - posterior G L k f z) ^ 2) +
      finE (Ω G L) (fun y => ∑ z, k y z * (posterior G L k f z - g z) ^ 2) =
    finE (Ω G L) (fun y => ∑ z, k y z * (f y - g z) ^ 2) := by
  unfold finE
  rw [← add_div]
  congr 1
  rw [sum_comm, sum_comm (f := fun y z => k y z * (posterior G L k f z - g z) ^ 2),
    sum_comm (f := fun y z => k y z * (f y - g z) ^ 2), ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have h := centered G L k f hk z
  rw [← sum_add_distrib]
  calc
    _ = ∑ y ∈ Ω G L, (k y z * (f y - g z) ^ 2 -
        k y z * (f y - posterior G L k f z) * (2 * (posterior G L k f z - g z))) :=
      sum_congr rfl fun y _ => by ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, h, zero_mul, sub_zero]

/-- Both projection losses together are bounded by (9) for each
schedule whose observation determines all unselected labels. -/
theorem observed_projection (bad : (V → C) → Prop) [DecidablePred bad]
    {D b : ℝ} (hD : ∀ i : ↥s, ((inside G s).degree i : ℝ) ≤ D)
    (hb : 2 ≤ b) (hDb : 2 * D ≤ b)
    (hbad : ∀ y ∈ Ω G L, ∀ i ∈ s, (availCard G L y i : ℝ) < D + b → bad y)
    (hk : ∀ y ∈ Ω G L, ∀ z, 0 ≤ k y z)
    (ht : ∀ y ∈ Ω G L, ∑ z, k y z = 1) (record : Y → V → C)
    (hre : ∀ y ∈ Ω G L, ∀ z, k y z ≠ 0 → ∀ v ∉ s, record z v = y v) :
    finE (Ω G L) (fun y => ∑ z, k y z * (f y - posterior G L k f z) ^ 2) +
      finE (Ω G L) (fun y => ∑ z, k y z *
        (posterior G L k f z - project G L s f (record z)) ^ 2) ≤
      2 * finInner (Ω G L) f (Lop G L f) + finE (Ω G L) (exception bad f) := by
  rw [split_loss G L k f hk (fun z => project G L s f (record z))]
  refine le_trans (le_of_eq ?_) (projection G L s f bad hD hb hDb hbad)
  refine finE_congr _ fun y hy => ?_
  calc
    _ = ∑ z, k y z * (f y - project G L s f y) ^ 2 := by
      refine sum_congr rfl fun z _ => ?_
      by_cases h : k y z = 0
      · simp [h]
      · rw [project_eq G L s f (hre y hy z h)]
    _ = _ := by rw [← sum_mul, ht y hy, one_mul]

end Observations

end

end Endpoint.Order


