import ColoringFiveQuarters.Defs

/-! # Changing the order of a marked erasure

Sections 4 and 5 of the endpoint proof. The residual assignment space can be
padded with zero weights, so all children can use one finite type `X`. The
outer weights of marked histories need not be probabilities.
-/

open Finset

namespace Endpoint.Insertion

noncomputable section

variable {X P C V T I : Type*} {t : ℕ}

lemma weighted_cauchy [Fintype I] {w a b z : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, z i ^ 2 ≤ a i * b i) :
    (∑ i, w i * z i) ^ 2 ≤ (∑ i, w i * a i) * ∑ i, w i * b i := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hw i) (ha i)) (fun i _ => mul_nonneg (hw i) (hb i))
  intro i _
  rw [mul_pow, mul_mul_mul_comm (w i) (a i), ← sq]
  exact mul_le_mul_of_nonneg_left (hz i) (sq_nonneg _)

structure Law (X : Type*) [Fintype X] where
  prob : X → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  total : ∑ x, prob x = 1

namespace Law

variable [Fintype X] (μ : Law X) (f g : X → ℝ)

def mean : ℝ := ∑ x, μ.prob x * f x

def second : ℝ := μ.mean fun x => f x ^ 2

def centered : X → ℝ := fun x => f x - μ.mean f

def variance : ℝ := μ.second (μ.centered f)

def cov : ℝ := μ.mean fun x => μ.centered f x * g x

lemma second_nonneg : 0 ≤ μ.second f :=
  sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _)

lemma variance_nonneg : 0 ≤ μ.variance f := μ.second_nonneg _

lemma variance_eq : μ.variance f = μ.second f - μ.mean f ^ 2 := by
  unfold variance second centered
  have h : ∀ x, μ.prob x * (f x - μ.mean f) ^ 2 =
      μ.prob x * f x ^ 2 - 2 * μ.mean f * (μ.prob x * f x) +
      μ.prob x * μ.mean f ^ 2 := fun x => by ring
  unfold mean at h ⊢
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, μ.total]
  ring

lemma variance_le : μ.variance f ≤ μ.second f := by
  rw [μ.variance_eq]
  exact sub_le_self _ (sq_nonneg _)

lemma cov_centered : μ.cov f g = μ.cov f (μ.centered g) := by
  have h : ∑ x, μ.prob x * μ.centered f x = 0 := by
    simp [centered, mul_sub, sum_sub_distrib, ← sum_mul, μ.total, mean]
  unfold cov mean
  simp only [centered, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul] at *
  rw [h]
  ring

lemma cov_sq_le_second : μ.cov f g ^ 2 ≤ μ.variance f * μ.second g := by
  exact weighted_cauchy (z := fun x => μ.centered f x * g x)
    (a := fun x => μ.centered f x ^ 2) (b := fun x => g x ^ 2)
    μ.nonneg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => (mul_pow ..).le)

lemma cov_sq_le : μ.cov f g ^ 2 ≤ μ.variance f * μ.variance g := by
  rw [μ.cov_centered]
  exact μ.cov_sq_le_second f _

lemma cov_sub (h : X → ℝ) :
    μ.cov (fun x => f x - g x) h = μ.cov f h - μ.cov g h := by
  have he : μ.mean (fun x => f x - g x) = μ.mean f - μ.mean g := by
    simp only [mean, mul_sub, sum_sub_distrib]
  have hc : μ.centered (fun x => f x - g x) = fun x => μ.centered f x - μ.centered g x := by
    funext x
    simp only [centered, he]
    ring
  simp only [cov, hc, sub_mul, mean, mul_sub, sum_sub_distrib]

lemma cov_sum [Fintype I] (H : I → X → ℝ) :
    μ.cov f (fun x => ∑ i, H i x) = ∑ i, μ.cov f (H i) := by
  simp only [cov, mean, mul_sum]
  rw [sum_comm]

lemma second_sub_le (d : X → ℝ) :
    μ.second (fun x => f x - g x) ≤
      2 * (μ.second (fun x => f x - d x) + μ.second (fun x => g x - d x)) := by
  unfold second mean
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_add, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x + g x - 2 * d x)]) (μ.nonneg x)

/-! Equation (13). A report `y` is drawn with probability `p y x` given
the parent assignment `x`. Its unconditional mass is `μ.mean (p y)`. -/

def reportMean (p : X → ℝ) : ℝ := μ.mean (fun x => f x * p x) / μ.mean p

def reportShift (p : X → ℝ) : ℝ := μ.reportMean f p - μ.mean f

def reportLoss [Fintype I] (p : I → X → ℝ) : ℝ :=
  ∑ y, μ.mean (p y) * μ.reportShift f (p y) ^ 2

lemma cov_eq_mass_shift (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    μ.cov f p = μ.mean p * μ.reportShift f p := by
  have h : μ.mean (fun x => f x * p x) = μ.mean p * μ.reportMean f p := by
    unfold reportMean
    by_cases hz : μ.mean p = 0
    · have he : ∀ x, μ.prob x * p x = 0 := fun x =>
        (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (hp x))).mp hz x
          (mem_univ x)
      rw [hz, zero_mul]
      exact sum_eq_zero fun x _ => by rw [mul_left_comm, he x, mul_zero]
    · rw [mul_div_cancel₀ _ hz]
  rw [reportShift, mul_sub, ← h]
  simp only [cov, centered, mean, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by ring

lemma reportLoss_eq_cov [Fintype I] (p : I → X → ℝ) (hp : ∀ y x, 0 ≤ p y x) :
    μ.reportLoss f p =
      μ.cov f (fun x => ∑ y, p y x * μ.reportShift f (p y)) := by
  rw [μ.cov_sum f (fun y x => p y x * μ.reportShift f (p y))]
  refine sum_congr rfl fun y _ => ?_
  rw [sq, ← mul_assoc, ← μ.cov_eq_mass_shift f (p y) (hp y)]
  simp only [cov, mean, sum_mul, mul_assoc]


end Law

/-- Weighted Cauchy with possibly empty sets of participating slots.
Lean's division by zero contributes zero on the right. -/
lemma tree_cauchy [Fintype I] {k d : I → ℝ} {σ : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hd : ∀ i, k i = 0 → d i = 0)
    (hσ : ∑ i, k i ≤ σ) :
    (∑ i, d i) ^ 2 / σ ≤ ∑ i, d i ^ 2 / k i := by
  have hn : ∀ i ∈ univ, 0 ≤ d i ^ 2 / k i := fun i _ => div_nonneg (sq_nonneg _) (hk i)
  refine div_le_of_le_mul₀ ((sum_nonneg (fun i _ => hk i)).trans hσ) (sum_nonneg hn) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hσ (sum_nonneg hn))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ hn (fun i _ => hk i)
  intro i _
  by_cases h : k i = 0
  · simp [h, hd i h]
  · rw [div_mul_cancel₀ _ h]

/-- Equation (17). Each charge for a surviving vertex consumes a unit
of spare gained at its own erasure, including gains before skipped steps. -/
lemma incidence (nodes : Finset V) (charge : Fin (t + 1) → V → ℝ)
    (spare : Fin (t + 2) → V → ℝ)
    (hzero : ∀ v ∈ nodes, 0 ≤ spare 0 v)
    (hgain : ∀ r v, v ∈ nodes → charge r v ≤ spare r.succ v - spare r.castSucc v) :
    (∑ r, ∑ v ∈ nodes, charge r v) ≤ ∑ v ∈ nodes, spare (Fin.last (t + 1)) v := by
  rw [sum_comm]
  refine sum_le_sum fun v hv => (sum_le_sum fun r _ => hgain r v hv).trans ?_
  have hs := Fin.sum_univ_succ (fun r => spare r v)
  have hl := Fin.sum_univ_castSucc (fun r => spare r v)
  rw [sum_sub_distrib]
  linarith [hzero v hv]

/-- A marked history `p` is an insertable last report with its parent.
For each fixed insertion position, deletion recovers at most one `p`.
The schedule ratio `B` is `m - t` in the application. -/
structure Pairing (P C X : Type*) [Fintype X] (t : ℕ) where
  put : Fin (t + 1) → P ↪ C
  ord : C → ℝ
  nonneg : ∀ c, 0 ≤ ord c
  B : ℝ
  B_nonneg : 0 ≤ B
  mass : P → ℝ
  weight : ∀ r p, mass p = B * ord (put r p)
  law : C → Law X
  same : ∀ r p, law (put r p) = law (put (Fin.last t) p)

namespace Pairing

variable [Fintype X] (A : Pairing P C X t)

def last (p : P) : C := A.put (Fin.last t) p

lemma mass_nonneg (p : P) : 0 ≤ A.mass p := by
  rw [A.weight (Fin.last t)]
  exact mul_nonneg A.B_nonneg (A.nonneg _)

/-- A missing deletion position has score zero. -/
def placed (H : P → X → ℝ) (r : Fin (t + 1)) : C → X → ℝ :=
  Function.extend (A.put r) H (fun _ _ => 0)

lemma placed_put (H : P → X → ℝ) (r : Fin (t + 1)) (p : P) :
    A.placed H r (A.put r p) = H p :=
  (A.put r).injective.extend_apply ..

lemma placed_zero (H : P → X → ℝ) (r : Fin (t + 1)) {c : C} (hc : c ∉ Set.range (A.put r)) :
    A.placed H r c = fun _ => 0 :=
  Function.extend_apply' _ _ c hc

def combined (H : P → X → ℝ) (c : C) (x : X) : ℝ := ∑ r, A.placed H r c x

variable [Fintype P] [Fintype C]

lemma reindex (r : Fin (t + 1)) (g : C → ℝ) (hg : ∀ c ∉ Set.range (A.put r), g c = 0) :
    (∑ p, A.mass p * g (A.put r p)) = A.B * ∑ c, A.ord c * g c := by
  rw [mul_sum]
  refine Fintype.sum_of_injective (A.put r) (A.put r).injective _ _ ?_ ?_
  · intro c hc
    simp [hg c hc]
  · intro p
    rw [A.weight r, mul_assoc]

lemma restrict_le (r : Fin (t + 1)) (g : C → ℝ) (hg : ∀ c, 0 ≤ g c) :
    (∑ p, A.mass p * g (A.put r p)) ≤ A.B * ∑ c, A.ord c * g c := by
  classical
  simp_rw [A.weight r, mul_assoc]
  rw [← mul_sum, ← sum_image (f := fun c => A.ord c * g c) (A.put r).injective.injOn]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun c _ _ => mul_nonneg (A.nonneg c) (hg c)) A.B_nonneg

def error (F : C → X → ℝ) (r : Fin (t + 1)) : ℝ :=
  ∑ p, A.mass p * (A.law (A.last p)).second (fun x => F (A.last p) x - F (A.put r p) x)

/-- Equation (12), uniformly at each position. The common exterior
observable `D` need only agree on paired assignments. It may be set to
`F` off the small schedules for the loss hypothesis. -/
lemma comparison (F D : C → X → ℝ) {E : ℝ}
    (hD : ∀ r p, D (A.put r p) = D (A.last p))
    (hloss : ∑ c, A.ord c * (A.law c).second (fun x => F c x - D c x) ≤ E)
    (r : Fin (t + 1)) : A.error F r ≤ 4 * A.B * E := by
  let g := fun c => (A.law c).second (fun x => F c x - D c x)
  have bound : ∀ j, ∑ p, A.mass p * g (A.put j p) ≤ A.B * E := fun j =>
    (A.restrict_le j g (fun c => (A.law c).second_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hloss A.B_nonneg)
  calc
    A.error F r ≤ ∑ p, 2 * (A.mass p * g (A.last p) + A.mass p * g (A.put r p)) := by
      apply sum_le_sum
      intro p _
      rw [← mul_add, mul_left_comm 2]
      apply mul_le_mul_of_nonneg_left _ (A.mass_nonneg p)
      dsimp only [g]
      rw [A.same r, hD r]
      exact (A.law (A.last p)).second_sub_le _ _ _
    _ ≤ 4 * A.B * E := by
      rw [← mul_sum, sum_add_distrib]
      unfold last
      linarith [bound (Fin.last t), bound r]

def Q (H : P → X → ℝ) : ℝ :=
  ∑ p, A.mass p * (A.law (A.last p)).second (H p)

def Vnext (F : C → X → ℝ) : ℝ :=
  ∑ c, A.ord c * (A.law c).variance (F c)

def bracket (F : C → X → ℝ) (H : P → X → ℝ) (r : Fin (t + 1)) : ℝ :=
  ∑ p, A.mass p * (A.law (A.last p)).cov (F (A.put r p)) (H p)

omit [Fintype C] in
lemma comparison_cov (F : C → X → ℝ) (H : P → X → ℝ) (r : Fin (t + 1)) :
    (A.bracket F H (Fin.last t) - A.bracket F H r) ^ 2 ≤ A.error F r * A.Q H := by
  unfold bracket
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, ← Law.cov_sub]
  unfold error Q last
  apply weighted_cauchy A.mass_nonneg
    (fun p => (A.law _).second_nonneg _) (fun p => (A.law _).second_nonneg _)
  intro p
  exact (Law.cov_sq_le_second _ _ _).trans
    (mul_le_mul_of_nonneg_right (Law.variance_le _ _) (Law.second_nonneg _ _))

/-- Equation (16), before dividing by the number of insertion positions. -/
lemma common_child (F : C → X → ℝ) (H : P → X → ℝ) :
    ∑ r, A.bracket F H r =
      A.B * ∑ c, A.ord c * (A.law c).cov (F c) (A.combined H c) := by
  unfold combined
  simp only [Law.cov_sum, mul_sum]
  rw [sum_comm (s := (univ : Finset C))]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum]
  refine Eq.trans ?_ (A.reindex r (fun c => (A.law c).cov (F c) (A.placed H r c)) ?_)
  · unfold bracket last
    simp_rw [A.same r, A.placed_put]
  · intro c hc
    simp [A.placed_zero H r hc, Law.cov, Law.mean]

end Pairing

/-- Forest data on the ordinary children. At an eligible deletion position
the charge is one on surviving untested neighbours of its erased centre,
and zero elsewhere. Skipped or ineligible positions may use zero charges. -/
structure Forest (C X V T : Type*) (t : ℕ) where
  trees : C → X → Finset T
  nodes : C → X → T → Finset V
  flip : C → X → T → X
  charge : C → Fin (t + 1) → V → ℝ
  spare : C → Fin (t + 2) → V → ℝ
  nonneg : ∀ c r v, 0 ≤ charge c r v
  initial : ∀ c x u, u ∈ trees c x → ∀ v ∈ nodes c x u, 0 ≤ spare c 0 v
  gain : ∀ c x u, u ∈ trees c x → ∀ r v, v ∈ nodes c x u →
    charge c r v ≤ spare c r.succ v - spare c r.castSucc v

namespace Forest

variable (G : Forest C X V T t)

def k (c : C) (r : Fin (t + 1)) (x : X) (u : T) : ℝ :=
  ∑ v ∈ G.nodes c x u, G.charge c r v

def sigma (c : C) (x : X) (u : T) : ℝ :=
  ∑ v ∈ G.nodes c x u, G.spare c (Fin.last (t + 1)) v

lemma k_nonneg (c : C) (r : Fin (t + 1)) (x : X) (u : T) : 0 ≤ G.k c r x u :=
  sum_nonneg fun v _ => G.nonneg c r v

lemma sum_k_le (c : C) (x : X) (u : T) (hu : u ∈ G.trees c x) :
    ∑ r, G.k c r x u ≤ G.sigma c x u :=
  incidence _ _ _ (G.initial c x u hu) (G.gain c x u hu)

variable [Fintype X] (A : Pairing P C X t)

/-- The curvature input (4). -/
def Curvature : Prop :=
  ∀ c f, (A.law c).variance f ≤ (1 / 2 : ℝ) * (A.law c).mean fun x =>
    ∑ u ∈ G.trees c x, (f (G.flip c x u) - f x) ^ 2 / G.sigma c x u

/-- The child and its marked set of participating slots are unchanged
when the marked step is moved to another position. -/
structure Preserves : Prop where
  trees : ∀ r p x, G.trees (A.put r p) x = G.trees (A.last p) x
  flip : ∀ r p x u, u ∈ G.trees (A.last p) x →
    G.flip (A.put r p) x u = G.flip (A.last p) x u
  count : ∀ r p x u, u ∈ G.trees (A.last p) x →
    G.k (A.put r p) r x u = G.k (A.last p) (Fin.last t) x u

/-- Slot insensitivity, required only in the original last position. -/
def LocalScore (H : P → X → ℝ) : Prop :=
  ∀ p x u, u ∈ G.trees (A.last p) x → G.k (A.last p) (Fin.last t) x u = 0 →
    H p (G.flip (A.last p) x u) = H p x

lemma placed_local (H : P → X → ℝ) (hp : G.Preserves A) (hs : G.LocalScore A H)
    (c : C) (x : X) (u : T) (hu : u ∈ G.trees c x)
    (r : Fin (t + 1)) (hk : G.k c r x u = 0) :
    A.placed H r c (G.flip c x u) - A.placed H r c x = 0 := by
  by_cases h : c ∈ Set.range (A.put r)
  · obtain ⟨p, rfl⟩ := h
    rw [hp.trees] at hu
    rw [hp.count r p x u hu] at hk
    rw [A.placed_put, hp.flip r p x u hu, hs p x u hu hk, sub_self]
  · simp [A.placed_zero H r h]

def cost (H : P → X → ℝ) (r : Fin (t + 1)) (c : C) : ℝ :=
  (A.law c).mean fun x => ∑ u ∈ G.trees c x,
    (A.placed H r c (G.flip c x u) - A.placed H r c x) ^ 2 / G.k c r x u

lemma cost_put (H : P → X → ℝ) (hp : G.Preserves A) (r : Fin (t + 1)) (p : P) :
    G.cost A H r (A.put r p) = G.cost A H (Fin.last t) (A.last p) := by
  have hμ : A.law (A.put r p) = A.law (A.last p) := A.same r p
  have hl : A.placed H (Fin.last t) (A.last p) = H p := A.placed_put _ _ _
  unfold cost
  rw [hμ]
  congr 1
  funext x
  rw [hp.trees]
  refine sum_congr rfl fun u hu => ?_
  rw [A.placed_put, hl, hp.flip r p x u hu, hp.count r p x u hu]

lemma cost_nonneg (H : P → X → ℝ) (r : Fin (t + 1)) (c : C) : 0 ≤ G.cost A H r c :=
  sum_nonneg fun x _ => mul_nonneg ((A.law c).nonneg x)
    (sum_nonneg fun u _ => div_nonneg (sq_nonneg _) (G.k_nonneg c r x u))

lemma combined_variance (H : P → X → ℝ) (hp : G.Preserves A) (hs : G.LocalScore A H)
    (hc : G.Curvature A) (c : C) :
    (A.law c).variance (A.combined H c) ≤ (1 / 2 : ℝ) * ∑ r, G.cost A H r c := by
  refine (hc c _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold cost Law.mean
  rw [sum_comm (s := (univ : Finset (Fin (t + 1))))]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ ((A.law c).nonneg x)
  rw [sum_comm (s := (univ : Finset (Fin (t + 1))))]
  refine sum_le_sum fun u hu => ?_
  unfold Pairing.combined
  rw [← sum_sub_distrib]
  exact tree_cauchy (fun r => G.k_nonneg c r x u) (G.placed_local A H hp hs c x u hu)
    (G.sum_k_le c x u hu)

variable [Fintype P] [Fintype C]

/-- The marked average of the first quantity in (14). -/
def L (H : P → X → ℝ) : ℝ :=
  ∑ p, A.mass p * G.cost A H (Fin.last t) (A.last p)

lemma reverse_cost (H : P → X → ℝ) (hp : G.Preserves A) (r : Fin (t + 1)) :
    A.B * ∑ c, A.ord c * G.cost A H r c = G.L A H := by
  rw [← A.reindex r (G.cost A H r)]
  · unfold L
    simp_rw [G.cost_put A H hp r]
  · intro c hc
    simp [cost, A.placed_zero H r hc, Law.mean]

lemma averaged_variance (H : P → X → ℝ) (hp : G.Preserves A) (hs : G.LocalScore A H)
    (hc : G.Curvature A) :
    A.B * ∑ c, A.ord c * (A.law c).variance (A.combined H c) ≤
      (1 / 2 : ℝ) * (t + 1 : ℝ) * G.L A H := by
  calc
    _ ≤ A.B * ∑ c, A.ord c * ((1 / 2 : ℝ) * ∑ r, G.cost A H r c) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (G.combined_variance A H hp hs hc c) (A.nonneg c)) A.B_nonneg
    _ = (1 / 2 : ℝ) * ∑ r, A.B * ∑ c, A.ord c * G.cost A H r c := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
      ring
    _ = _ := by
      simp only [G.reverse_cost A H hp, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

lemma bracket_sum_sq (F : C → X → ℝ) (H : P → X → ℝ) (hp : G.Preserves A)
    (hs : G.LocalScore A H) (hc : G.Curvature A) :
    (∑ r, A.bracket F H r) ^ 2 ≤
      (A.B * A.Vnext F) * ((1 / 2 : ℝ) * (t + 1 : ℝ) * G.L A H) := by
  rw [A.common_child, mul_pow]
  have hV : 0 ≤ A.Vnext F := sum_nonneg fun c _ =>
    mul_nonneg (A.nonneg c) ((A.law c).variance_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.averaged_variance A H hp hs hc)
    (mul_nonneg A.B_nonneg hV))
  rw [mul_mul_mul_comm A.B (A.Vnext F), ← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact weighted_cauchy A.nonneg (fun c => (A.law c).variance_nonneg (F c))
    (fun c => (A.law c).variance_nonneg (A.combined H c))
    (fun c => (A.law c).cov_sq_le _ _)

private lemma abs_le_of_sum (z : Fin (t + 1) → ℝ) {K R : ℝ}
    (hs : (∑ r, z r) ^ 2 ≤ (t + 1 : ℝ) ^ 2 * K)
    (hd : ∀ r, (z (Fin.last t) - z r) ^ 2 ≤ R) :
    |z (Fin.last t)| ≤ √K + √R := by
  have ht : 0 < (t + 1 : ℝ) := by positivity
  have ha : |∑ r, z r| ≤ (t + 1 : ℝ) * √K := by
    rw [← Real.sqrt_sq ht.le, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact hs
  have hb : |∑ r, (z (Fin.last t) - z r)| ≤ (t + 1 : ℝ) * √R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ r, |z (Fin.last t) - z r| ≤ √R := by
      intro r
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact hd r
    simpa using sum_le_sum (s := univ) (fun r _ => h r)
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
  refine le_trans ?_ (add_le_add ha hb)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  simpa using abs_add_le (∑ r, z r) ((t + 1 : ℝ) * z (Fin.last t) - ∑ r, z r)

/-- The order-averaging inequality (15), with the exact schedule ratio
`A.B` and projection loss `E`. The variances are under the ordinary child
laws. The bracket on the left is over original marked histories. -/
theorem order_averaging (F D : C → X → ℝ) (H : P → X → ℝ) {E : ℝ}
    (hD : ∀ r p, D (A.put r p) = D (A.last p))
    (hloss : ∑ c, A.ord c * (A.law c).second (fun x => F c x - D c x) ≤ E)
    (hp : G.Preserves A) (hs : G.LocalScore A H) (hc : G.Curvature A) :
    |A.bracket F H (Fin.last t)| ≤
      √(A.B * A.Vnext F / (2 * (t + 1 : ℝ)) * G.L A H) + √(4 * A.B * E * A.Q H) := by
  apply abs_le_of_sum
  · refine (G.bracket_sum_sq A F H hp hs hc).trans_eq ?_
    have ht : 0 < (t + 1 : ℝ) := by positivity
    field_simp
  · intro r
    have hQ : 0 ≤ A.Q H := sum_nonneg fun p _ =>
      mul_nonneg (A.mass_nonneg _) ((A.law _).second_nonneg _)
    exact (A.comparison_cov F H r).trans
      (mul_le_mul_of_nonneg_right (A.comparison F D hD hloss r) hQ)

end Forest

end

end Endpoint.Insertion




