import ColoringFiveQuarters.Defs

/-! # Original-space congestion and terminal variance

Finite comparison underlying (64). A route includes all random choices,
so several routes may represent the same residual edge. Paths of length
at most `n` can be padded by repeating their final state.
-/

namespace Endpoint.Routing

open Finset ColoringFiveQuarters

noncomputable section

variable {X U B P D : Type*} {n : ℕ}

/-- Total weight arriving at a specified state. -/
def load [Fintype P] [DecidableEq X] (w : P → ℝ) (p : P → X) (x : X) : ℝ :=
  ∑ i, if p i = x then w i else 0

lemma charge [Fintype P] [Fintype X] [DecidableEq X] {w : P → ℝ} {p : P → X}
    {μ : X → ℝ} {K : ℝ} (h : ∀ x, load w p x ≤ K * μ x)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, w i * f (p i) ≤ K * ∑ x, μ x * f x := by
  calc
    _ = ∑ x, load w p x * f x := by
      simp only [load, sum_mul]
      rw [sum_comm]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h x) (hf x)

def departure [Fintype B] (f : X → ℝ) (mean : B → X → ℝ) (x : X) : ℝ :=
  ∑ b, (f x - mean b x) ^ 2

lemma departure_nonneg [Fintype B] (f : X → ℝ) (mean : B → X → ℝ) (x : X) :
    0 ≤ departure f mean x := sum_nonneg fun _ _ => sq_nonneg _

lemma one_move [Fintype B] (f : X → ℝ) (mean : B → X → ℝ) (x y : X)
    (b : B) (h : mean b x = mean b y) :
    (f x - f y) ^ 2 ≤ 2 * (departure f mean x + departure f mean y) := by
  have hp (z : X) : (f z - mean b z) ^ 2 ≤ departure f mean z :=
    single_le_sum (f := fun j => (f z - mean j z) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ b)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hp x) (hp y)) (by norm_num))
  rw [h]
  nlinarith [sq_nonneg (f x + f y - 2 * mean b y)]

lemma along_path [Fintype B] (f : X → ℝ) (mean : B → X → ℝ) (y : Fin (n + 1) → X)
    (step : Fin n → B) (h : ∀ r, mean (step r) (y r.castSucc) = mean (step r) (y r.succ)) :
    (f (y 0) - f (y (Fin.last n))) ^ 2 ≤ 4 * (n : ℝ) * ∑ r, departure f mean (y r) := by
  let d := fun r : Fin n => f (y r.castSucc) - f (y r.succ)
  have ht : f (y 0) - f (y (Fin.last n)) = ∑ r, d r := by
    unfold d
    rw [sum_sub_distrib]
    linarith [Fin.sum_univ_castSucc (fun r => f (y r)), Fin.sum_univ_succ (fun r => f (y r))]
  have hc : (∑ r, d r) ^ 2 ≤ (n : ℝ) * ∑ r, d r ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) d
  have he : ∑ r, d r ^ 2 ≤ 4 * ∑ r, departure f mean (y r) := by
    refine (sum_le_sum fun r _ => one_move f mean _ _ (step r) (h r)).trans ?_
    rw [← mul_sum, sum_add_distrib]
    linarith [Fin.sum_univ_castSucc (fun r => departure f mean (y r)),
      Fin.sum_univ_succ (fun r => departure f mean (y r)),
      departure_nonneg f mean (y 0), departure_nonneg f mean (y (Fin.last n))]
  rw [ht]
  exact hc.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans_eq (by ring))

/-- `U` indexes joint pairs (history, original colouring), and `X` is
the original space. `F` is the terminal projection pulled back to `U`. -/
structure Lift (X U : Type*) where
  base : U → X
  F : U → ℝ
  joint : U → ℝ
  nonneg : ∀ u, 0 ≤ joint u

def loss [Fintype U] (L : Lift X U) (f : X → ℝ) : ℝ :=
  ∑ u, L.joint u * (f (L.base u) - L.F u) ^ 2

structure Paths (X U B P : Type*) (n : ℕ) (L : Lift X U) (mean : B → X → ℝ) where
  weight : P → ℝ
  nonneg : ∀ p, 0 ≤ weight p
  src : P → U
  dst : P → U
  path : P → Fin (n + 1) → X
  start : ∀ p, path p 0 = L.base (src p)
  stop : ∀ p, path p (Fin.last n) = L.base (dst p)
  step : P → Fin n → B
  move : ∀ p r, mean (step p r) (path p r.castSucc) = mean (step p r) (path p r.succ)

namespace Paths

variable {L : Lift X U} {mean : B → X → ℝ} (R : Paths X U B P n L mean)
  [Fintype P] [Fintype B] [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]

def visits : X → ℝ :=
  load (fun z : P × Fin (n + 1) => R.weight z.1) (fun z => R.path z.1 z.2)

def energy : ℝ :=
  ∑ p, R.weight p * (L.F (R.src p) - L.F (R.dst p)) ^ 2

/-- Congestion on displayed original states controls the interior
of each route. The remaining two terms use the actual endpoint lifts. -/
theorem good (f μ : X → ℝ) {M K : ℝ}
    (hv : ∀ x, R.visits x ≤ M * μ x)
    (hs : ∀ u, load R.weight R.src u ≤ K * L.joint u)
    (ht : ∀ u, load R.weight R.dst u ≤ K * L.joint u) :
    R.energy ≤ 12 * (n : ℝ) * M * (∑ x, μ x * departure f mean x) + 6 * K * loss L f := by
  let e := fun u => (f (L.base u) - L.F u) ^ 2
  have h1 := charge hs e (fun _ => sq_nonneg _)
  have h2 := charge ht e (fun _ => sq_nonneg _)
  change _ ≤ K * loss L f at h1 h2
  have h3 := charge hv (departure f mean) (departure_nonneg _ _)
  rw [Fintype.sum_prod_type] at h3
  simp only [← mul_sum] at h3
  calc
    R.energy ≤ ∑ p, R.weight p * (3 * (e (R.src p) + e (R.dst p) +
        4 * (n : ℝ) * ∑ r, departure f mean (R.path p r))) := by
      refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (R.nonneg p)
      have h := along_path f mean (R.path p) (R.step p) (R.move p)
      rw [R.start, R.stop] at h
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (add_le_add_right h (e (R.src p) + e (R.dst p))) (by norm_num : (0 : ℝ) ≤ 3))
      let a := L.F (R.src p) - f (L.base (R.src p))
      let b := f (L.base (R.dst p)) - L.F (R.dst p)
      let c := f (L.base (R.src p)) - f (L.base (R.dst p))
      unfold e
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    _ ≤ _ := by
      simp only [mul_left_comm (R.weight _) 3, mul_add,
        mul_left_comm (R.weight _) (4 * (n : ℝ)), ← mul_sum, sum_add_distrib]
      linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)]

end Paths

/-- Bad lift masses already include the weight of the discarded edge.
Each endpoint must have at least half its lift mass bad. -/
structure Discard (X U D : Type*) [Fintype U] (L : Lift X U) where
  weight : D → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  endpoint : D → Bool → ℝ
  bad : D → Bool → U → ℝ
  positive : ∀ j b u, 0 ≤ bad j b u
  support : ∀ j b u, bad j b u ≠ 0 → L.F u = endpoint j b
  half : ∀ j b, weight j ≤ 2 * ∑ u, bad j b u

namespace Discard

variable [Fintype U] {L : Lift X U} (A : Discard X U D L)

/-- Equation (66), charged only on the bad lifts. -/
lemma half_mass (f : X → ℝ) (j : D) (b : Bool) :
    A.weight j * A.endpoint j b ^ 2 ≤
      4 * ∑ u, A.bad j b u * (f (L.base u) ^ 2 + (f (L.base u) - L.F u) ^ 2) := by
  refine (mul_le_mul_of_nonneg_right (A.half j b) (sq_nonneg _)).trans ?_
  rw [mul_assoc, sum_mul, mul_sum, mul_sum]
  apply sum_le_sum
  intro u _
  by_cases h : A.bad j b u = 0
  · simp [h]
  rw [← A.support j b u h, mul_left_comm 2, mul_left_comm 4]
  apply mul_le_mul_of_nonneg_left _ (A.positive j b u)
  nlinarith [sq_nonneg (2 * f (L.base u) - L.F u)]

variable [Fintype D]

def mass (u : U) : ℝ := ∑ j, (A.bad j false u + A.bad j true u)

def energy : ℝ := ∑ j, A.weight j * (A.endpoint j false - A.endpoint j true) ^ 2

lemma bad_cost (f : X → ℝ) {J ε : ℝ}
    (hm : ∀ u, A.mass u ≤ J * L.joint u)
    (he : ∑ u, A.mass u * f (L.base u) ^ 2 ≤ ε) :
    A.energy ≤ 8 * ε + 8 * J * loss L f := by
  let q := fun u => f (L.base u) ^ 2 + (f (L.base u) - L.F u) ^ 2
  calc
    _ ≤ ∑ j, 8 * ∑ u, (A.bad j false u + A.bad j true u) * q u := by
      apply sum_le_sum
      intro j _
      have hs : (A.endpoint j false - A.endpoint j true) ^ 2 ≤
          2 * (A.endpoint j false ^ 2 + A.endpoint j true ^ 2) := by
        nlinarith [sq_nonneg (A.endpoint j false + A.endpoint j true)]
      refine (mul_le_mul_of_nonneg_left hs (A.nonneg j)).trans ?_
      simp only [add_mul, sum_add_distrib, q]
      linarith [A.half_mass f j false, A.half_mass f j true]
    _ = 8 * ∑ u, A.mass u * q u := by
      rw [← mul_sum, sum_comm]
      simp only [mass, sum_mul]
    _ ≤ _ := by
      have h : ∑ u, A.mass u * (f (L.base u) - L.F u) ^ 2 ≤ J * loss L f := by
        unfold loss
        rw [mul_sum]
        exact sum_le_sum fun u _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hm u) (sq_nonneg _)
      simp only [q, mul_add, sum_add_distrib]
      linarith

end Discard

section Comparison

variable [Fintype U] [Fintype X] [Fintype P] [Fintype D] [Fintype B]
    [DecidableEq U] [DecidableEq X]
    {L : Lift X U} {mean : B → X → ℝ}
    (R : Paths X U B P n L mean) (A : Discard X U D L)

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype X] [Fintype B] [DecidableEq U] [DecidableEq X] in
/-- Each residual edge is covered by routed and discarded mass. This
permits choosing either orientation separately for each routed lift. -/
lemma cover (w δ : E → ℝ) (g : P → E) (b : D → E)
    (hw : ∀ e, w e ≤ load R.weight g e + load A.weight b e)
    (hg : ∀ p, δ (g p) ^ 2 = (L.F (R.src p) - L.F (R.dst p)) ^ 2)
    (hb : ∀ j, δ (b j) ^ 2 = (A.endpoint j false - A.endpoint j true) ^ 2) :
    ∑ e, w e * δ e ^ 2 ≤ R.energy + A.energy := by
  calc
    _ ≤ ∑ e, (load R.weight g e + load A.weight b e) * δ e ^ 2 :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hw e) (sq_nonneg _)
    _ = _ := by
      simp only [add_mul, sum_add_distrib]
      congr 1
      · simp only [load, sum_mul]
        rw [sum_comm]
        simp [Paths.energy, hg]
      · simp only [load, sum_mul]
        rw [sum_comm]
        simp [Discard.energy, hb]

/-- Equation (64). `target` is the terminal variance on the observed
family, `w` includes all factors of the forest bound (4), and `phys`
is the original singleton heat-bath energy in the block estimate (47).
The term `8 * ε` is independent of path length and congestion. -/
theorem terminal_comparison (f μ : X → ℝ) (w δ : E → ℝ) (g : P → E) (b : D → E)
    {target phys M K J H ε : ℝ}
    (hcurv : target ≤ ∑ e, w e * δ e ^ 2)
    (hw : ∀ e, w e ≤ load R.weight g e + load A.weight b e)
    (hg : ∀ p, δ (g p) ^ 2 = (L.F (R.src p) - L.F (R.dst p)) ^ 2)
    (hb : ∀ j, δ (b j) ^ 2 = (A.endpoint j false - A.endpoint j true) ^ 2)
    (hM : 0 ≤ M) (hv : ∀ x, R.visits x ≤ M * μ x)
    (hs : ∀ u, load R.weight R.src u ≤ K * L.joint u)
    (ht : ∀ u, load R.weight R.dst u ≤ K * L.joint u)
    (hm : ∀ u, A.mass u ≤ J * L.joint u)
    (he : ∑ u, A.mass u * f (L.base u) ^ 2 ≤ ε)
    (hblock : ∑ x, μ x * departure f mean x ≤ H * phys) :
    target ≤ 12 * (n : ℝ) * M * H * phys + (6 * K + 8 * J) * loss L f + 8 * ε := by
  refine hcurv.trans ((cover R A w δ g b hw hg hb).trans ?_)
  have hi := mul_le_mul_of_nonneg_left hblock (show 0 ≤ 12 * (n : ℝ) * M by positivity)
  linarith [R.good f μ hv hs ht, A.bad_cost f hm he]

end Comparison

section Physical

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- With only singleton moves, the block estimate is exact and costs
no extra factor. -/
theorem singleton_departure (f : (V → C) → ℝ) :
    finE (Ω G L) (departure f (fun v => Pv G L v f)) =
      finInner (Ω G L) f (Lop G L f) := by
  rw [finInner_Lop_eq_sum_normSq]
  unfold finNormSq finInner finE departure Qv
  rw [sum_comm, sum_div]
  simp only [sq]

variable {E T Y : Type*} [Fintype U] [Fintype P] [Fintype D] [Fintype B]
    [Fintype E] [Fintype T] [DecidableEq U] [DecidableEq E] [DecidableEq T]

/-- Terminal comparison on the actual proper colourings. `T` indexes
observed histories and `Y` the possible residual assignments. The edge
weights include the probability of the corresponding history. -/
theorem comparison64 (f : (V → C) → ℝ)
    (p : T → ℝ) (S : T → Finset Y) (F : T → Y → ℝ)
    (Λ : Lift ↥(Ω G L) U) (mean : B → ↥(Ω G L) → ℝ)
    (R : Paths ↥(Ω G L) U B P n Λ mean) (A : Discard ↥(Ω G L) U D Λ)
    (hist : E → T) (w δ : E → ℝ) (g : P → E) (b : D → E)
    {M K J H ε C₀ : ℝ}
    (hcurv : ∀ t, p t * finVar (S t) (F t) ≤ ∑ e with hist e = t, w e * δ e ^ 2)
    (hw : ∀ e, w e ≤ load R.weight g e + load A.weight b e)
    (hg : ∀ r, δ (g r) ^ 2 = (Λ.F (R.src r) - Λ.F (R.dst r)) ^ 2)
    (hb : ∀ j, δ (b j) ^ 2 = (A.endpoint j false - A.endpoint j true) ^ 2)
    (hM : 0 ≤ M) (hv : ∀ x, R.visits x ≤ M * (1 / (Ω G L).card))
    (hs : ∀ u, load R.weight R.src u ≤ K * Λ.joint u)
    (ht : ∀ u, load R.weight R.dst u ≤ K * Λ.joint u)
    (hm : ∀ u, A.mass u ≤ J * Λ.joint u)
    (he : ∑ u, A.mass u * f (Λ.base u) ^ 2 ≤ ε)
    (hblock : ∑ x : ↥(Ω G L), (1 / ((Ω G L).card : ℝ)) *
        departure (fun y : ↥(Ω G L) => f y) mean x ≤ H * finInner (Ω G L) f (Lop G L f))
    (hc : 12 * (n : ℝ) * M * H ≤ C₀) (hk : 6 * K + 8 * J ≤ C₀) :
    ∑ t, p t * finVar (S t) (F t) ≤ C₀ *
      (finInner (Ω G L) f (Lop G L f) + loss Λ (fun x => f x)) + 8 * ε := by
  have h : ∑ t, p t * finVar (S t) (F t) ≤ ∑ e, w e * δ e ^ 2 := by
    refine (sum_le_sum fun t _ => hcurv t).trans_eq ?_
    exact sum_fiberwise_of_maps_to (fun e _ => mem_univ (hist e)) _
  refine (terminal_comparison R A (fun x => f x) (fun _ => 1 / (Ω G L).card)
    w δ g b h hw hg hb hM hv hs ht hm he hblock).trans ?_
  have hd : 0 ≤ finInner (Ω G L) f (Lop G L f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  have hl : 0 ≤ loss Λ (fun x => f x) :=
    sum_nonneg fun u _ => mul_nonneg (Λ.nonneg u) (sq_nonneg _)
  rw [mul_add C₀]
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right hc hd)
    (mul_le_mul_of_nonneg_right hk hl)) _

end Physical

end

end Endpoint.Routing


