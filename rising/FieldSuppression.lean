import FieldPath

/-!
# Projecting a positive model onto the two distinguished colors

No topology is needed for the estimate. Edges are enumerated with a
chosen ordering of their endpoints. The upper bound uses the maximum
local multiplicative distortion and the degree bound.
-/

open Finset
noncomputable section
namespace Rising.Amplifier

variable {r d : ℕ} {u R : ℝ} {E V : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def eraseColor : Color r → Bool := Sum.elim id (fun _ => false)
def liftBool (b : Bool) : Color r := .inl b

def coeff (u : ℝ) (b : Bool) (c : Color r) : ℝ :=
  if eraseColor c = b then field u c else 0

theorem coeff_mass (r : ℕ) (hu : 0 ≤ u) (b : Bool) :
    (∑ c : Color r, coeff u b c) ≤ 1 + r*u := by
  cases b <;> simp [Color,Fintype.sum_sum_type,coeff,eraseColor,field]
  all_goals positivity

theorem coeff_nn (hu : 0 ≤ u) (b : Bool) (c : Color r) : 0 ≤ coeff u b c := by
  unfold coeff
  split
  · cases c <;> simp [field,hu]
  · exact le_rfl

theorem fibre_sum (g : (V → Bool) → ℝ) (hg : ∀ y, 0 ≤ g y) (hu : 0 ≤ u) :
    (∑ x : V → Color r, g (eraseColor ∘ x) * ∏ v, field u (x v)) ≤
      (∑ y, g y)*(1+r*u)^Fintype.card V := by
  classical
  calc
    _ ≤ ∑ x : V → Color r, ∑ y, g y * ∏ v, coeff u (y v) (x v) := by
      refine sum_le_sum fun x _ => ?_
      have h₁ := single_le_sum (s := univ)
        (f := fun y : V → Bool => g y * ∏ v, coeff u (y v) (x v))
        (fun y _ => mul_nonneg (hg y) (prod_nonneg fun v _ => coeff_nn hu _ _))
        (mem_univ (eraseColor ∘ x))
      simpa [coeff] using h₁
    _ = ∑ y, g y * ∏ v, ∑ c : Color r, coeff u (y v) c := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [Fintype.prod_sum, mul_sum]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hg y)
      simpa using (prod_le_prod (s := (univ : Finset V))
        (f := fun v => ∑ c : Color r, coeff u (y v) c) (g := fun _ => 1+(r:ℝ)*u)
        (fun _ _ => sum_nonneg fun _ _ => coeff_nn hu _ _) (fun v _ => coeff_mass r hu (y v)))

def factorWeight (a b : E → V) (W : Color r → Color r → ℝ) (x : V → Color r) :=
  ∏ e, W (x (a e)) (x (b e))

def incidence (a b : E → V) (v : V) :=
  univ.filter fun e => v ∈ ({a e,b e} : Finset V)

theorem regroup (a b : E → V) (f : V → ℝ) :
    (∏ e, ∏ v ∈ ({a e,b e} : Finset V), f v) =
      ∏ v, (f v)^(incidence a b v).card := by
  classical
  have h (e : E) : ∏ v ∈ ({a e,b e} : Finset V), f v =
      ∏ v, if v ∈ ({a e,b e} : Finset V) then f v else 1 := by
    rw [← prod_filter]
    have hset : univ.filter (fun v => v ∈ ({a e,b e} : Finset V)) = ({a e,b e} : Finset V) := by
      ext v; simp
    rw [hset]
  simp_rw [h]
  rw [prod_comm]
  exact prod_congr rfl fun v _ => by rw [← prod_filter,prod_const]; rfl

theorem toll_one (hR : 1 ≤ R) (i : Color r) : 1 ≤ field R i := by
  cases i <;> simp [field,hR]

omit [Fintype V] in
theorem edge_cost (hR : 1 ≤ R) (W : Color r → Color r → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (hW : ∀ i j k l, W i j ≤ W k l * R) (x : V → Color r) (i j : V) :
    W (x i) (x j) ≤ W (liftBool (eraseColor (x i))) (liftBool (eraseColor (x j))) *
      ∏ v ∈ ({i,j} : Finset V), field R (x v) := by
  have hlarge (v : V) (hv : v ∈ ({i,j} : Finset V)) (hb : field R (x v) = R) :
      R ≤ ∏ w ∈ ({i,j} : Finset V), field R (x w) := by
    rw [← mul_prod_erase _ _ hv, hb]
    exact le_mul_of_one_le_right (le_trans zero_le_one hR)
      (one_le_prod fun w _ => toll_one hR _)
  by_cases hi : field R (x i) = R
  · exact (hW _ _ _ _).trans <| mul_le_mul_of_nonneg_left (hlarge i (by simp) hi) (hw _ _)
  by_cases hj : field R (x j) = R
  · exact (hW _ _ _ _).trans <| mul_le_mul_of_nonneg_left (hlarge j (by simp) hj) (hw _ _)
  have e (v : V) (hv : field R (x v) ≠ R) : liftBool (eraseColor (x v)) = x v := by
    cases h : x v with
    | inl b => rfl
    | inr k => simp [h,field] at hv
  rw [e i hi,e j hj]
  exact le_mul_of_one_le_right (hw _ _) (one_le_prod fun v _ => toll_one hR _)

theorem cost_product (hR : 1 ≤ R) (W : Color r → Color r → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hW : ∀ i j k l, W i j ≤ W k l * R)
    (a b : E → V) (x : V → Color r) :
    factorWeight a b W x ≤ factorWeight a b W (liftBool ∘ eraseColor ∘ x) *
      ∏ v, (field R (x v))^(incidence a b v).card := by
  rw [← regroup a b (fun v => field R (x v))]
  unfold factorWeight
  rw [← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => hw _ _) fun e _ => edge_cost hR W hw hW x (a e) (b e)

def endpointWeight (a b : E → V) (W : Color r → Color r → ℝ) (u : ℝ) (x : V → Color r) :=
  factorWeight a b W x * ∏ v, field u (x v)

theorem suppression (a b : E → V) (W : Color r → Color r → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hW : ∀ i j k l, W i j ≤ W k l * R)
    (hR : 1 ≤ R) (hu : 0 < u) (hd : ∀ v, (incidence a b v).card ≤ d) :
    let Z := ∑ y : V → Bool, factorWeight a b W (liftBool ∘ y)
    Z ≤ (∑ x, endpointWeight a b W u x) ∧
    (∑ x, endpointWeight a b W u x) ≤ Z * (1 + r*(u*R^d))^Fintype.card V := by
  classical
  have hg (x : V → Color r) : 0 ≤ factorWeight a b W x := prod_nonneg fun _ _ => hw _ _
  have hp (x : V → Color r) : 0 ≤ ∏ v, field u (x v) :=
    prod_nonneg fun _ _ => (field_pos hu _).le
  let j : (V → Bool) → (V → Color r) := fun y => liftBool ∘ y
  have hj : Function.Injective j := fun y z h => funext fun v =>
    Sum.inl.inj (show Sum.inl (y v) = (Sum.inl (z v) : Color r) from congrFun h v)
  constructor
  · have hsub : univ.image j ⊆ (univ : Finset (V → Color r)) := subset_univ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (f := endpointWeight a b W u) (fun x _ _ => mul_nonneg (hg x) (hp x)))
    rw [sum_image hj.injOn]
    exact sum_le_sum fun y _ => by simp [endpointWeight,j,liftBool,field]
  · apply le_trans _ (fibre_sum (r := r) (fun y => factorWeight a b W (liftBool ∘ y))
      (fun _ => hg _) (show 0 ≤ u*R^d by
        exact mul_nonneg hu.le (pow_nonneg (zero_le_one.trans hR) _)))
    refine sum_le_sum fun x _ => ?_
    refine (mul_le_mul_of_nonneg_right (cost_product hR W hw hW a b x) (hp x)).trans ?_
    rw [mul_assoc,← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod ?_ ?_) (hg _)
    · exact fun v _ => mul_nonneg (pow_nonneg (zero_le_one.trans (toll_one hR _)) _)
        (field_pos hu _).le
    · intro v _
      cases x v with
      | inl i => simp [field]
      | inr i =>
        simp only [field, Sum.elim_inr]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (hd v)) hu.le

end Rising.Amplifier
end
