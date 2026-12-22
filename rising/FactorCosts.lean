import FactorSums

/-!
# Information charged to the two observations of each factor

At the hidden argument only the full-tuple observation is charged.
At any other argument the partial observation is also charged.
-/

open Finset
noncomputable section
namespace Rising.Factors.Data

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (D : Data E V)

def C := D.k*(2*D.k-1)
def lambda (p : E) := D.a p * D.wt p / D.W p
def pair (p : E) := D.a p ^ 2 / D.lambda p * D.sumW p
def charge (p e : E) := D.pair p + if e = p then 0 else D.lambda p * D.W p

variable {D}

theorem Valid.C_pos (h : D.Valid) : 0 < D.C :=
  mul_pos (by linarith [h.k2]) (by linarith [h.k2])

theorem Valid.lambda_pos (h : D.Valid) (p : E) : 0 < D.lambda p :=
  div_pos (mul_pos (h.ap _) (h.wt_pos _)) (h.W_positive _)

theorem Valid.lambda_cancel (h : D.Valid) (p : E) :
    D.lambda p * D.W p = D.a p * D.wt p :=
  div_mul_cancel₀ _ (h.W_positive p).ne'

theorem Valid.lambda_bounds (h : D.Valid) {p : E} (hp : D.high p) (hr : ¬D.kept p) :
    D.a p / (D.k - 1) ≤ D.lambda p ∧ D.lambda p ≤ 2 := by
  constructor
  · rw [lambda,div_le_div_iff₀ (by linarith [h.k2]) (h.W_positive p)]
    linarith only [mul_le_mul_of_nonneg_left (h.W_order hp) (h.ap p).le]
  · rw [lambda,div_le_iff₀ (h.W_positive p), h.arrive]
    have hac := pow_le_one₀ (h.ap p).le (h.alt p).le (n := 2)
    linarith only [h.residual hr, h.W_ge p,
      mul_le_mul_of_nonneg_right hac (h.Y_nonneg p)]

theorem Valid.pair_form (h : D.Valid) (p : E) :
    D.pair p = D.a p * D.W p * D.sumW p / D.wt p := by
  have h₁ := h.ap p
  have h₂ := h.wt_pos p
  have h₃ := h.W_positive p
  unfold pair lambda
  field_simp

theorem Valid.pair_cost (h : D.Valid) {p e : E} (hr : ¬D.kept p) (hp : D.high p)
    (hm : e ∈ D.ports p) :
    D.pair p ≤ 2*D.k*(D.k-1)*D.a e * D.Y e := by
  have hwp : D.sumW p ≤ D.k * D.wt p := by
    rw [h.sumW_eq]
    linarith only [h.W_order hp]
  have h₁ : 0 ≤ D.k := by linarith [h.k2]
  have h₂ : 0 ≤ D.k-1 := by linarith [h.k2]
  have h₃ := h.ap p
  rw [h.pair_form, h.equal p e hm]
  calc
    D.a p * D.W p * D.sumW p / D.wt p ≤ D.k * D.a p * D.W p := by
      rw [div_le_iff₀ (h.wt_pos p)]
      linarith only [mul_le_mul_of_nonneg_left hwp (mul_nonneg h₃.le (h.W_positive p).le)]
    _ ≤ D.k * D.a p * (2*(D.k-1)*D.Y e) :=
      mul_le_mul_of_nonneg_left ((h.W_bound hr).trans <|
        mul_le_mul_of_nonneg_left (h.Y_order hp hm) (by positivity)) (by positivity)
    _ = _ := by ring

theorem Valid.charge_bound (h : D.Valid) {p e : E} (hr : ¬D.kept p)
    (hp : D.high p) (hm : e ∈ D.ports p) :
    D.charge p e ≤ D.C * (D.a e * D.Y e) := by
  have h₁ : 0 ≤ D.k := by linarith [h.k2]
  have h₂ := h.ap e
  have h₃ := h.pair_cost hr hp hm
  unfold charge C
  split
  · linarith only [h₃, mul_nonneg (mul_nonneg h₁ h₂.le) (h.Y_nonneg e)]
  next hne =>
    have hu := (h.wt_bound hp).trans <| mul_le_mul_of_nonneg_left
      (h.other (mem_erase.mpr ⟨Ne.symm hne,h.flip hm⟩)) h₁
    rw [h.lambda_cancel, ← h.equal p e hm]
    linarith only [h₃,mul_le_mul_of_nonneg_left hu h₂.le]

/-- Choose the hidden port once for each residual factor. -/
structure Plan (D : Data E V) (head : E → E) : Prop where
  port : ∀ e, head e ∈ D.ports e
  common : ∀ e, ∀ f ∈ D.ports e, head f = head e
  highest : ∀ e, D.high (head e)

theorem Valid.plan (h : D.Valid) : ∃ head, Plan D head := by
  classical
  let sets := {S : Finset E // S.Nonempty}
  have hex (S : sets) : ∃ e ∈ S.val, ∀ f ∈ S.val, D.wt f ≤ D.wt e :=
    exists_max_image S.val D.wt S.property
  choose top htop using hex
  let index : E → sets := fun i => ⟨D.ports i, i, h.mem i⟩
  refine ⟨top ∘ index, fun i => (htop (index i)).1, ?_, ?_⟩
  · intro e f hf
    exact congrArg top (show index f = index e by exact Subtype.ext (h.same e f hf))
  · intro e f hf
    have hm : top (index e) ∈ D.ports e := (htop (index e)).1
    apply (htop (index e)).2 f
    change f ∈ D.ports e
    rw [← h.same e _ hm]
    exact hf

end Rising.Factors.Data
end
