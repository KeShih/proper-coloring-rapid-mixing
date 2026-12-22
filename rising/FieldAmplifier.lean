import Mathlib

/-!
# A fixed field and trees of depth at most two

There are two distinguished colors and r additional colors. The field
gives each distinguished color weight one and each other color weight η.
The edge weight is 1-p on the diagonal and one elsewhere. A single leaf
multiplies the ratio of activities by phi. A star can reverse its sign
relative to one. Independent copies then make the ratio arbitrarily small.
-/

open Finset
noncomputable section
namespace Rising.Amplifier

abbrev Color (r : ℕ) := Bool ⊕ Fin r

variable {r : ℕ} {p u η ε : ℝ}

def field (u : ℝ) : Color r → ℝ := Sum.elim (fun _ => 1) (fun _ => u)
def edge (p : ℝ) (i j : Color r) := 1 - if j = i then p else 0
def base (r : ℕ) (p u : ℝ) := 2 + r*u - p
def phi (r : ℕ) (p u : ℝ) := (2 + r*u - p*u) / base r p u
def msg (p u : ℝ) (i : Color r) := ∑ j, edge p i j * field u j
def branch (p η : ℝ) (t : ℕ) (i : Color r) :=
  ∑ j, edge p i j * (field η j * (msg p η j)^t)
def root (p η : ℝ) (t s : ℕ) (i : Color r) := field η i * (branch p η t i)^s

theorem field_mass (r : ℕ) (u : ℝ) : ∑ j : Color r, field u j = 2 + r*u := by
  simp [Color,field,Fintype.sum_sum_type]

theorem message (p u : ℝ) (i : Color r) :
    msg p u i = 2 + r*u - p*field u i := by
  unfold msg edge
  simp_rw [sub_mul, one_mul]
  rw [sum_sub_distrib,field_mass]
  simp

theorem base_pos (r : ℕ) (hp : p ≤ 1) (hu : 0 < u) : 0 < base r p u := by
  unfold base
  linarith [show 0 ≤ (r : ℝ)*u by positivity]

theorem phi_pos (hr : 1 ≤ r) (hp : p ≤ 1) (hu : 0 < u) : 0 < phi r p u := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply div_pos _ (base_pos _ hp hu)
  linarith only [mul_le_mul_of_nonneg_right (hp.trans hr') hu.le]

theorem phi_lt (r : ℕ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 1 < u) : phi r p u < 1 := by
  rw [phi,div_lt_one (base_pos _ hp1 (by linarith))]
  unfold base
  linarith only [mul_lt_mul_of_pos_left hu hp]

theorem phi_gt (r : ℕ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 < u) (hu1 : u < 1) :
    1 < phi r p u := by
  rw [phi,one_lt_div (base_pos _ hp1 hu)]
  unfold base
  linarith only [mul_lt_mul_of_pos_left hu1 hp]

theorem star (hp : p ≤ 1) (hu : 0 < u) (η : ℝ) (n : ℕ) (i : Color r) :
    field η i * (msg p u i)^n =
      (base r p u)^n * field (η * (phi r p u)^n) i := by
  rw [message]
  cases i with
  | inl b => simp [field,base]
  | inr a =>
    simp only [field,Sum.elim_inr]
    rw [phi, div_pow]
    have hb := base_pos r hp hu
    field_simp

theorem tree_weight (hp : p ≤ 1) (hη : 0 < η) (t s : ℕ) (i : Color r)
    (hu : 0 < η * (phi r p η)^t) :
    let v := η * (phi r p η)^t
    root p η t s i =
      ((base r p η)^t * base r p v)^s * field (η * (phi r p v)^s) i := by
  let v := η * (phi r p η)^t
  have hmsg : branch p η t i = (base r p η)^t * msg p v i := by
    unfold branch
    rw [show msg p v i = ∑ j, edge p i j * field v j from rfl, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [star hp hη]
    unfold v
    ring
  change field η i * (branch p η t i)^s =
    ((base r p η)^t * base r p v)^s * field (η * (phi r p v)^s) i
  rw [hmsg,mul_pow,mul_pow,mul_assoc,← star hp hu]
  ring

/-- The choices depend on the desired accuracy, not on the size of the graph. -/
theorem tree_amplifies (hr : 1 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    (hη : 0 < η) (hne : η ≠ 1) (hε : 0 < ε) :
    ∃ (t s : ℕ) (c b : ℝ), 0 < c ∧ 0 < b ∧ b < ε ∧
      ∀ i : Color r, root p η t s i = c * field b i := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 1 < η * (phi r p η)^t := by
    rcases hne.lt_or_gt with hs|hl
    · obtain ⟨t,h⟩ := pow_unbounded_of_one_lt (1/η) (phi_gt r hp hp1 hη hs)
      exact ⟨t,by rw [mul_comm]; exact (div_lt_iff₀ hη).mp h⟩
    · exact ⟨0,by simpa using hl⟩
  let v := η * (phi r p η)^t
  have hv : 0 < v := lt_trans zero_lt_one ht
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one (div_pos hε hη) (phi_lt r hp hp1 ht)
  refine ⟨t,s,((base r p η)^t * base r p v)^s,η * (phi r p v)^s,?_,?_,?_,?_⟩
  · exact pow_pos (mul_pos (pow_pos (base_pos _ hp1 hη) _) (base_pos _ hp1 hv)) _
  · exact mul_pos hη (pow_pos (phi_pos hr hp1 hv) _)
  · rw [mul_comm]
    exact (lt_div_iff₀ hη).mp hs
  · exact fun i => tree_weight hp1 hη t s i hv

end Rising.Amplifier
end

