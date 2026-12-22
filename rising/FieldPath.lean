import FieldAmplifier

/-!
# A subdivided edge

The transfer uses n internal vertices, so there are n+1 edges. For a
positive internal bias it is positive even at zero temperature once there
is a third color and at least one internal vertex.
-/

open Finset
noncomputable section
namespace Rising.Amplifier

variable {r : ℕ} {p u : ℝ}

def transfer (p u : ℝ) : ℕ → Color r → Color r → ℝ
  | 0, i, j => edge p i j
  | n+1, i, j => ∑ b, edge p i b * field u b * transfer p u n b j

theorem field_pos (hu : 0 < u) (i : Color r) : 0 < field u i := by
  cases i <;> simp [field,hu]

theorem edge_nn (hp : p ≤ 1) (i j : Color r) : 0 ≤ edge p i j := by
  unfold edge
  split <;> linarith

theorem transfer_nn (hp : p ≤ 1) (hu : 0 < u) (n : ℕ) (i j : Color r) :
    0 ≤ transfer p u n i j := by
  induction n generalizing i with
  | zero => exact edge_nn hp i j
  | succ n ih =>
    rw [transfer]
    exact sum_nonneg fun b _ => mul_nonneg
      (mul_nonneg (edge_nn hp i b) (field_pos hu _).le) (ih b)

theorem third_color (hr : 1 ≤ r) (i j : Color r) : ∃ b : Color r, b ≠ i ∧ b ≠ j := by
  have hk : ({i,j} : Finset (Color r)).card < (univ : Finset (Color r)).card := by
    have hu : (univ : Finset (Color r)).card = 2+r := by simp [Color]
    have h₂ : ({i,j} : Finset (Color r)).card ≤ 2 := by
      simpa using card_insert_le i ({j} : Finset (Color r))
    omega
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hk
  exact ⟨b,by simpa using hb⟩

theorem transfer_pos (hr : 1 ≤ r) (hp : p ≤ 1) (hu : 0 < u) (n : ℕ) (i j : Color r) :
    0 < transfer p u (n+1) i j := by
  induction n generalizing i with
  | zero =>
    rw [transfer]
    refine sum_pos' (fun b _ => mul_nonneg (mul_nonneg (edge_nn hp i b)
      (field_pos hu _).le) (transfer_nn hp hu _ b j)) ?_
    obtain ⟨b,hi,hj⟩ := third_color hr i j
    exact ⟨b,mem_univ b,by simpa [edge,hi,hj.symm,transfer] using field_pos hu b⟩
  | succ n ih =>
    rw [transfer]
    refine sum_pos' (fun b _ => mul_nonneg (mul_nonneg (edge_nn hp i b)
      (field_pos hu _).le) (transfer_nn hp hu _ b j)) ?_
    obtain ⟨b,hi,_⟩ := third_color hr i j
    exact ⟨b,mem_univ b,by simpa [edge,hi] using mul_pos (field_pos hu b) (ih b)⟩

theorem transfer_cont (p : ℝ) (n : ℕ) (i j : Color r) :
    Continuous (fun u => transfer p u n i j) := by
  induction n generalizing i with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [transfer]
    refine continuous_finsetSum _ fun b _ => Continuous.mul
      (continuous_const.mul ?_) (ih b)
    cases b
    · exact continuous_const
    · exact continuous_id

def flip : Color r ≃ Color r :=
  Equiv.sumCongr (Equiv.swap true false) (Equiv.refl _)

theorem transfer_symm (p u : ℝ) (n : ℕ) (i j : Color r) :
    transfer p u n (flip i) (flip j) = transfer p u n i j := by
  have hi (i b : Color r) : edge p (flip i) (flip b) = edge p i b := by
    simp [edge]
  induction n generalizing i with
  | zero => exact hi i j
  | succ n ih =>
    rw [transfer, transfer]
    refine (Equiv.sum_comp flip _).symm.trans ?_
    refine sum_congr rfl fun b _ => ?_
    have hb : field u (flip b) = field u b := by cases b <;> rfl
    rw [hi i b, hb, ih b]

theorem transfer_limit (p : ℝ) (n : ℕ) (i j : Bool) :
    transfer (r := r) p 0 n (.inl i) (.inl j) =
      ((2-p)^(n+1) + (if i = j then 1 else -1) * (-p)^(n+1))/2 := by
  induction n generalizing i with
  | zero => cases i <;> cases j <;> norm_num [transfer,edge] <;> ring
  | succ n ih =>
    rw [transfer,Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [field, Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,sum_const_zero,add_zero,ih]
    cases i <;> cases j <;> norm_num [edge, pow_succ] <;> ring

def contrast (r n : ℕ) (p d u : ℝ) :=
  let A := transfer (r := r) p u n (.inl false) (.inl false)
  let B := transfer (r := r) p u n (.inl false) (.inl true)
  d * (B - A) - (B + A)

/-- d denotes the forward degree of the regular graph. -/
theorem contrast_zero (r n : ℕ) (p d : ℝ) (hodd : Odd (n+1)) :
    contrast r n p d 0 = d * p^(n+1) - (2-p)^(n+1) := by
  simp only [contrast,transfer_limit,hodd.neg_pow]
  norm_num
  ring

theorem contrast_cont (r n : ℕ) (p d : ℝ) :
    Continuous (contrast r n p d) := by
  unfold contrast
  exact (continuous_const.mul ((transfer_cont _ _ _ _).sub (transfer_cont _ _ _ _))).sub
    ((transfer_cont _ _ _ _).add (transfer_cont _ _ _ _))

/-- An arbitrarily small, strictly positive attainable field puts the
induced two-color interaction on the desired side of the threshold. -/
theorem attainable (hr : 1 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    {η d : ℝ} (hη : 0 < η) (hne : η ≠ 1) {n : ℕ} (hodd : Odd (n+1))
    (hd : 1 < d * (p/(2-p))^(n+1)) :
    ∃ (t s : ℕ) (c u : ℝ), 0 < c ∧ 0 < u ∧ 0 < contrast r n p d u ∧
      ∀ i : Color r, root p η t s i = c * field u i := by
  have hpos : 0 < contrast r n p d 0 := by
    rw [contrast_zero _ _ _ _ hodd,sub_pos]
    rw [div_pow,← mul_div_assoc,one_lt_div (pow_pos (by linarith : 0 < 2-p) _)] at hd
    exact hd
  obtain ⟨ε,hε,hh⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (contrast_cont r n p d)) 0 hpos
  obtain ⟨t,s,c,u,hc,hu,huε,h⟩ := tree_amplifies hr hp hp1 hη hne hε
  exact ⟨t,s,c,u,hc,hu,hh (by simpa [Metric.mem_ball, Real.dist_eq,abs_of_pos hu] using huε),h⟩

/-- Choose an odd subdivision length and an integral forward degree.
The condition D * theta > 1 can have arbitrarily small strict slack. -/
theorem subdivision {D theta : ℝ} (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hD : 1 < D * theta) :
    ∃ n d : ℕ, 2 ≤ n ∧ Odd (n+1) ∧ 2 ≤ d ∧ (d : ℝ) ≤ D^(n+1) ∧
      1 < (d : ℝ) * theta^(n+1) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt 2 hD
  let n := 2*m+2
  have hg : 2 < D^(n+1)*theta^(n+1) := by
    rw [← mul_pow]
    exact hm.trans_le (pow_le_pow_right₀ hD.le (show m ≤ n+1 by unfold n; omega))
  have hn : 0 < theta^(n+1) := pow_pos ht _
  have hh : theta^(n+1) ≤ 1 := pow_le_one₀ ht.le ht1
  let d := ⌊1/theta^(n+1)⌋₊+1
  have he : (d:ℝ) = (⌊1/theta^(n+1)⌋₊:ℝ)+1 := by simp [d]
  have hb : 1/theta^(n+1) < (d:ℝ) := by rw [he]; exact Nat.lt_floor_add_one _
  have h1 : (1:ℝ) < (d:ℝ) := lt_of_le_of_lt ((one_le_div hn).mpr hh) hb
  have h2 : (1:ℕ) < d := by exact_mod_cast h1
  refine ⟨n,d,by unfold n; omega, ⟨m+1,by unfold n; omega⟩, h2,?_,(div_lt_iff₀ hn).mp hb⟩
  rw [he]
  have h₁ := Nat.floor_le (by positivity : 0 ≤ 1/theta^(n+1))
  apply le_of_mul_le_mul_right _ hn
  linarith only [hg,hh,(le_div_iff₀ hn).mp h₁]

end Rising.Amplifier
end
