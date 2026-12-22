import Mathlib

/-!
# Choosing a root ratio by repeating branches

Two close log increments produce a fine grid. Repeating either one
gives the endpoints. A fixed positive or negative increment moves
the entire interval until it contains the target.
-/

noncomputable section
namespace Rising.Tuning

theorem grid {a b x : ℝ} (hab : a < b) (N : ℕ)
    (lo : (N:ℝ)*a ≤ x) (hi : x ≤ (N:ℝ)*b) :
    ∃ i j : ℕ, i+j=N ∧
      |(i:ℝ)*a+(j:ℝ)*b-x| < b-a := by
  let y := (x-(N:ℝ)*a)/(b-a)
  have h : 0 < b-a := sub_pos.mpr hab
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr lo) h.le
  have lim : y ≤ N := (div_le_iff₀ h).mpr (by linarith only [hi])
  let j := ⌊y⌋₊
  have hj : (j:ℝ) ≤ y := Nat.floor_le hy
  have hnext : y < (j:ℝ)+1 := Nat.lt_floor_add_one y
  have hn : j ≤ N := by exact_mod_cast hj.trans lim
  refine ⟨N-j,j,Nat.sub_add_cancel hn,?_⟩
  rw [Nat.cast_sub hn,abs_lt]
  have h₁ := (le_div_iff₀ h).mp hj
  have h₂ := (div_lt_iff₀ h).mp hnext
  constructor <;> linarith only [h₁,h₂,hab]

theorem shift {a b x p r : ℝ} (hp : 0 < p) (hr : r < 0)
    (wide : max p (-r) ≤ b-a) :
    ∃ i j : ℕ, a ≤ x-((i:ℝ)*p+(j:ℝ)*r) ∧ x-((i:ℝ)*p+(j:ℝ)*r) ≤ b := by
  have h₁ := (le_max_left _ _).trans wide
  have h₂ := (le_max_right _ _).trans wide
  by_cases ha : a ≤ x
  · let i := ⌊(x-a)/p⌋₊
    have lo : (i:ℝ) ≤ (x-a)/p := Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hp.le)
    have hi : (x-a)/p < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have he := (le_div_iff₀ hp).mp lo
    have hf := (div_lt_iff₀ hp).mp hi
    refine ⟨i,0,?_⟩
    push_cast
    constructor <;> linarith only [he,hf,h₁]
  · have hb : x ≤ b := by linarith
    let j := ⌊(b-x)/(-r)⌋₊
    have hpos := neg_pos.mpr hr
    have lo : (j:ℝ) ≤ (b-x)/(-r) := Nat.floor_le (div_nonneg (sub_nonneg.mpr hb) hpos.le)
    have hi : (b-x)/(-r) < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have he := (le_div_iff₀ hpos).mp lo
    have hf := (div_lt_iff₀ hpos).mp hi
    refine ⟨0,j,?_⟩
    push_cast
    constructor <;> linarith only [he,hf,h₂]

theorem tune {a b p r : ℝ} (hab : a < b) (hp : 0 < p) (hr : r < 0) (x : ℝ) :
    ∃ i j k l : ℕ, |(i:ℝ)*a+(j:ℝ)*b+(k:ℝ)*p+(l:ℝ)*r-x| < b-a := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max p (-r)/(b-a))
  have large := (div_lt_iff₀ (sub_pos.mpr hab)).mp hN
  rw [mul_sub] at large
  obtain ⟨k,l,hx,hy⟩ := shift (x:=x) hp hr large.le
  obtain ⟨i,j,_,ht⟩ := grid hab N hx hy
  refine ⟨i,j,k,l,?_⟩
  rw [show (i:ℝ)*a+j*b+k*p+l*r-x = i*a+j*b-(x-(k*p+l*r)) by ring]
  exact ht

theorem dense {S : Set ℝ} {p r : ℝ} (hp : 0 < p) (hr : r < 0)
    (ps : p ∈ S) (rs : r ∈ S) (close : ∀ ε : ℝ, 0 < ε → ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b-a < ε)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
       ∃ i j k l : ℕ, |(i:ℝ)*a+j*b+k*c+l*d-x| < ε := by
  obtain ⟨a,as',b,bs,hab,hsmall⟩ := close ε hε
  obtain ⟨i,j,k,l,h⟩ := tune hab hp hr x
  exact ⟨a,as',b,bs,p,ps,r,rs,i,j,k,l,h.trans hsmall⟩

end Rising.Tuning
end
