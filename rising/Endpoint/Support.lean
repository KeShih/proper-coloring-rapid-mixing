import ColoringFiveQuarters.Defs

/-! # Whole-class transpositions on an island

The lists include all bans from the fixed exterior. A donor for color a avoids
the reserved color b, every color on a row that forbids a, and every color
forbidden on a current user of a. An occurrence at a prescribed row identifies
the donor in the image, even if b is also pinned.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Support

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def users (x : V → ℕ) (a : ℕ) : Finset V := univ.filter (fun u => x u = a)

def allowedRows (L : V → Finset ℕ) (a : ℕ) : Finset V :=
  univ.filter (fun u => a ∈ L u)

def donors (L : V → Finset ℕ) (q a b : ℕ) (x : V → ℕ) : Finset ℕ :=
  range q \ (({a, b} ∪ (univ.filter (fun u => a ∉ L u)).image x) ∪
    (users x a).biUnion (fun u => range q \ L u))

def transpose (a d : ℕ) (x : V → ℕ) : V → ℕ := fun u => Equiv.swap a d (x u)

/-- All rows of B carry the reserved color. B may be empty. -/
def pins (X : Finset (V → ℕ)) (b : ℕ) (B : Finset V) : Finset (V → ℕ) :=
  X.filter (fun x => ∀ u ∈ B, x u = b)

@[simp] theorem mem_pins {X : Finset (V → ℕ)} {x : V → ℕ} {b : ℕ} {B : Finset V} :
    x ∈ pins X b B ↔ x ∈ X ∧ ∀ u ∈ B, x u = b := mem_filter

omit [DecidableEq V] in
@[simp] theorem mem_users {x : V → ℕ} {a : ℕ} {u : V} :
    u ∈ users x a ↔ x u = a := by simp [users]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {a b d q : ℕ} {x : V → ℕ} {B : Finset V}

/-- The transposition is proper on every internal edge and legal on every
row, with all prescribed b-users unchanged. -/
theorem transpose_mem (hab : a ≠ b) (hx : x ∈ pins (Ω G L) b B)
    (hd : d ∈ donors L q a b x) :
    transpose a d x ∈ pins (Ω G L) b B := by
  rw [mem_pins, mem_Ω_iff] at hx ⊢
  rw [donors, mem_sdiff] at hd
  refine ⟨⟨fun u => ?_, fun u v huv => ?_⟩, fun u hu => ?_⟩
  · unfold transpose
    by_cases hua : x u = a
    · rw [hua, Equiv.swap_apply_left]
      by_contra h
      exact hd.2 (mem_union_right _ (mem_biUnion.mpr
        ⟨u, mem_users.mpr hua, mem_sdiff.mpr ⟨hd.1, h⟩⟩))
    by_cases hud : x u = d
    · rw [hud, Equiv.swap_apply_right]
      by_contra h
      exact hd.2 (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩, hud⟩)))
    rw [Equiv.swap_apply_of_ne_of_ne hua hud]
    exact hx.1.1 u
  · exact fun h => hx.1.2 u v huv ((Equiv.swap a d).injective h)
  · have hbd : b ≠ d := by
      rintro rfl
      exact hd.2 (mem_union_left _ (mem_union_left _ (by simp)))
    unfold transpose
    rw [hx.2 u hu, Equiv.swap_apply_of_ne_of_ne hab.symm hbd]

omit [DecidableEq V] in
/-- Count the three kinds of excluded donor. No bound on the number of
rows forbidding b is needed. -/
theorem donor_count (L : V → Finset ℕ) (q a b : ℕ) (x : V → ℕ) :
    q + (allowedRows L a).card ≤
    (donors L q a b x).card + 2 + Fintype.card V +
      ∑ u ∈ users x a, (range q \ L u).card := by
  let H := univ.filter (fun u => a ∉ L u)
  let D := (users x a).biUnion (fun u => range q \ L u)
  let A := ({a,b} : Finset ℕ) ∪ H.image x
  have h₁ : q ≤ (donors L q a b x).card + (A ∪ D).card := by
    simpa only [card_range, donors, A, D, H] using
      (card_le_card_sdiff_add_card (s := range q) (t := A ∪ D))
  have h₂ : (A ∪ D).card ≤ A.card + D.card := card_union_le _ _
  have h₃ : A.card ≤ 2 + H.card := by
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_insert_le _ _).trans (by simp)) card_image_le)
  have h₄ : D.card ≤ ∑ u ∈ users x a, (range q \ L u).card := card_biUnion_le
  have h₅ : (allowedRows L a).card + H.card = Fintype.card V := by
    simpa [allowedRows, H] using
      (card_filter_add_card_filter_not (s := (univ : Finset V)) (fun u => a ∈ L u))
  omega

/-- Count pairs consisting of a pinned source and a donor by mapping them
injectively into the colorings with the b-pins alone. -/
theorem transposition_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (q : ℕ) (hab : a ≠ b) (v : V) (B : Finset V) :
    (∑ x ∈ pins (pins (Ω G L) b B) a {v}, (donors L q a b x).card)
      ≤ (pins (Ω G L) b B).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _ : V → ℕ, ℕ => transpose a p.2 p.1)
  · rintro ⟨x,d⟩ h
    obtain ⟨hx,hd⟩ := mem_sigma.mp h
    exact transpose_mem hab (mem_pins.mp hx).1 hd
  · rintro ⟨x,d⟩ hx ⟨y,e⟩ hy h
    have hxv : x v = a := (mem_pins.mp (mem_sigma.mp hx).1).2 v (mem_singleton_self _)
    have hyv : y v = a := (mem_pins.mp (mem_sigma.mp hy).1).2 v (mem_singleton_self _)
    change transpose a d x = transpose a e y at h
    have hde : d = e := by simpa [transpose, hxv, hyv] using congrFun h v
    subst e
    have hxy : x = y := funext fun u => (Equiv.swap a d).injective (congrFun h u)
    subst y
    rfl

omit [DecidableEq V] in
/-- Sum the deterministic donor estimate over an arbitrary source family.
The class size only has to be controlled on average. -/
theorem donor_sum (X : Finset (V → ℕ)) (L : V → Finset ℕ) (q a b : ℕ)
    {β η M : ℝ}
    (hrows : ∀ u, ((range q \ L u).card : ℝ) ≤ η * q)
    (hsize : (Fintype.card V : ℝ) ≤ (1 + 2 * η) * q)
    (hbroad : β * q ≤ ((allowedRows L a).card : ℝ))
    (hη : 0 ≤ η)
    (hscale : 2 + (2 + M) * η * q ≤ β * q / 2)
    (hmean : ∑ x ∈ X, ((users x a).card : ℝ) ≤ M * X.card) :
    β * q / 2 * X.card ≤ ∑ x ∈ X, ((donors L q a b x).card : ℝ) := by
  have hpoint (x : V → ℕ) :
      β * q / 2 + M * (η * q) ≤
      (donors L q a b x).card + (users x a).card * (η * q) := by
    have h := donor_count L q a b x
    have hh : (q : ℝ) + (allowedRows L a).card ≤
        (donors L q a b x).card + 2 + Fintype.card V +
        ∑ u ∈ users x a, ((range q \ L u).card : ℝ) := by exact_mod_cast h
    have hsum : (∑ u ∈ users x a, ((range q \ L u).card : ℝ)) ≤
        (users x a).card * (η * q) := by
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (s := users x a) (fun u _ => hrows u))
    linarith only [hh, hsum, hsize, hbroad, hscale]
  have h := sum_le_sum (s := X) (fun x _ => hpoint x)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right hmean
    (show 0 ≤ η * q by positivity)]

/-- A broad column and the quantitative row and size bounds that make the
mean number of legal transpositions at least βq/2. -/
structure Broad (L : V → Finset ℕ) (q a : ℕ) (β η M : ℝ) : Prop where
  q_pos : 0 < q
  beta_pos : 0 < β
  eta_nonneg : 0 ≤ η
  rows : ∀ u, ((range q \ L u).card : ℝ) ≤ η * q
  size : (Fintype.card V : ℝ) ≤ (1 + 2 * η) * q
  column : β * q ≤ ((allowedRows L a).card : ℝ)
  scale : 2 + (2 + M) * η * q ≤ β * q / 2

/-- Bound a specified a-user given b-pins. Counting instead of conditioning
keeps the statement valid for empty families. -/
theorem broad_pin_of_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    {β η M : ℝ} (H : Broad L q a β η M) (hab : a ≠ b) (v : V) (B : Finset V)
    (hmean : ∑ x ∈ pins (pins (Ω G L) b B) a {v}, ((users x a).card : ℝ)
        ≤ M * (pins (pins (Ω G L) b B) a {v}).card) :
    ((pins (pins (Ω G L) b B) a {v}).card : ℝ)
      ≤ 2 / (β * q) * (pins (Ω G L) b B).card := by
  have h1 := donor_sum _ L q a b H.rows H.size H.column H.eta_nonneg H.scale hmean
  have h2 : (∑ x ∈ pins (pins (Ω G L) b B) a {v}, ((donors L q a b x).card : ℝ))
      ≤ (pins (Ω G L) b B).card := by exact_mod_cast transposition_count G L q hab v B
  have hp := H.beta_pos
  have hq := H.q_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < β * q by positivity)]
  linarith only [h1, h2]

end

end Endpoint.Support
