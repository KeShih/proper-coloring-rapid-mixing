import Potts.Hardness.Histogram

/-!
# Level weights, Boolean labels and the per-edge bound (10)

CUT.md, "Histogram and Boolean labels", paragraphs 4–6; 01 §5, "Enforcing a matched
unordered pair" and "Encoding an edge of a cut".

The gadget of one input edge sees two ordered endpoint pairs `(s,t)`, `(u,v)` and `z'`
shared slots `c`. Its score has four levels, in decreasing priority:

1. two overlapping looped doubled cliques on `(s,t,c)` and `(u,v,c)` (each of size
   `z = z' + 2`), weight `w₁`;
2. `A(s,t) + A(u,v)`, weight `w₂`;
3. `A(s,s) + A(t,t) + A(u,u) + A(v,v)`, weight `w₃`;
4. `A(s,u) + A(t,v)`, weight one.

`lex_weight` gives integer weights realising the lexicographic priority on the finite set
of full assignments. With the unique optimal histogram `h` (support `I`) the survivors of
all three levels are the pairs `(u,v) ∈ {(s,t), (t,s)}` with `s ≠ t` in `I`,
`A(s,t) = a_*` and `A(s,s) + A(t,t) = b_*`; equal order scores `b_*` at level 4 and
opposite order `2 a_*`, with `γ = 2 a_* - b_* > 0` by (8).
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

variable {n : ℕ}

/-- Clique slots: the endpoint pair (`inl false ↦ s`, `inl true ↦ t`) and the shared
slots `c`. -/
def slotVec {z' : ℕ} (s t : Fin n) (c : Fin z' → Fin n) : Bool ⊕ Fin z' → Fin n
  | .inl b => if b then t else s
  | .inr i => c i

/-- The weighted score of the gadget of one input edge. -/
def edgeScore (A : Fin n → Fin n → ℝ) {z' : ℕ} (w₁ w₂ w₃ : ℕ) (s t u v : Fin n)
    (c : Fin z' → Fin n) : ℝ :=
  w₁ * (cliqueScore A (slotVec s t c) + cliqueScore A (slotVec u v c)) +
    w₂ * (A s t + A u v) + w₃ * (A s s + A t t + A u u + A v v) + (A s u + A t v)

/-- The Boolean label of an ordered pair of phases (for the order of `Fin n`). -/
def label (s t : Fin n) : Bool := decide (s < t)

/-- Integer weights realise a lexicographic priority on a finite set. -/
theorem lex_weight {X : Type*} [Fintype X] (f g : X → ℝ) :
    ∃ w : ℕ, ∀ x y, f x < f y → w * f x + g x ≤ w * f y + g y := by
  refine ⟨⌈∑ p : X × X, |g p.1 - g p.2| / |f p.2 - f p.1|⌉₊, fun x y hxy => ?_⟩
  have hd : 0 < f y - f x := sub_pos.mpr hxy
  have h1 : |g x - g y| / |f y - f x| ≤ ∑ p : X × X, |g p.1 - g p.2| / |f p.2 - f p.1| :=
    Finset.single_le_sum (f := fun p : X × X => |g p.1 - g p.2| / |f p.2 - f p.1|)
      (fun p _ => by positivity) (Finset.mem_univ (x, y))
  have h2 := Nat.le_ceil (∑ p : X × X, |g p.1 - g p.2| / |f p.2 - f p.1|)
  rw [abs_of_pos hd, div_le_iff₀ hd] at h1
  have h3 := le_abs_self (g x - g y)
  have h4 : (∑ p : X × X, |g p.1 - g p.2| / |f p.2 - f p.1|) * (f y - f x) ≤
      (⌈∑ p : X × X, |g p.1 - g p.2| / |f p.2 - f p.1|⌉₊ : ℝ) * (f y - f x) :=
    mul_le_mul_of_nonneg_right h2 hd.le
  nlinarith

theorem hist_eq_sum {ι : Type*} [Fintype ι] (f : ι → Fin n) (r : Fin n) :
    hist f r = ∑ a, if f a = r then 1 else 0 := by
  unfold hist
  rw [Finset.card_filter]

theorem hist_slotVec {z' : ℕ} (s t : Fin n) (c : Fin z' → Fin n) (r : Fin n) :
    hist (slotVec s t c) r = (if s = r then 1 else 0) + (if t = r then 1 else 0) + hist c r := by
  rw [hist_eq_sum, hist_eq_sum, Fintype.sum_sum_type, Fintype.sum_bool]
  change (if t = r then 1 else 0) + (if s = r then 1 else 0) +
      (∑ a : Fin z', if c a = r then 1 else 0) =
    (if s = r then 1 else 0) + (if t = r then 1 else 0) + ∑ a : Fin z', if c a = r then 1 else 0
  ring

/-- The per-edge analysis (CUT.md, (10) per input edge): there are a shared slot count
`z'`, level weights `w₁, w₂, w₃`, constants `L` and `γ > 0`, a pair `s₀ ≠ t₀` and shared
slots `c₀` such that every assignment scores at most `L`, plus `γ` if the labels of the
two endpoint pairs differ, and the four orientations of `(s₀,t₀)` attain these bounds. -/
theorem edge_gadget {ι : Type*} (A : Fin n → Fin n → ℝ) (hsymm : ∀ s t, A s t = A t s)
    (hneg : ∀ a : Fin n → ℝ, ∑ s, a s = 0 → a ≠ 0 → qf A a < 0)
    (σ : ι → Equiv.Perm (Fin n)) (hσ : ∀ i s t, A (σ i s) (σ i t) = A s t)
    (hmove : ∀ s, ∃ i, σ i s ≠ s) (hn : 0 < n) :
    ∃ (z' w₁ w₂ w₃ : ℕ) (L γ : ℝ) (s₀ t₀ : Fin n) (c₀ : Fin z' → Fin n),
      0 < γ ∧ s₀ ≠ t₀ ∧
      (∀ (s t u v : Fin n) (c : Fin z' → Fin n),
        edgeScore A w₁ w₂ w₃ s t u v c ≤ L + if label s t = label u v then 0 else γ) ∧
      edgeScore A w₁ w₂ w₃ s₀ t₀ s₀ t₀ c₀ = L ∧
      edgeScore A w₁ w₂ w₃ t₀ s₀ t₀ s₀ c₀ = L ∧
      edgeScore A w₁ w₂ w₃ s₀ t₀ t₀ s₀ c₀ = L + γ ∧
      edgeScore A w₁ w₂ w₃ t₀ s₀ s₀ t₀ c₀ = L + γ := by
  obtain ⟨z, h, hz2, hsum, h02, huniq⟩ := exists_unique_histogram A hsymm hneg hn
  set z' := z - 2 with hz'
  have hcard : Fintype.card (Bool ⊕ Fin z') = z := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; omega
  set H := qf A (fun s => (h s : ℝ)) with hH
  -- each clique scores at most `H`, with equality only at the histogram `h`
  have hclique : ∀ f : Bool ⊕ Fin z' → Fin n,
      cliqueScore A f ≤ H ∧ (cliqueScore A f = H → hist f = h) := by
    intro f
    have hs : ∑ s, hist f s = z := by rw [sum_hist, hcard]
    rw [cliqueScore_eq_qf]
    by_cases hf : hist f = h
    · rw [hf]; exact ⟨le_rfl, fun _ => rfl⟩
    · have := huniq (hist f) hs hf
      exact ⟨this.le, fun heq => absurd heq this.ne⟩
  -- the optimal histogram is invariant under the symmetries
  have hinv : ∀ i s, h (σ i s) = h s := by
    intro i
    by_contra hcon
    have hne : (fun s => h (σ i s)) ≠ h := fun heq => hcon (fun s => congrFun heq s)
    have hs : ∑ s, h (σ i s) = z := by rw [Equiv.sum_comp (σ i) h, hsum]
    have hq : qf A (fun s => (h (σ i s) : ℝ)) = H := by
      simp only [hH, qf]
      rw [show (∑ s, ∑ t, (h (σ i s) : ℝ) * h (σ i t) * A s t) =
          ∑ s, ∑ t, (h (σ i s) : ℝ) * h (σ i t) * A (σ i s) (σ i t) from
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hσ]]
      exact (Equiv.sum_comp (σ i) (fun s => ∑ t, (h s : ℝ) * h (σ i t) * A s (σ i t))).trans
        (Finset.sum_congr rfl fun s _ =>
          Equiv.sum_comp (σ i) (fun t => (h s : ℝ) * h t * A s t))
    have := huniq _ hs hne
    rw [hq] at this
    exact lt_irrefl _ this
  -- (8)
  have hgt : ∀ s t, s ≠ t → A s s + A t t < 2 * A s t := by
    intro s t hst
    set a : Fin n → ℝ := fun u => if u = s then 1 else if u = t then -1 else 0 with ha
    have has : a s = 1 := by simp [a]
    have hat : a t = -1 := by simp [a, Ne.symm hst]
    have hao : ∀ u, u ≠ s ∧ u ≠ t → a u = 0 := by
      intro u hu
      simp [a, hu.1, hu.2]
    have ha0 : ∑ u, a u = 0 := by
      rw [Fintype.sum_eq_add s t hst hao, has, hat]; ring
    have ha1 : a ≠ 0 := by
      intro h0
      have := congrFun h0 s
      rw [has] at this
      simp at this
    have hval : qf A a = A s s - A s t - A t s + A t t := by
      unfold qf
      rw [Fintype.sum_eq_add s t hst (fun u hu => by simp [hao u hu]),
        Fintype.sum_eq_add s t hst (fun v hv => by simp [hao v hv]),
        Fintype.sum_eq_add s t hst (fun v hv => by simp [hao v hv]), has, hat]
      ring
    have := hneg a ha0 ha1
    rw [hval, hsymm t s] at this
    linarith
  -- the support of `h`
  set I : Finset (Fin n) := univ.filter (fun s => h s ≠ 0) with hI
  have hmemI : ∀ s, s ∈ I ↔ h s ≠ 0 := fun s => by simp [hI]
  have hIne : I.Nonempty := by
    by_contra hIe
    rw [Finset.not_nonempty_iff_eq_empty] at hIe
    have h0 : ∀ s, h s = 0 := fun s => by
      by_contra hs
      have : s ∈ I := (hmemI s).2 hs
      rw [hIe] at this
      simp at this
    have : ∑ s, h s = 0 := by simp [h0]
    omega
  have hpartner : ∀ s, h s ≠ 0 → ∃ s', s' ≠ s ∧ h s' ≠ 0 ∧ A s' s' = A s s := by
    intro s hs
    obtain ⟨i, hi⟩ := hmove s
    exact ⟨σ i s, hi, by rw [hinv]; exact hs, hσ i s s⟩
  -- level 2 optimum `a_*` and level 3 optimum `b_*`
  obtain ⟨p₁, hp₁, hmax₁⟩ :=
    Finset.exists_max_image (I ×ˢ I) (fun p => A p.1 p.2) (hIne.product hIne)
  set astar := A p₁.1 p₁.2 with hastar
  have hle_astar : ∀ s t, h s ≠ 0 → h t ≠ 0 → A s t ≤ astar := fun s t hs ht =>
    hmax₁ (s, t) (Finset.mem_product.2 ⟨(hmemI s).2 hs, (hmemI t).2 ht⟩)
  set J := (I ×ˢ I).filter (fun p => A p.1 p.2 = astar) with hJ
  have hmemJ : ∀ s t, (s, t) ∈ J ↔ h s ≠ 0 ∧ h t ≠ 0 ∧ A s t = astar := by
    intro s t
    simp only [hJ, Finset.mem_filter, Finset.mem_product, hmemI]
    tauto
  have hJne : J.Nonempty := ⟨p₁, by simp only [hJ, Finset.mem_filter]; exact ⟨hp₁, rfl⟩⟩
  obtain ⟨p₀, hp₀, hmax₀⟩ := Finset.exists_max_image J (fun p => A p.1 p.1 + A p.2 p.2) hJne
  obtain ⟨s₀, t₀⟩ := p₀
  have hp₀' := (hmemJ s₀ t₀).1 hp₀
  set bstar := A s₀ s₀ + A t₀ t₀ with hbstar
  have hle_bstar : ∀ s t, h s ≠ 0 → h t ≠ 0 → A s t = astar → A s s + A t t ≤ bstar :=
    fun s t hs ht hst => hmax₀ (s, t) ((hmemJ s t).2 ⟨hs, ht, hst⟩)
  have hJdist : ∀ s t, h s ≠ 0 → A s t = astar → s ≠ t := by
    rintro s t hs hst rfl
    obtain ⟨s', hs'ne, hs'I, hs'A⟩ := hpartner s hs
    have hlt := hgt s s' hs'ne.symm
    have hle := hle_astar s s' hs hs'I
    linarith
  have hst₀ : s₀ ≠ t₀ := hJdist s₀ t₀ hp₀'.1 hp₀'.2.2
  set γ := 2 * astar - bstar with hγ
  have hγ0 : 0 < γ := by
    have := hgt s₀ t₀ hst₀
    rw [hp₀'.2.2] at this
    linarith
  -- shared slots `c₀` completing `(s₀, t₀)` to the histogram `h`
  set g₀ : Fin n → ℕ := fun r =>
    h r - (if s₀ = r then 1 else 0) - (if t₀ = r then 1 else 0) with hg₀def
  have hg₀ : ∀ r, g₀ r + (if s₀ = r then 1 else 0) + (if t₀ = r then 1 else 0) = h r := by
    intro r
    have h1 := hp₀'.1
    have h2 := hp₀'.2.1
    simp only [hg₀def]
    by_cases hr : s₀ = r
    · subst hr
      have : t₀ ≠ s₀ := hst₀.symm
      simp only [if_true, this, if_false]
      omega
    · by_cases hr' : t₀ = r
      · subst hr'
        simp only [hr, if_true, if_false]
        omega
      · simp only [hr, hr', if_false]
        omega
  have hg₀sum : ∑ r, g₀ r = z' := by
    have := Finset.sum_congr rfl (fun r (_ : r ∈ (univ : Finset (Fin n))) => hg₀ r)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
      hsum] at this
    simp only [Finset.mem_univ, if_true] at this
    omega
  obtain ⟨c₀, hc₀⟩ := exists_hist_eq g₀ z' hg₀sum
  have hhist₀ : hist (slotVec s₀ t₀ c₀) = h := by
    funext r
    rw [hist_slotVec, hc₀, ← hg₀ r]
    ring
  have hhist₀' : hist (slotVec t₀ s₀ c₀) = h := by
    funext r
    rw [hist_slotVec, hc₀, ← hg₀ r]
    ring
  have hcl₀ : cliqueScore A (slotVec s₀ t₀ c₀) = H := by rw [cliqueScore_eq_qf, hhist₀]
  have hcl₀' : cliqueScore A (slotVec t₀ s₀ c₀) = H := by rw [cliqueScore_eq_qf, hhist₀']
  -- the four levels and the lexicographic weights
  let X := Fin n × Fin n × Fin n × Fin n × (Fin z' → Fin n)
  let σ1 : X → ℝ := fun x => cliqueScore A (slotVec x.1 x.2.1 x.2.2.2.2) +
    cliqueScore A (slotVec x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  let σ2 : X → ℝ := fun x => A x.1 x.2.1 + A x.2.2.1 x.2.2.2.1
  let σ3 : X → ℝ := fun x => A x.1 x.1 + A x.2.1 x.2.1 + A x.2.2.1 x.2.2.1 +
    A x.2.2.2.1 x.2.2.2.1
  let σ4 : X → ℝ := fun x => A x.1 x.2.2.1 + A x.2.1 x.2.2.2.1
  obtain ⟨w₃, hw₃⟩ := lex_weight σ3 σ4
  let G3 : X → ℝ := fun x => w₃ * σ3 x + σ4 x
  obtain ⟨w₂, hw₂⟩ := lex_weight σ2 G3
  let G2 : X → ℝ := fun x => w₂ * σ2 x + G3 x
  obtain ⟨w₁, hw₁⟩ := lex_weight σ1 G2
  have hF : ∀ (s t u v : Fin n) (c : Fin z' → Fin n),
      edgeScore A w₁ w₂ w₃ s t u v c = w₁ * σ1 (s, t, u, v, c) + G2 (s, t, u, v, c) := by
    intro s t u v c
    simp only [edgeScore, σ1, σ2, σ3, σ4, G2, G3]
    ring
  set y₀ : X := (s₀, t₀, s₀, t₀, c₀) with hy₀
  set L := edgeScore A w₁ w₂ w₃ s₀ t₀ s₀ t₀ c₀ with hL
  have hσ1y : σ1 y₀ = 2 * H := by simp only [σ1, hy₀, hcl₀]; ring
  have hσ2y : σ2 y₀ = 2 * astar := by simp only [σ2, hy₀, hp₀'.2.2]; ring
  have hσ3y : σ3 y₀ = 2 * bstar := by simp only [σ3, hy₀, hbstar]; ring
  have hσ4y : σ4 y₀ = bstar := by simp only [σ4, hy₀, hbstar]
  -- analysis of the survivors
  have hsurv1 : ∀ x : X, σ1 x ≤ σ1 y₀ := by
    intro x
    rw [hσ1y]
    have := (hclique (slotVec x.1 x.2.1 x.2.2.2.2)).1
    have := (hclique (slotVec x.2.2.1 x.2.2.2.1 x.2.2.2.2)).1
    simp only [σ1]
    linarith
  have hsurv1' : ∀ s t u v (c : Fin z' → Fin n), σ1 (s, t, u, v, c) = σ1 y₀ →
      ((u = s ∧ v = t) ∨ (u = t ∧ v = s)) ∧ h s ≠ 0 ∧ h t ≠ 0 := by
    intro s t u v c heq
    rw [hσ1y] at heq
    simp only [σ1] at heq
    have h1 := hclique (slotVec s t c)
    have h2 := hclique (slotVec u v c)
    have e1 : hist (slotVec s t c) = h := h1.2 (by linarith [h1.1, h2.1])
    have e2 : hist (slotVec u v c) = h := h2.2 (by linarith [h1.1, h2.1])
    have key : ∀ r, (if s = r then 1 else 0) + (if t = r then 1 else 0) =
        (if u = r then 1 else 0) + (if v = r then (1 : ℕ) else 0) := by
      intro r
      have a1 := congrFun e1 r
      have a2 := congrFun e2 r
      rw [hist_slotVec] at a1 a2
      omega
    have hs : h s ≠ 0 := by
      have := congrFun e1 s; rw [hist_slotVec] at this; simp at this; omega
    have ht : h t ≠ 0 := by
      have := congrFun e1 t; rw [hist_slotVec] at this; simp at this; omega
    refine ⟨?_, hs, ht⟩
    by_cases hus : u = s
    · left
      refine ⟨hus, ?_⟩
      by_contra hvt
      have kt := key t
      rw [hus] at kt
      simp [hvt] at kt
    · by_cases hvs : v = s
      · right
        refine ⟨?_, hvs⟩
        by_contra hut
        have kt := key t
        rw [hvs] at kt
        simp [hut] at kt
      · have ks := key s
        simp [hus, hvs] at ks
  have hupper : ∀ (s t u v : Fin n) (c : Fin z' → Fin n),
      edgeScore A w₁ w₂ w₃ s t u v c ≤ L + if label s t = label u v then 0 else γ := by
    intro s t u v c
    set x : X := (s, t, u, v, c) with hx
    have hFx := hF s t u v c
    have hFy : L = w₁ * σ1 y₀ + G2 y₀ := hF s₀ t₀ s₀ t₀ c₀
    have hγnn : (0 : ℝ) ≤ if label s t = label u v then 0 else γ := by
      split_ifs <;> linarith
    rcases lt_or_eq_of_le (hsurv1 x) with h1 | h1
    · have := hw₁ x y₀ h1
      linarith
    obtain ⟨huv, hs, ht⟩ := hsurv1' s t u v c h1
    have hσ2x : σ2 x = 2 * A s t := by
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [σ2, hx, hu, hv]; ring
      · simp only [σ2, hx, hu, hv, hsymm t s]; ring
    have hσ3x : σ3 x = 2 * (A s s + A t t) := by
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [σ3, hx, hu, hv]; ring
      · simp only [σ3, hx, hu, hv]; ring
    have hAst := hle_astar s t hs ht
    have h2le : σ2 x ≤ σ2 y₀ := by rw [hσ2x, hσ2y]; linarith
    rcases lt_or_eq_of_le h2le with h2 | h2
    · have := hw₂ x y₀ h2
      simp only [G2] at hFx hFy this
      rw [h1] at hFx
      linarith
    have hAst' : A s t = astar := by rw [hσ2x, hσ2y] at h2; linarith
    have hbst := hle_bstar s t hs ht hAst'
    have h3le : σ3 x ≤ σ3 y₀ := by rw [hσ3x, hσ3y]; linarith
    rcases lt_or_eq_of_le h3le with h3 | h3
    · have := hw₃ x y₀ h3
      simp only [G2, G3] at hFx hFy this
      rw [h1, h2] at hFx
      linarith
    have hbst' : A s s + A t t = bstar := by rw [hσ3x, hσ3y] at h3; linarith
    have hstne : s ≠ t := hJdist s t hs hAst'
    simp only [G2, G3] at hFx hFy
    rw [h1, h2, h3] at hFx
    have hxx : σ4 (s, t, u, v, c) = σ4 x := rfl
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hσ4x : σ4 x = bstar := by simp only [σ4, hx, hu, hv]; exact hbst'
      have hl : label s t = label u v := by rw [hu, hv]
      rw [if_pos hl]
      rw [hσ4y] at hFy
      linarith
    · have hσ4x : σ4 x = 2 * astar := by simp only [σ4, hx, hu, hv, hsymm t s, hAst']; ring
      have hlab : label s t ≠ label t s := by
        unfold label
        rcases lt_or_gt_of_ne hstne with hlt | hlt
        · simp [hlt, not_lt.2 hlt.le]
        · simp [hlt, not_lt.2 hlt.le]
      have hl : ¬ label s t = label u v := by rw [hu, hv]; exact hlab
      rw [if_neg hl]
      rw [hσ4y] at hFy
      linarith
  refine ⟨z', w₁, w₂, w₃, L, γ, s₀, t₀, c₀, hγ0, hst₀, hupper, rfl, ?_, ?_, ?_⟩
  · simp only [hL, edgeScore, hcl₀, hcl₀', hsymm t₀ s₀]
    ring
  · simp only [hL, edgeScore, hcl₀, hcl₀', hsymm t₀ s₀]
    rw [hγ, hbstar, ← hp₀'.2.2]
    ring
  · simp only [hL, edgeScore, hcl₀, hcl₀', hsymm t₀ s₀]
    rw [hγ, hbstar, ← hp₀'.2.2]
    ring

end

end Potts.Hardness
