import Targets.Mixing

/-! Zero-rate branch of J. With q = Δ + 1 and β = η = 0 a complete clique
uses every color, so no single-site redraw can change it. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Frozen

variable {n q : ℕ}

theorem weight_zero_ne {G : Graph n} {x : Coloring n q}
    (h : pottsWeight G q 0 x ≠ 0) {i j : Fin n} (hij : G.Adj i j) : x i ≠ x j := by
  intro hx
  apply h
  have hm : mono G x ≠ 0 := by
    unfold mono
    rw [Finset.card_ne_zero]
    rcases lt_or_gt_of_ne hij.ne with hlt | hlt
    · exact ⟨(i, j), by simp [edges, hlt, hij, hx]⟩
    · exact ⟨(j, i), by simp [edges, hlt, hij.symm, hx]⟩
  simp [pottsWeight, hm]

theorem weight_zero_pos {G : Graph n} {x : Coloring n q}
    (h : ∀ i j, G.Adj i j → x i ≠ x j) : 0 < pottsWeight G q 0 x := by
  have hm : mono G x = 0 := by
    unfold mono
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact h _ _ he.2
  simp [pottsWeight, hm]

theorem redraw_support {W : Weight n q} {s : Finset (Fin n)} {x y : Coloring n q}
    (h : redraw W s x y ≠ 0) : agreeOff s x y ∧ W y ≠ 0 := by
  unfold redraw at h
  split_ifs at h with ha
  · exact ⟨ha, fun hw => h (by simp [hw])⟩
  · exact absurd rfl h

/-- With η = 0 every transition is a redraw of one site. -/
theorem pairStep_support {G : Graph n} {β : ℝ} {x y : Coloring n q}
    (h : pairStep G q β 0 x y ≠ 0) :
    ∃ i, redraw (pottsWeight G q β) {i} x y ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  simp [pairStep, hc]

/-- A property kept by every positive transition is kept by every power. -/
theorem steps_support {K : Transition n q} (P : Coloring n q → Prop)
    (hP : ∀ x y, P x → K x y ≠ 0 → P y) {x : Coloring n q} (hx : P x) :
    ∀ (t : ℕ) (y : Coloring n q), steps K t x y ≠ 0 → P y := by
  intro t
  induction t with
  | zero =>
    intro y h
    simp only [steps, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    exact h ▸ hx
  | succ t ih =>
    intro y h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hP z y (ih z (left_ne_zero_of_mul hz)) (right_ne_zero_of_mul hz)

theorem first_adj {Δ : ℕ} (hn : Δ < n) {i j : Fin n} (hij : i ≠ j)
    (hi : i.val < Δ + 1) (hj : j.val < Δ + 1) : (cliqueUnion n Δ).Adj i j := by
  refine ⟨hij, ?_, ?_⟩
  · rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]
  · rw [Nat.div_eq_of_lt hi]
    exact Nat.div_pos hn (Nat.succ_pos Δ)

/-- The first clique is frozen under one update from a proper coloring. -/
theorem frozen {Δ : ℕ} (hn : Δ < n) {x y : Coloring n (Δ + 1)} {k : Fin n}
    (hx : pottsWeight (cliqueUnion n Δ) (Δ + 1) 0 x ≠ 0)
    (h : redraw (pottsWeight (cliqueUnion n Δ) (Δ + 1) 0) {k} x y ≠ 0) :
    ∀ i : Fin n, i.val < Δ + 1 → y i = x i := by
  obtain ⟨ha, hy⟩ := redraw_support h
  have off : ∀ i, i ≠ k → y i = x i := fun i hi => (ha i (by simpa using hi)).symm
  intro i hi
  by_cases hik : i = k
  swap
  · exact off i hik
  let e : Fin (Δ + 1) → Fin n := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hn⟩
  have he : Function.Injective fun a => x (e a) := by
    intro a b hab
    by_contra hne
    have hne' : e a ≠ e b := fun h' => hne (Fin.ext (Fin.val_eq_of_eq (n := n) h'))
    exact weight_zero_ne hx (first_adj hn hne' a.isLt b.isLt) hab
  obtain ⟨a, ha'⟩ := (Finite.injective_iff_surjective.mp he) (y i)
  by_cases hai : e a = i
  · exact ha'.symm.trans (congrArg x hai)
  · exfalso
    have h1 : y (e a) = x (e a) := off _ (fun h' => hai (h'.trans hik.symm))
    exact weight_zero_ne hy (first_adj hn hai a.isLt hi) (h1.trans ha')

/-- The remainder coloring, composed with a permutation of the palette.
It is proper on every clique and on the isolated vertices. -/
def remainder (n Δ : ℕ) (σ : Equiv.Perm (Fin (Δ + 1))) : Coloring n (Δ + 1) :=
  fun i => σ ⟨i.val % (Δ + 1), Nat.mod_lt _ (Nat.succ_pos Δ)⟩

theorem remainder_pos (n Δ : ℕ) (σ : Equiv.Perm (Fin (Δ + 1))) :
    0 < pottsWeight (cliqueUnion n Δ) (Δ + 1) 0 (remainder n Δ σ) := by
  apply weight_zero_pos
  intro i j hij h
  have hmod : i.val % (Δ + 1) = j.val % (Δ + 1) := congrArg Fin.val (σ.injective h)
  apply hij.1
  apply Fin.ext
  rw [← Nat.div_add_mod i.val (Δ + 1), ← Nat.div_add_mod j.val (Δ + 1), hij.2.1, hmod]

theorem reducible_cliqueUnion {Δ : ℕ} (hΔ : 1 ≤ Δ) (hn : Δ < n) :
    reducible (pottsWeight (cliqueUnion n Δ) (Δ + 1) 0)
      (pairStep (cliqueUnion n Δ) (Δ + 1) 0 0) := by
  let W := pottsWeight (cliqueUnion n Δ) (Δ + 1) 0
  let x := remainder n Δ 1
  let a : Fin (Δ + 1) := ⟨0, by omega⟩
  let b : Fin (Δ + 1) := ⟨1, by omega⟩
  let y := remainder n Δ (Equiv.swap a b)
  refine ⟨x, y, remainder_pos n Δ _, remainder_pos n Δ _, fun t => ?_⟩
  by_contra ht
  have key := steps_support (fun z => W z ≠ 0 ∧ ∀ i : Fin n, i.val < Δ + 1 → z i = x i)
    (fun z w hz hzw => by
      obtain ⟨k, hk⟩ := pairStep_support hzw
      exact ⟨(redraw_support hk).2,
        fun i hi => (frozen hn hz.1 hk i hi).trans (hz.2 i hi)⟩)
    ⟨(remainder_pos n Δ _).ne', fun _ _ => rfl⟩ t y ht
  have h0 := key.2 ⟨0, by omega⟩ (Nat.succ_pos Δ)
  have hx0 : x ⟨0, by omega⟩ = a := by
    apply Fin.ext; simp [x, a, remainder]
  have hy0 : y ⟨0, by omega⟩ = b := by
    have : (⟨0 % (Δ + 1), Nat.mod_lt _ (Nat.succ_pos Δ)⟩ : Fin (Δ + 1)) = a := by
      apply Fin.ext; simp [a]
    simp only [y, remainder, this, Equiv.swap_apply_left]
  rw [hx0, hy0] at h0
  exact absurd (congrArg Fin.val h0) (by simp [a, b])

end Forest.Frozen
