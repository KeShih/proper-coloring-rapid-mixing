import Proofs.EstParity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Est: walks of a blank and the parity row (§10, Lemma `count:repair`)

Section `sec:repair` of `paper/v4/main.tex`.  A blank at `v` is *blocked* if every color of
`L_v` occurs among the neighbours of `v`.  A walk `r = v₀, v₁, …, v_m` of the blank is recorded
by its list of steps `[v₁, …, v_m]`; performing its transpositions formally sends the content
at site `i` to the original content at `wpermAux r l i`.

The graph is given by an arbitrary neighbourhood function `nb`, so that the same statements
apply to the hard graph of any component.

* `blocked_iff_sum`: with `d_v ≤ ℓ_v`, a blank is blocked iff the tokens `2^c` at its
  neighbours sum to `∑_{a ∈ L_v} 2^a` (equation `eq:parity`, via `EstParity`).
* `evalX_rowOf_eq_zero_iff`: the same test is one ℚ-linear equation in the original token
  column, with the row `rowOf` depending only on the walk, the graph and the lists.
* `offProper_walk`: exchanges at blocked blanks keep the assignment proper off the blank and
  keep every color in its own list (no new monochromatic edge).
* `fill_proper`: an unblocked blank can be filled to a proper coloring.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est

variable {n : ℕ}

/-! ## The token permutation of a walk -/

/-- The blank starts at `a` and moves along the steps `l`.  The content at site `i` after the
exchanges is the original content at `wpermAux a l i`. -/
def wpermAux : Fin n → List (Fin n) → Equiv.Perm (Fin n)
  | _, [] => 1
  | a, b :: l => Equiv.swap a b * wpermAux b l

/-- The final position of the blank. -/
def wend : Fin n → List (Fin n) → Fin n
  | a, [] => a
  | _, b :: l => wend b l

@[simp] theorem wpermAux_nil (a : Fin n) : wpermAux a [] = 1 := rfl

@[simp] theorem wpermAux_cons (a b : Fin n) (l : List (Fin n)) :
    wpermAux a (b :: l) = Equiv.swap a b * wpermAux b l := rfl

@[simp] theorem wend_nil (a : Fin n) : wend a [] = a := rfl

@[simp] theorem wend_cons (a b : Fin n) (l : List (Fin n)) : wend a (b :: l) = wend b l := rfl

/-- The blank, originally at `a`, ends at `wend a l`. -/
theorem wpermAux_wend (a : Fin n) (l : List (Fin n)) : wpermAux a l (wend a l) = a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [wpermAux_cons, wend_cons, Equiv.Perm.mul_apply, ih]
    exact Equiv.swap_apply_right a b

theorem wend_append_single (a u : Fin n) (l : List (Fin n)) : wend a (l ++ [u]) = u := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.cons_append, wend_cons, ih]

theorem wpermAux_append_single (a u : Fin n) (l : List (Fin n)) :
    wpermAux a (l ++ [u]) = wpermAux a l * Equiv.swap (wend a l) u := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.cons_append, wpermAux_cons, ih, wpermAux_cons, wend_cons, mul_assoc]

theorem wend_mem {C : Finset (Fin n)} {a : Fin n} (ha : a ∈ C) {l : List (Fin n)}
    (hl : ∀ x ∈ l, x ∈ C) : wend a l ∈ C := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    rw [wend_cons]
    exact ih (hl b List.mem_cons_self) (fun x hx => hl x (List.mem_cons_of_mem b hx))

/-- The exchanges stay inside any set containing the walk. -/
theorem wpermAux_mem {C : Finset (Fin n)} {a : Fin n} (ha : a ∈ C) {l : List (Fin n)}
    (hl : ∀ x ∈ l, x ∈ C) {i : Fin n} (hi : i ∈ C) : wpermAux a l i ∈ C := by
  induction l generalizing a with
  | nil => simpa using hi
  | cons b l ih =>
    have hb : b ∈ C := hl b List.mem_cons_self
    have h' := ih hb (fun x hx => hl x (List.mem_cons_of_mem b hx))
    rw [wpermAux_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs
    · exact hb
    · exact ha
    · exact h'

/-- Sites off the walk are never touched. -/
theorem wpermAux_apply_of_notMem {C : Finset (Fin n)} {a : Fin n} (ha : a ∈ C)
    {l : List (Fin n)} (hl : ∀ x ∈ l, x ∈ C) {i : Fin n} (hi : i ∉ C) : wpermAux a l i = i := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have hb : b ∈ C := hl b List.mem_cons_self
    rw [wpermAux_cons, Equiv.Perm.mul_apply,
      ih hb (fun x hx => hl x (List.mem_cons_of_mem b hx))]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ ha)) (fun h => hi (h ▸ hb))

/-! ## Configurations along a walk -/

/-- The assignment after performing the exchanges of `l` on the original assignment `X`. -/
def cfg (X : Fin n → ℕ) (r : Fin n) (l : List (Fin n)) : Fin n → ℕ :=
  fun i => X (wpermAux r l i)

@[simp] theorem cfg_nil (X : Fin n → ℕ) (r : Fin n) : cfg X r [] = X := by
  funext i
  simp [cfg]

theorem cfg_append_single (X : Fin n → ℕ) (r u : Fin n) (l : List (Fin n)) :
    cfg X r (l ++ [u]) = fun i => cfg X r l (Equiv.swap (wend r l) u i) := by
  funext i
  simp only [cfg, wpermAux_append_single, Equiv.Perm.mul_apply]

/-- The original content of the start (the blank) sits at the end of the walk. -/
theorem cfg_wend (X : Fin n → ℕ) (r : Fin n) (l : List (Fin n)) :
    cfg X r l (wend r l) = X r := by
  simp only [cfg, wpermAux_wend]

/-- The original assignment is recovered from the final one and the walk. -/
theorem eq_of_cfg_eq {X X' : Fin n → ℕ} {r : Fin n} {l : List (Fin n)}
    (h : cfg X r l = cfg X' r l) : X = X' := by
  funext i
  have := congrFun h ((wpermAux r l).symm i)
  simpa [cfg] using this

/-! ## Blocked blanks and the parity test -/

/-- A blank at `v` is blocked if all colors of `L_v` occur among its neighbours. -/
def blockedAt (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ) (x : Fin n → ℕ)
    (v : Fin n) : Prop :=
  Lst v ⊆ (nb v).image x

/-- With `d_v ≤ ℓ_v`, a blocked blank forces a bijection between neighbours and `L_v`. -/
theorem blocked_iff_bij (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (x : Fin n → ℕ) (v : Fin n) (hcard : (nb v).card ≤ (Lst v).card) :
    blockedAt nb Lst x v ↔ (nb v).image x = Lst v ∧ Set.InjOn x (nb v) := by
  constructor
  · intro hsub
    have h1 : ((nb v).image x).card ≤ (nb v).card := Finset.card_image_le
    have h2 : (Lst v).card ≤ ((nb v).image x).card := Finset.card_le_card hsub
    have heq : Lst v = (nb v).image x :=
      Finset.eq_of_subset_of_card_le hsub (le_trans h1 hcard)
    refine ⟨heq.symm, ?_⟩
    exact Finset.card_image_iff.mp (le_antisymm h1 (le_trans hcard h2))
  · rintro ⟨himg, _⟩
    unfold blockedAt
    rw [himg]

/-- Equation `eq:parity`: a blank is blocked iff its neighbours' tokens sum to the list. -/
theorem blocked_iff_sum (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (x : Fin n → ℕ) (v : Fin n) (hcard : (nb v).card ≤ (Lst v).card) :
    blockedAt nb Lst x v ↔ ∑ j ∈ nb v, 2 ^ x j = ∑ a ∈ Lst v, 2 ^ a := by
  constructor
  · intro hb
    obtain ⟨himg, hinj⟩ := (blocked_iff_bij nb Lst x v hcard).mp hb
    rw [← himg, Finset.sum_image hinj]
  · intro hs
    obtain ⟨hinj, himg⟩ := injOn_and_image_of_sum_two_pow (nb v) x (Lst v) hcard hs
    exact (blocked_iff_bij nb Lst x v hcard).mpr ⟨himg, hinj⟩

/-! ## One linear equation per walk -/

/-- The augmented row of a walk: the original positions of the tokens now at the neighbours
of the final blank, and minus the binary code of the final list. -/
def rowOf (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ) (r : Fin n)
    (l : List (Fin n)) : (Fin n → ℚ) × ℚ :=
  (fun i => if i ∈ (nb (wend r l)).image (wpermAux r l) then 1 else 0,
    -∑ a ∈ Lst (wend r l), (2 : ℚ) ^ a)

/-- Pairing of a row with the original token column `(2^{X_i})_i` and the constant `1`. -/
def evalX (X : Fin n → ℕ) : ((Fin n → ℚ) × ℚ) →ₗ[ℚ] ℚ where
  toFun p := ∑ i, p.1 i * (2 : ℚ) ^ X i + p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

theorem evalX_apply (X : Fin n → ℕ) (p : (Fin n → ℚ) × ℚ) :
    evalX X p = ∑ i, p.1 i * (2 : ℚ) ^ X i + p.2 := rfl

theorem evalX_rowOf (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ) (X : Fin n → ℕ)
    (r : Fin n) (l : List (Fin n)) :
    evalX X (rowOf nb Lst r l)
      = (∑ j ∈ nb (wend r l), (2 : ℚ) ^ cfg X r l j) - ∑ a ∈ Lst (wend r l), (2 : ℚ) ^ a := by
  rw [evalX_apply, sub_eq_add_neg]
  congr 1
  simp only [rowOf, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_image (fun a _ b _ h => (wpermAux r l).injective h)]
  rfl

/-- **The parity test is linear.** -/
theorem evalX_rowOf_eq_zero_iff (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (X : Fin n → ℕ) (r : Fin n) (l : List (Fin n))
    (hcard : (nb (wend r l)).card ≤ (Lst (wend r l)).card) :
    evalX X (rowOf nb Lst r l) = 0 ↔ blockedAt nb Lst (cfg X r l) (wend r l) := by
  rw [evalX_rowOf, sub_eq_zero, blocked_iff_sum nb Lst _ _ hcard]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- The row never selects the blank's original position, and is supported in any set closed
under the neighbourhood map that contains the walk. -/
theorem rowOf_fst_start (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    (hirr : ∀ i, i ∉ nb i) (r : Fin n) (l : List (Fin n)) :
    (rowOf nb Lst r l).1 r = 0 := by
  simp only [rowOf]
  rw [if_neg]
  intro h
  obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp h
  have hj' : j = wend r l := by
    apply (wpermAux r l).injective
    rw [hjr, wpermAux_wend]
  exact hirr _ (hj' ▸ hj)

theorem rowOf_fst_notMem (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ)
    {C : Finset (Fin n)} (hclos : ∀ v ∈ C, nb v ⊆ C) {r : Fin n} (hr : r ∈ C)
    {l : List (Fin n)} (hl : ∀ x ∈ l, x ∈ C) {i : Fin n} (hi : i ∉ C) :
    (rowOf nb Lst r l).1 i = 0 := by
  simp only [rowOf]
  rw [if_neg]
  intro h
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
  have hjC : j ∈ C := hclos _ (wend_mem hr hl) hj
  exact hi (hji ▸ wpermAux_mem hr hl hjC)

/-! ## Walks -/

/-- `l` lists the steps of a walk from `r` inside `C` along `nb`. -/
def IsWalk (nb : Fin n → Finset (Fin n)) (C : Finset (Fin n)) (r : Fin n)
    (l : List (Fin n)) : Prop :=
  (∀ x ∈ l, x ∈ C) ∧ List.IsChain (fun a b => b ∈ nb a) (r :: l)

theorem isWalk_nil (nb : Fin n → Finset (Fin n)) (C : Finset (Fin n)) (r : Fin n) :
    IsWalk nb C r [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, List.isChain_singleton r⟩

theorem getLast?_cons_eq_wend (a : Fin n) (l : List (Fin n)) :
    (a :: l).getLast? = some (wend a l) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [wend_cons, ← ih b]
    simp

theorem isWalk_append_single {nb : Fin n → Finset (Fin n)} {C : Finset (Fin n)} {r : Fin n}
    {l : List (Fin n)} {u : Fin n} :
    IsWalk nb C r (l ++ [u]) ↔ IsWalk nb C r l ∧ u ∈ C ∧ u ∈ nb (wend r l) := by
  unfold IsWalk
  rw [← List.cons_append, List.isChain_append]
  simp only [List.mem_append, List.mem_singleton, getLast?_cons_eq_wend, List.head?_cons,
    Option.mem_def, Option.some.injEq, forall_eq', List.isChain_singleton, true_and]
  constructor
  · rintro ⟨hmem, hch, hu⟩
    exact ⟨⟨fun x hx => hmem x (Or.inl hx), hch⟩, hmem u (Or.inr rfl), hu⟩
  · rintro ⟨⟨hmem, hch⟩, huC, hu⟩
    refine ⟨fun x hx => ?_, hch, hu⟩
    rcases hx with hx | hx
    · exact hmem x hx
    · exact hx ▸ huC

theorem isWalk_take {nb : Fin n → Finset (Fin n)} {C : Finset (Fin n)} {r : Fin n}
    {l : List (Fin n)} (hl : IsWalk nb C r l) (k : ℕ) : IsWalk nb C r (l.take k) := by
  refine ⟨fun x hx => hl.1 x (List.mem_of_mem_take hx), ?_⟩
  have := hl.2.take (k + 1)
  rwa [List.take_succ_cons] at this

/-- All walks from `r` inside `C` with at most `m` steps. -/
def walksFrom (nb : Fin n → Finset (Fin n)) (C : Finset (Fin n)) (r : Fin n) (m : ℕ) :
    Finset (List (Fin n)) :=
  ((Finset.range (m + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin n)).image List.ofFn).filter (IsWalk nb C r)

theorem mem_walksFrom {nb : Fin n → Finset (Fin n)} {C : Finset (Fin n)} {r : Fin n} {m : ℕ}
    {l : List (Fin n)} : l ∈ walksFrom nb C r m ↔ l.length ≤ m ∧ IsWalk nb C r l := by
  unfold walksFrom
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨k, hk, hl⟩, hw⟩
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨?_, hw⟩
    rw [List.length_ofFn]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  · rintro ⟨hlen, hw⟩
    refine ⟨⟨l.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), ?_⟩, hw⟩
    exact Finset.mem_image.mpr ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩

/-! ## Exchanges at blocked blanks create no conflicts -/

/-- `x` is a proper list coloring of `C` except at the blank `b`. -/
def OffProper (nb : Fin n → Finset (Fin n)) (Lst : Fin n → Finset ℕ) (C : Finset (Fin n))
    (x : Fin n → ℕ) (b : Fin n) : Prop :=
  (∀ i ∈ C, i ≠ b → x i ∈ Lst i) ∧ ∀ i ∈ C, ∀ j ∈ nb i, i ≠ b → j ≠ b → x i ≠ x j

/-- Moving a blocked blank to any neighbour creates no new monochromatic edge. -/
theorem offProper_swap {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} (hsym : ∀ i j, j ∈ nb i → i ∈ nb j) (hirr : ∀ i, i ∉ nb i)
    {x : Fin n → ℕ} {v u : Fin n} (hP : OffProper nb Lst C x v)
    (hbij : (nb v).image x = Lst v ∧ Set.InjOn x (nb v)) (hu : u ∈ nb v) :
    OffProper nb Lst C (fun i => x (Equiv.swap v u i)) u := by
  have huv : u ≠ v := fun h => hirr v (h ▸ hu)
  have hval : ∀ i, i ≠ v → i ≠ u → x (Equiv.swap v u i) = x i := fun i h1 h2 => by
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨fun i hi hiu => ?_, fun i hi j hj hiu hju => ?_⟩ <;> dsimp only
  · by_cases hiv : i = v
    · subst hiv
      rw [Equiv.swap_apply_left, ← hbij.1]
      exact Finset.mem_image_of_mem x hu
    · rw [hval i hiv hiu]
      exact hP.1 i hi hiv
  · by_cases hiv : i = v
    · subst hiv
      have hjv : j ≠ i := fun h => hirr i (h ▸ hj)
      rw [Equiv.swap_apply_left, hval j hjv hju]
      intro h
      exact hju (hbij.2 hu hj h).symm
    · by_cases hjv : j = v
      · subst hjv
        have hij : i ∈ nb j := hsym i j hj
        rw [hval i hiv hiu, Equiv.swap_apply_left]
        intro h
        exact hiu (hbij.2 hij hu h)
      · rw [hval i hiv hiu, hval j hjv hju]
        exact hP.2 i hi j hj hiv hjv

/-- An unblocked blank is filled by a missing color, giving a proper list coloring. -/
theorem fill_proper {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} (hsym : ∀ i j, j ∈ nb i → i ∈ nb j) (hirr : ∀ i, i ∉ nb i)
    {x : Fin n → ℕ} {v : Fin n} (hP : OffProper nb Lst C x v) {c : ℕ} (hc : c ∈ Lst v)
    (hcn : c ∉ (nb v).image x) :
    (∀ i ∈ C, Function.update x v c i ∈ Lst i) ∧
      ∀ i ∈ C, ∀ j ∈ nb i, Function.update x v c i ≠ Function.update x v c j := by
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · by_cases hiv : i = v
    · subst hiv
      rw [Function.update_self]
      exact hc
    · rw [Function.update_of_ne hiv]
      exact hP.1 i hi hiv
  · by_cases hiv : i = v
    · subst hiv
      have hjv : j ≠ i := fun h => hirr i (h ▸ hj)
      rw [Function.update_self, Function.update_of_ne hjv]
      intro h
      exact hcn (h ▸ Finset.mem_image_of_mem x hj)
    · by_cases hjv : j = v
      · subst hjv
        have hij : i ∈ nb j := hsym i j hj
        rw [Function.update_of_ne hiv, Function.update_self]
        intro h
        exact hcn (h ▸ Finset.mem_image_of_mem x hij)
      · rw [Function.update_of_ne hiv, Function.update_of_ne hjv]
        exact hP.2 i hi j hj hiv hjv

/-- **Exchanges along a walk whose proper prefixes are all blocked keep the assignment proper
off the blank.** -/
theorem offProper_walk {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} (hsym : ∀ i j, j ∈ nb i → i ∈ nb j) (hirr : ∀ i, i ∉ nb i)
    (hcard : ∀ v ∈ C, (nb v).card ≤ (Lst v).card) {r : Fin n} (hr : r ∈ C)
    {X : Fin n → ℕ} (hX : OffProper nb Lst C X r) (l : List (Fin n)) :
    IsWalk nb C r l →
      (∀ k < l.length, blockedAt nb Lst (cfg X r (l.take k)) (wend r (l.take k))) →
        OffProper nb Lst C (cfg X r l) (wend r l) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    simpa using hX
  | append_singleton l u ih =>
    intro hw hblk
    obtain ⟨hwl, _, hu⟩ := isWalk_append_single.mp hw
    have hpre : ∀ k < l.length, blockedAt nb Lst (cfg X r (l.take k)) (wend r (l.take k)) := by
      intro k hk
      have h := hblk k (by rw [List.length_append]; omega)
      rwa [List.take_append_of_le_length (le_of_lt hk)] at h
    have hP := ih hwl hpre
    have hlast : blockedAt nb Lst (cfg X r l) (wend r l) := by
      have h := hblk l.length (by rw [List.length_append, List.length_singleton]; omega)
      rwa [List.take_append_of_le_length le_rfl, List.take_length] at h
    have hvC : wend r l ∈ C := wend_mem hr hwl.1
    have hbij := (blocked_iff_bij nb Lst _ _ (hcard _ hvC)).mp hlast
    rw [cfg_append_single, wend_append_single]
    exact offProper_swap hsym hirr hP hbij hu

end Forest.Est
