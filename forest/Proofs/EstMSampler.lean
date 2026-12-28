import Proofs.EstMCount
import Proofs.EstDrawPT

/-!
# Est: one sampler step on lists, read by the same coins as `Setup.step`

The target step `Setup.step γ x` (`Targets/Estimator.lean`) acts on states `Fin s.g.n → ℕ`.
Here it is mirrored, line by line, on states `List ℕ` (the image `List.ofFn x`) over a concrete
context `Ctx` (`ctxOf s γ`), and

* `cStep_run`, `cRefresh_run`: on every coin word, the concrete step returns `List.ofFn` of the
  target's result and the same remaining coins (in particular the coins are read in the same
  order: the hold coin; two label indices; one enable flag per eligible site in increasing
  order, `pure true` on a site carrying its own blank; one flag per displaying edge in
  lexicographic order; one orientation coin per eligible site in increasing order);
* `cStep_ptd`, `cRefresh_ptd`: the concrete step is a polynomial-time family of draws (`PTD`),
  on every context and every state (no size hypothesis);
* `ctxOf_spec`: the fields of `ctxOf s γ` are the list images of the target objects;
  `cEligible_spec`, `cEdgesE_spec`, `cFlipSet_spec`: the concrete eligible sites, displaying
  edges and flip set are the sorted lists of the target's (`vlist`, resp. the image of
  `E.sort (Prod.Lex …)`); `ms_select_spec`: selections over mapped lists read the same coins;
* `ms_step_shape`: a successful step keeps the length of the state and only writes labels of
  the context (an invariant for iterating the step).

The selections are concrete `List.filterM` over the concrete sorted lists (the body of
`select`, without the final `toFinset`); flip sets are computed by breadth-first search over
the imposed edges, `|A|` rounds inside the eligible list `A`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.BitLib

/-! ## The context -/

/-- The context of one step: ((active edges, parsed lists, remainder),
(labels, `names.sup id`, blank weight, `r`), factor table on the active edges). -/
abbrev Ctx :=
  (List (ℕ × ℕ) × List (List ℕ) × List ℕ) × (List ℕ × ℕ × ℚ × ℕ) × List ((ℕ × ℕ) × ℚ)

def ms_act (c : Ctx) : List (ℕ × ℕ) := c.1.1
def ms_lists (c : Ctx) : List (List ℕ) := c.1.2.1
def ms_rem (c : Ctx) : List ℕ := c.1.2.2
def ms_labels (c : Ctx) : List ℕ := c.2.1.1
def ms_top (c : Ctx) : ℕ := c.2.1.2.1
def ms_lam (c : Ctx) : ℚ := c.2.1.2.2.1
def ms_r (c : Ctx) : ℕ := c.2.1.2.2.2
def ms_gamT (c : Ctx) : List ((ℕ × ℕ) × ℚ) := c.2.2

/-- Lookup in a factor table, `0` if absent. -/
def ms_gam (T : List ((ℕ × ℕ) × ℚ)) (e : ℕ × ℕ) : ℚ :=
  ((T.find? fun p => decide (p.1 = e)).map Prod.snd).getD 0

/-- A factor function on pairs of naturals, `0` off the vertex range. -/
def ms_gamN (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) (e : ℕ × ℕ) : ℚ :=
  if h : e.1 < s.g.n ∧ e.2 < s.g.n then γ ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ else 0

/-- The concrete context of a setup and a factor function. -/
def ctxOf (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ) : Ctx :=
  ((cActive (cdata s), cLists (cdata s), vlist s.remainder),
    (s.labels, s.names.sup id, s.blankWeight, s.r),
    (cActive (cdata s)).map fun e => (e, ms_gamN s γ e))

/-! ## The concrete step -/

/-- The blank label of vertex `i`. -/
def ms_blank (c : Ctx) (i : ℕ) : ℕ := ms_top c + 1 + i

/-- The eligible sites, increasing. -/
def cEligible (c : Ctx) (xs : List ℕ) (a b : ℕ) : List ℕ :=
  (ms_rem c).filter fun i => decide (xs.getD i 0 = a) || decide (xs.getD i 0 = b)

/-- The active edges inside the eligible sites displaying two different labels,
lexicographically increasing. -/
def cEdgesE (c : Ctx) (xs : List ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  (ms_act c).filter fun e => decide (e.1 ∈ cEligible c xs a b) &&
    decide (e.2 ∈ cEligible c xs a b) && !decide (xs.getD e.1 0 = xs.getD e.2 0)

/-- One round of breadth-first search inside `A` along the edges `I`. -/
def ms_expand (I : List (ℕ × ℕ)) (A B : List ℕ) : List ℕ :=
  A.filter fun u => decide (u ∈ B) ||
    B.any fun w => decide ((w, u) ∈ I) || decide ((u, w) ∈ I)

/-- The ball of radius `k` around `v`. -/
def ms_ball (I : List (ℕ × ℕ)) (A : List ℕ) (v k : ℕ) : List ℕ := (ms_expand I A)^[k] [v]

/-- The component of `v` inside `A` under the edges `I`, as a sublist of `A`. -/
def ms_comp (I : List (ℕ × ℕ)) (A : List ℕ) (v : ℕ) : List ℕ :=
  A.filter fun u => decide (u ∈ ms_ball I A v A.length)

/-- The test that a component `C` is flipped: a tree, admissible after the exchange, and its
least vertex is oriented. -/
def ms_good (c : Ctx) (xs : List ℕ) (a b : ℕ) (en ori : List ℕ) (I : List (ℕ × ℕ))
    (C : List ℕ) : Bool :=
  decide ((I.filter fun e => decide (e.1 ∈ C) && decide (e.2 ∈ C)).length + 1 = C.length) &&
  C.all (fun i => decide (exchange a b (xs.getD i 0) ∈ (ms_lists c).getD i []) ||
      (decide (exchange a b (xs.getD i 0) = ms_blank c i) && decide (i ∈ en))) &&
  C.any (fun i => decide (i ∈ ori) && C.all fun j => decide (i ≤ j))

/-- The flipped sites, increasing. -/
def cFlipSet (c : Ctx) (xs : List ℕ) (a b : ℕ) (en ori : List ℕ) (I : List (ℕ × ℕ)) :
    List ℕ :=
  (cEligible c xs a b).filter fun u =>
    ms_good c xs a b en ori I (ms_comp I (cEligible c xs a b) u)

/-- Exchange the labels on the sites in `F`. -/
def ms_apply (xs : List ℕ) (a b : ℕ) (F : List ℕ) : List ℕ :=
  (List.range xs.length).map fun i =>
    if i ∈ F then exchange a b (xs.getD i 0) else xs.getD i 0

/-- The enable flag of site `i`. -/
def ms_enable (c : Ctx) (xs : List ℕ) (i : ℕ) : Draw Bool :=
  if xs.getD i 0 = ms_blank c i then pure true else Estimator.flag (ms_lam c)

/-- The concrete `refresh`. -/
def cRefresh (c : Ctx) (xs : List ℕ) (a b : ℕ) : Draw (List ℕ) :=
  if a = b then pure xs else
    (cEligible c xs a b).filterM (ms_enable c xs) >>= fun en =>
    (cEdgesE c xs a b).filterM (fun e => Estimator.flag (1 - ms_gam (ms_gamT c) e)) >>= fun im =>
    (cEligible c xs a b).filterM (fun _ => Estimator.toss) >>= fun ori =>
    pure (ms_apply xs a b (cFlipSet c xs a b en ori im))

/-- The concrete `step`. -/
def cStep (c : Ctx) (xs : List ℕ) : Draw (List ℕ) :=
  Estimator.toss >>= fun move => if !move then pure xs else
    Estimator.bits (ms_r c) >>= fun a => Estimator.bits (ms_r c) >>= fun b =>
      if ((ms_labels c)[a]?.isSome && (ms_labels c)[b]?.isSome) = true
      then cRefresh c xs ((ms_labels c).getD a 0) ((ms_labels c).getD b 0)
      else pure xs

/-! ## The context of a setup -/

/-- Pairs of vertices as pairs of naturals. -/
def ms_φ {n : ℕ} (e : Fin n × Fin n) : ℕ × ℕ := (e.1.val, e.2.val)

theorem ms_φ_inj {n : ℕ} : Function.Injective (ms_φ (n := n)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [ms_φ, Prod.mk.injEq] at h
  rw [Fin.ext h.1, Fin.ext h.2]

theorem ms_find_map (g : ℕ × ℕ → ℚ) (e : ℕ × ℕ) :
    ∀ l : List (ℕ × ℕ), e ∈ l → ms_gam (l.map fun e => (e, g e)) e = g e := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons e' l ih =>
    intro h
    by_cases he : e' = e
    · subst he
      simp [ms_gam]
    · have h' : e ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm he
        · exact h
      have := ih h'
      unfold ms_gam at this ⊢
      rw [List.map_cons, List.find?_cons_of_neg (by simpa using he)]
      exact this

section Spec
variable (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)

@[simp] theorem ms_act_ctxOf : ms_act (ctxOf s γ) = cActive (cdata s) := rfl
@[simp] theorem ms_lists_ctxOf : ms_lists (ctxOf s γ) = parsedLists s.g := rfl
@[simp] theorem ms_rem_ctxOf : ms_rem (ctxOf s γ) = vlist s.remainder := rfl
@[simp] theorem ms_labels_ctxOf : ms_labels (ctxOf s γ) = s.labels := rfl
@[simp] theorem ms_top_ctxOf : ms_top (ctxOf s γ) = s.names.sup id := rfl
@[simp] theorem ms_lam_ctxOf : ms_lam (ctxOf s γ) = s.blankWeight := rfl
@[simp] theorem ms_r_ctxOf : ms_r (ctxOf s γ) = s.r := rfl

theorem ms_gam_ctxOf (e : Fin s.g.n × Fin s.g.n) (he : e ∈ s.g.activeEdges) :
    ms_gam (ms_gamT (ctxOf s γ)) (ms_φ e) = γ e.1 e.2 := by
  have hm : ms_φ e ∈ cActive (cdata s) := (mem_cActive s _ _).mpr ⟨e.1.2, e.2.2, he⟩
  show ms_gam ((cActive (cdata s)).map fun e => (e, ms_gamN s γ e)) (ms_φ e) = _
  rw [ms_find_map _ _ _ hm]
  unfold ms_gamN ms_φ
  rw [dif_pos ⟨e.1.2, e.2.2⟩]

theorem ms_lists_getD (i : Fin s.g.n) :
    (ms_lists (ctxOf s γ)).getD i.val [] = (s.g.L i).sort (· ≤ ·) := by
  rw [ms_lists_ctxOf, List.getD_eq_getElem?_getD, getElem?_parsedLists]
  rfl

theorem ms_blank_ctxOf (i : Fin s.g.n) : ms_blank (ctxOf s γ) i.val = s.blank i := rfl

/-- **The context of a setup.** Its fields are the list images of the target objects. -/
theorem ctxOf_spec :
    (∀ i j : ℕ, (i, j) ∈ ms_act (ctxOf s γ) ↔
      ∃ (hi : i < s.g.n) (hj : j < s.g.n), (⟨i, hi⟩, ⟨j, hj⟩) ∈ s.g.activeEdges) ∧
    (∀ i : Fin s.g.n, (ms_lists (ctxOf s γ)).getD i.val [] = (s.g.L i).sort (· ≤ ·)) ∧
    ms_rem (ctxOf s γ) = vlist s.remainder ∧ ms_labels (ctxOf s γ) = s.labels ∧
    ms_top (ctxOf s γ) = s.names.sup id ∧ ms_lam (ctxOf s γ) = s.blankWeight ∧
    ms_r (ctxOf s γ) = s.r ∧
    (∀ i : Fin s.g.n, ms_blank (ctxOf s γ) i.val = s.blank i) ∧
    (∀ e ∈ s.g.activeEdges, ms_gam (ms_gamT (ctxOf s γ)) (e.1.val, e.2.val) = γ e.1 e.2) :=
  ⟨fun i j => mem_cActive s i j, ms_lists_getD s γ, rfl, rfl, rfl, rfl, rfl,
    ms_blank_ctxOf s γ, fun e he => ms_gam_ctxOf s γ e he⟩

end Spec


/-! ## Selections over mapped lists -/

theorem ms_filterAuxM_map {β γ : Type} (f : β → γ) (p : β → Draw Bool) (p' : γ → Draw Bool) :
    ∀ l : List β, (∀ b ∈ l, ∀ w, (p' (f b)).run w = (p b).run w) → ∀ (acc : List β) (w : Bit.Bits),
      (List.filterAuxM p' (l.map f) (acc.map f)).run w =
        ((List.filterAuxM p l acc).run w).map (fun q => (q.1.map f, q.2)) := by
  intro l
  induction l with
  | nil => intro _ acc w; rfl
  | cons b l ih =>
    intro hp acc w
    rw [List.map_cons, List.filterAuxM.eq_2, List.filterAuxM.eq_2, dp_bind_run, dp_bind_run,
      hp b List.mem_cons_self w]
    cases (p b).run w with
    | none => rfl
    | some q =>
      obtain ⟨t, w'⟩ := q
      have e : (bif t then f b :: acc.map f else acc.map f) = (bif t then b :: acc else acc).map f := by
        cases t <;> rfl
      show (List.filterAuxM p' (l.map f) (bif t then f b :: acc.map f else acc.map f)).run w' = _
      rw [e]
      exact ih (fun b' hb' w => hp b' (List.mem_cons_of_mem _ hb') w) _ w'

/-- A selection over a mapped list reads the same coins and returns the mapped list. -/
theorem ms_filterM_map {β γ : Type} (f : β → γ) (p : β → Draw Bool) (p' : γ → Draw Bool)
    (l : List β) (hp : ∀ b ∈ l, ∀ w, (p' (f b)).run w = (p b).run w) (w : Bit.Bits) :
    ((l.map f).filterM p').run w = ((l.filterM p).run w).map (fun q => (q.1.map f, q.2)) := by
  show (List.filterAuxM p' (l.map f) [] >>= fun as => (pure as.reverse : Draw (List γ))).run w =
    ((List.filterAuxM p l [] >>= fun as => (pure as.reverse : Draw (List β))).run w).map _
  have h := ms_filterAuxM_map f p p' l hp [] w
  rw [List.map_nil] at h
  rw [dp_bind_run, dp_bind_run, h]
  cases (List.filterAuxM p l []).run w with
  | none => rfl
  | some q =>
    show some ((q.1.map f).reverse, q.2) = some ((q.1.reverse).map f, q.2)
    rw [List.map_reverse]

theorem ms_filterAuxM_sub {β : Type} (p : β → Draw Bool) :
    ∀ (l acc : List β) (w : Bit.Bits) (ys : List β) (w' : Bit.Bits),
      (List.filterAuxM p l acc).run w = some (ys, w') → ys.reverse.Sublist (acc.reverse ++ l) := by
  intro l
  induction l with
  | nil =>
    intro acc w ys w' h
    have h' : (some (acc, w) : Option (List β × Bit.Bits)) = some (ys, w') := h
    cases h'
    simp
  | cons b l ih =>
    intro acc w ys w' h
    rw [List.filterAuxM.eq_2] at h
    obtain ⟨t, w1, _, h2⟩ := dp_bind_some h
    have h3 := ih _ w1 ys w' h2
    cases t
    · exact h3.trans ((List.sublist_cons_self b l).append_left acc.reverse)
    · simpa using h3

/-- The selected entries form a sublist. -/
theorem ms_filterM_sub {β : Type} (p : β → Draw Bool) (l : List β) (w : Bit.Bits) (ys : List β)
    (w' : Bit.Bits) (h : (l.filterM p).run w = some (ys, w')) : ys.Sublist l := by
  have h0 : (List.filterAuxM p l [] >>= fun as => (pure as.reverse : Draw (List β))).run w =
      some (ys, w') := h
  obtain ⟨zs, w1, h1, h2⟩ := dp_bind_some h0
  have h2' : (some (zs.reverse, w1) : Option (List β × Bit.Bits)) = some (ys, w') := h2
  cases h2'
  simpa using ms_filterAuxM_sub p l [] w zs _ h1

/-- Runs of binds, related through a map of the intermediate results. -/
theorem ms_bind_run {α α' β β' : Type} {m : Draw α} {m' : Draw α'} {k : α → Draw β}
    {k' : α' → Draw β'} (f : α → α') (g : β × Bit.Bits → β' × Bit.Bits) (P : α → Prop) (w : Bit.Bits)
    (hm : m'.run w = (m.run w).map (fun q => (f q.1, q.2)))
    (hP : ∀ a w', m.run w = some (a, w') → P a)
    (hk : ∀ a w', P a → (k' (f a)).run w' = ((k a).run w').map g) :
    (m' >>= k').run w = ((m >>= k).run w).map g := by
  rw [dp_bind_run, dp_bind_run, hm]
  cases h : m.run w with
  | none => rfl
  | some q => exact hk q.1 q.2 (hP q.1 q.2 h)

theorem ms_bind_same {α β β' : Type} {m : Draw α} {k : α → Draw β} {k' : α → Draw β'}
    (g : β × Bit.Bits → β' × Bit.Bits) (w : Bit.Bits) (hk : ∀ a w', (k' a).run w' = ((k a).run w').map g) :
    (m >>= k').run w = ((m >>= k).run w).map g := by
  rw [dp_bind_run, dp_bind_run]
  cases m.run w with
  | none => rfl
  | some q => exact hk q.1 q.2

/-- `toFinset` with the decidable equality used inside `select`. -/
def ms_toF {β : Type} (l : List β) : Finset β := l.toFinset

theorem ms_mem_toF {β : Type} (l : List β) (a : β) : a ∈ ms_toF l ↔ a ∈ l := List.mem_toFinset

theorem ms_select_bind {β γ' : Type} (l : List β) (p : β → Draw Bool) (k : Finset β → Draw γ') :
    (select l p >>= k) = (l.filterM p >>= fun ys => k (ms_toF ys)) := by
  unfold select ms_toF
  rw [bind_assoc]
  simp only [pure_bind]

/-- **Selections.** A selection over a mapped list reads exactly the coins of the target's
`select` over the original list, and returns the mapped list of the same selected entries
whose `toFinset` the target returns. -/
theorem ms_select_spec {β γ' : Type} (f : β → γ') (p : β → Draw Bool) (p' : γ' → Draw Bool)
    (l : List β) (hp : ∀ b ∈ l, ∀ w, (p' (f b)).run w = (p b).run w) (w : Bit.Bits) :
    ((l.map f).filterM p').run w = ((l.filterM p).run w).map (fun q => (q.1.map f, q.2)) ∧
      (select l p).run w = ((l.filterM p).run w).map (fun q => (ms_toF q.1, q.2)) := by
  refine ⟨ms_filterM_map f p p' l hp w, ?_⟩
  show (l.filterM p >>= fun ys => (pure (ms_toF ys) : Draw (Finset β))).run w = _
  rw [dp_bind_run]
  cases (l.filterM p).run w <;> rfl

/-! ## Breadth-first search -/

/-- Adjacency along a list of edges. -/
def ms_adj (I : List (ℕ × ℕ)) (u w : ℕ) : Prop := (u, w) ∈ I ∨ (w, u) ∈ I

theorem ms_mem_expand (I : List (ℕ × ℕ)) (A B : List ℕ) (u : ℕ) :
    u ∈ ms_expand I A B ↔ u ∈ A ∧ (u ∈ B ∨ ∃ w ∈ B, ms_adj I w u) := by
  unfold ms_expand ms_adj
  simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]

theorem ms_expand_mono (I : List (ℕ × ℕ)) (A : List ℕ) {B B' : List ℕ}
    (h : ∀ u ∈ B, u ∈ B') : ∀ u ∈ ms_expand I A B, u ∈ ms_expand I A B' := by
  intro u hu
  rw [ms_mem_expand] at hu ⊢
  refine ⟨hu.1, ?_⟩
  rcases hu.2 with h1 | ⟨w, hw, hwu⟩
  · exact Or.inl (h u h1)
  · exact Or.inr ⟨w, h w hw, hwu⟩

section BFS
variable (I : List (ℕ × ℕ)) (A : List ℕ) (v : ℕ)

theorem ms_ball_zero : ms_ball I A v 0 = [v] := rfl

theorem ms_ball_succ (k : ℕ) : ms_ball I A v (k + 1) = ms_expand I A (ms_ball I A v k) :=
  Function.iterate_succ_apply' _ _ _

theorem ms_ball_sub (hv : v ∈ A) (k : ℕ) : ∀ u ∈ ms_ball I A v k, u ∈ A := by
  cases k with
  | zero =>
    intro u hu
    rw [ms_ball_zero, List.mem_singleton] at hu
    rw [hu]; exact hv
  | succ k =>
    intro u hu
    rw [ms_ball_succ, ms_mem_expand] at hu
    exact hu.1

theorem ms_ball_le_succ (hv : v ∈ A) (k : ℕ) :
    ∀ u ∈ ms_ball I A v k, u ∈ ms_ball I A v (k + 1) := by
  intro u hu
  rw [ms_ball_succ, ms_mem_expand]
  exact ⟨ms_ball_sub I A v hv k u hu, Or.inl hu⟩

theorem ms_ball_mono (hv : v ∈ A) {k m : ℕ} (h : k ≤ m) :
    ∀ u ∈ ms_ball I A v k, u ∈ ms_ball I A v m := by
  induction m, h using Nat.le_induction with
  | base => exact fun u hu => hu
  | succ m _ ih => exact fun u hu => ms_ball_le_succ I A v hv m u (ih u hu)

theorem ms_ball_reach (k : ℕ) :
    ∀ u ∈ ms_ball I A v k, Relation.ReflTransGen (ms_adj I) v u := by
  induction k with
  | zero =>
    intro u hu
    rw [ms_ball_zero, List.mem_singleton] at hu
    rw [hu]
  | succ k ih =>
    intro u hu
    rw [ms_ball_succ, ms_mem_expand] at hu
    rcases hu.2 with h | ⟨w, hw, hwu⟩
    · exact ih u h
    · exact (ih w hw).tail hwu

theorem ms_reach_ball (hI : ∀ e ∈ I, e.1 ∈ A ∧ e.2 ∈ A) {u : ℕ}
    (h : Relation.ReflTransGen (ms_adj I) v u) : ∃ k, u ∈ ms_ball I A v k := by
  induction h with
  | refl => exact ⟨0, by rw [ms_ball_zero]; exact List.mem_singleton_self _⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [ms_ball_succ, ms_mem_expand]
    refine ⟨?_, Or.inr ⟨_, hk, hbc⟩⟩
    rcases hbc with h | h
    · exact (hI _ h).2
    · exact (hI _ h).1

theorem ms_ball_stable (hv : v ∈ A) : ∀ k,
    (∀ m, ∀ u ∈ ms_ball I A v m, u ∈ ms_ball I A v k) ∨
      k + 1 ≤ (ms_ball I A v k).toFinset.card := by
  intro k
  induction k with
  | zero =>
    right
    rw [ms_ball_zero]
    simp
  | succ k ih =>
    rcases ih with h | h
    · left
      intro m u hu
      exact ms_ball_le_succ I A v hv k u (h m u hu)
    · by_cases hs : ∀ u ∈ ms_ball I A v (k + 1), u ∈ ms_ball I A v k
      · left
        have key : ∀ m, ∀ u ∈ ms_ball I A v m, u ∈ ms_ball I A v k := by
          intro m
          induction m with
          | zero => exact ms_ball_mono I A v hv (Nat.zero_le k)
          | succ m ihm =>
            intro u hu
            rw [ms_ball_succ] at hu
            exact hs u (by rw [ms_ball_succ]; exact ms_expand_mono I A ihm u hu)
        intro m u hu
        exact ms_ball_le_succ I A v hv k u (key m u hu)
      · right
        push Not at hs
        obtain ⟨u, hu1, hu2⟩ := hs
        have hss : (ms_ball I A v k).toFinset ⊂ (ms_ball I A v (k + 1)).toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u, List.mem_toFinset.mpr hu1, fun h => hu2 (List.mem_toFinset.mp h)⟩
          · intro y hy
            rw [List.mem_toFinset] at hy ⊢
            exact ms_ball_le_succ I A v hv k y hy
        have := Finset.card_lt_card hss
        omega

theorem ms_ball_all (hv : v ∈ A) (m : ℕ) :
    ∀ u ∈ ms_ball I A v m, u ∈ ms_ball I A v A.length := by
  rcases ms_ball_stable I A v hv A.length with h | h
  · exact h m
  · exfalso
    have h1 : (ms_ball I A v A.length).toFinset ⊆ A.toFinset := fun y hy =>
      List.mem_toFinset.mpr (ms_ball_sub I A v hv _ y (List.mem_toFinset.mp hy))
    have h2 := Finset.card_le_card h1
    have h3 := List.toFinset_card_le A
    omega

/-- **The component computed by search.** -/
theorem ms_mem_comp (hv : v ∈ A) (hI : ∀ e ∈ I, e.1 ∈ A ∧ e.2 ∈ A) (u : ℕ) :
    u ∈ ms_comp I A v ↔ u ∈ A ∧ Relation.ReflTransGen (ms_adj I) v u := by
  unfold ms_comp
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨hu, hb⟩
    exact ⟨hu, ms_ball_reach I A v _ u hb⟩
  · rintro ⟨hu, hr⟩
    obtain ⟨k, hk⟩ := ms_reach_ball I A v hI hr
    exact ⟨hu, ms_ball_all I A v hv k u hk⟩

end BFS


/-! ## Concrete lists versus the target's sorted lists -/

theorem ms_getD_ofFn {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : (List.ofFn x).getD i.val 0 = x i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem ms_getD_ofFn' {n : ℕ} (x : Fin n → ℕ) {u : ℕ} (hu : u < n) :
    (List.ofFn x).getD u 0 = x ⟨u, hu⟩ :=
  ms_getD_ofFn x ⟨u, hu⟩

theorem ms_mem_map_val {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    i.val ∈ l.map Fin.val ↔ i ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, e⟩
    rwa [← Fin.ext e]
  · intro h
    exact ⟨i, h, rfl⟩

theorem ms_mem_map_φ {n : ℕ} (l : List (Fin n × Fin n)) (e : Fin n × Fin n) :
    ms_φ e ∈ l.map ms_φ ↔ e ∈ l := by
  constructor
  · intro h
    obtain ⟨e', he', h'⟩ := List.mem_map.mp h
    rwa [← ms_φ_inj h']
  · intro h
    exact List.mem_map_of_mem h

/-- Strict lexicographic order on pairs of naturals. -/
def ms_lexLt (e f : ℕ × ℕ) : Prop := e.1 < f.1 ∨ (e.1 = f.1 ∧ e.2 < f.2)

theorem ms_lexLt_ne {e f : ℕ × ℕ} (h : ms_lexLt e f) : e ≠ f := by
  rintro rfl
  rcases h with h | h
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h.2

theorem ms_lexLt_asymm {e f : ℕ × ℕ} (h : ms_lexLt e f) (h' : ms_lexLt f e) : False := by
  unfold ms_lexLt at h h'
  omega

section Refine
variable (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)

/-- **Eligible sites.** -/
theorem cEligible_spec (x : Fin s.g.n → ℕ) (a b : ℕ) :
    cEligible (ctxOf s γ) (List.ofFn x) a b = vlist (s.eligible x a b) := by
  refine mg_eq_vlist ((mg_vlist_pairwise _).filter _) fun u => ?_
  unfold cEligible Estimator.Setup.eligible
  rw [List.mem_filter, ms_rem_ctxOf, mg_mem_vlist]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hu, hr⟩, h⟩
    rw [ms_getD_ofFn' x hu] at h
    exact ⟨hu, hr, h⟩
  · rintro ⟨hu, hr, h⟩
    refine ⟨⟨hu, hr⟩, ?_⟩
    rw [ms_getD_ofFn' x hu]
    exact h

/-- **Displaying edges**, in the target's lexicographic order. -/
theorem cEdgesE_spec (x : Fin s.g.n → ℕ) (a b : ℕ) :
    cEdgesE (ctxOf s γ) (List.ofFn x) a b =
      (((onSet s.g.activeEdges (s.eligible x a b)).filter fun e => x e.1 ≠ x e.2).sort
        (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j)).map ms_φ := by
  have hmemE : ∀ e : Fin s.g.n × Fin s.g.n,
      e ∈ (onSet s.g.activeEdges (s.eligible x a b)).filter (fun e => x e.1 ≠ x e.2) ↔
        e ∈ s.g.activeEdges ∧ e.1 ∈ s.eligible x a b ∧ e.2 ∈ s.eligible x a b ∧
          x e.1 ≠ x e.2 := by
    intro e
    unfold onSet
    rw [Finset.mem_filter, Finset.mem_filter]
    tauto
  have hp1 : (cEdgesE (ctxOf s γ) (List.ofFn x) a b).Pairwise ms_lexLt :=
    (cActive_sorted _).filter _
  have hp2 : ((((onSet s.g.activeEdges (s.eligible x a b)).filter fun e => x e.1 ≠ x e.2).sort
      (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j)).map ms_φ).Pairwise ms_lexLt := by
    rw [List.pairwise_map]
    refine ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp ?_
    rintro ⟨e1, e2⟩ ⟨f1, f2⟩ ⟨h1, h2⟩
    rw [Prod.lex_def] at h1
    unfold ms_lexLt ms_φ
    simp only at h1 ⊢
    rcases h1 with h | ⟨h, h'⟩
    · exact Or.inl h
    · refine Or.inr ⟨congrArg Fin.val h, ?_⟩
      have hne : e2 ≠ f2 := fun e => h2 (by rw [h, e])
      exact lt_of_le_of_ne h' (fun e => hne (Fin.ext e))
  refine List.Perm.eq_of_pairwise (le := ms_lexLt)
    (fun _ _ _ _ h1 h2 => (ms_lexLt_asymm h1 h2).elim) hp1 hp2
    ((List.perm_ext_iff_of_nodup (hp1.imp ms_lexLt_ne) (hp2.imp ms_lexLt_ne)).mpr ?_)
  rintro ⟨i, j⟩
  unfold cEdgesE
  rw [List.mem_filter, cEligible_spec, ms_act_ctxOf, mem_cActive, List.mem_map]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Finset.mem_sort]
  constructor
  · rintro ⟨⟨hi, hj, ha⟩, ⟨hiY, hjY⟩, hne⟩
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), (hmemE _).mpr ⟨ha, (mg_mem_vlist_val (v := ⟨i, hi⟩)).mp hiY,
      (mg_mem_vlist_val (v := ⟨j, hj⟩)).mp hjY, ?_⟩, rfl⟩
    rwa [ms_getD_ofFn' x hi, ms_getD_ofFn' x hj] at hne
  · rintro ⟨e, he, hφ⟩
    obtain ⟨ha, hiY, hjY, hne⟩ := (hmemE e).mp he
    simp only [ms_φ, Prod.mk.injEq] at hφ
    obtain ⟨rfl, rfl⟩ := hφ
    refine ⟨⟨e.1.2, e.2.2, ha⟩, ⟨mg_mem_vlist_val.mpr hiY, mg_mem_vlist_val.mpr hjY⟩, ?_⟩
    rwa [ms_getD_ofFn, ms_getD_ofFn]

/-- The flip test of the target, as a predicate. -/
def ms_goodF (x : Fin s.g.n → ℕ) (a b : ℕ) (enabled orient : Finset (Fin s.g.n))
    (E : EdgeSet s.g.n) (C : Finset (Fin s.g.n)) : Prop :=
  (onSet E C).card + 1 = C.card ∧
    (∀ i ∈ C, let z := exchange a b (x i)
              z ∈ s.g.L i ∨ (z = s.blank i ∧ i ∈ enabled)) ∧
    (∃ i ∈ C, i ∈ orient ∧ ∀ j ∈ C, i ≤ j)

theorem ms_rtg_symm {n : ℕ} (E : EdgeSet n) {i j : Fin n}
    (h : Relation.ReflTransGen (adjacent E) i j) : Relation.ReflTransGen (adjacent E) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (Or.symm hbc) ih

/-- A site is flipped iff it is eligible and its component is good. -/
theorem ms_mem_flipSet (x : Fin s.g.n → ℕ) (a b : ℕ) (en ori : Finset (Fin s.g.n))
    (E : EdgeSet s.g.n) (i : Fin s.g.n) (C : Finset (Fin s.g.n))
    (hC : ∀ j, j ∈ C ↔ j ∈ s.eligible x a b ∧
      Relation.ReflTransGen (adjacent (onSet E (s.eligible x a b))) i j) :
    i ∈ s.flipSet x a b en ori E ↔ i ∈ s.eligible x a b ∧ ms_goodF s x a b en ori E C := by
  unfold Estimator.Setup.flipSet components
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, id]
  constructor
  · rintro ⟨D, ⟨⟨w, _, hwD⟩, hg⟩, hi⟩
    rw [← hwD, Finset.mem_filter] at hi
    have e : D = C := by
      ext j
      rw [← hwD, Finset.mem_filter, hC]
      constructor
      · rintro ⟨hj, hr⟩
        exact ⟨hj, (ms_rtg_symm _ hi.2).trans hr⟩
      · rintro ⟨hj, hr⟩
        exact ⟨hj, hi.2.trans hr⟩
    rw [e] at hg
    exact ⟨hi.1, hg⟩
  · rintro ⟨hi, hg⟩
    refine ⟨C, ⟨⟨i, hi, ?_⟩, hg⟩, (hC i).mpr ⟨hi, Relation.ReflTransGen.refl⟩⟩
    ext j
    rw [Finset.mem_filter, hC]

end Refine

section Edges
variable {n : ℕ} (Y : Finset (Fin n)) (imF : EdgeSet n) (ys : List (Fin n × Fin n))
  (him : ∀ e, e ∈ imF ↔ e ∈ ys) (hsub : ∀ e ∈ ys, e.1 ∈ Y ∧ e.2 ∈ Y)
include him hsub

theorem ms_adj_iff (i j : Fin n) :
    adjacent (onSet imF Y) i j ↔ ms_adj (ys.map ms_φ) i.val j.val := by
  unfold adjacent onSet ms_adj
  rw [Finset.mem_filter, Finset.mem_filter, him, him]
  have h1 : (i.val, j.val) ∈ ys.map ms_φ ↔ (i, j) ∈ ys := ms_mem_map_φ ys (i, j)
  have h2 : (j.val, i.val) ∈ ys.map ms_φ ↔ (j, i) ∈ ys := ms_mem_map_φ ys (j, i)
  rw [h1, h2]
  constructor
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rintro (h | h)
    · exact Or.inl ⟨h, hsub _ h⟩
    · exact Or.inr ⟨h, hsub _ h⟩

theorem ms_rtg_val {i j : Fin n} (h : Relation.ReflTransGen (adjacent (onSet imF Y)) i j) :
    Relation.ReflTransGen (ms_adj (ys.map ms_φ)) i.val j.val := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ((ms_adj_iff Y imF ys him hsub _ _).mp hbc)

theorem ms_rtg_fin (i : Fin n) {u : ℕ}
    (h : Relation.ReflTransGen (ms_adj (ys.map ms_φ)) i.val u) :
    ∃ hu : u < n, Relation.ReflTransGen (adjacent (onSet imF Y)) i ⟨u, hu⟩ := by
  induction h with
  | refl => exact ⟨i.2, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hr⟩ := ih
    have hc : c < n := by
      rcases hbc with h | h <;> obtain ⟨e, _, he⟩ := List.mem_map.mp h <;>
        simp only [ms_φ, Prod.mk.injEq] at he
      · exact he.2 ▸ e.2.2
      · exact he.1 ▸ e.1.2
    exact ⟨hc, hr.tail ((ms_adj_iff Y imF ys him hsub ⟨b, hb⟩ ⟨c, hc⟩).mpr hbc)⟩

theorem ms_comp_spec (i : Fin n) (hi : i ∈ Y) (u : ℕ) :
    u ∈ ms_comp (ys.map ms_φ) (vlist Y) i.val ↔ ∃ hu : u < n, (⟨u, hu⟩ : Fin n) ∈ Y ∧
      Relation.ReflTransGen (adjacent (onSet imF Y)) i ⟨u, hu⟩ := by
  have hI : ∀ e ∈ ys.map ms_φ, e.1 ∈ vlist Y ∧ e.2 ∈ vlist Y := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact ⟨mg_mem_vlist_val.mpr (hsub e0 he0).1, mg_mem_vlist_val.mpr (hsub e0 he0).2⟩
  rw [ms_mem_comp _ _ _ (mg_mem_vlist_val.mpr hi) hI, mg_mem_vlist]
  constructor
  · rintro ⟨⟨hu, huY⟩, hr⟩
    obtain ⟨_, hr'⟩ := ms_rtg_fin Y imF ys him hsub i hr
    exact ⟨hu, huY, hr'⟩
  · rintro ⟨hu, huY, hr⟩
    exact ⟨⟨hu, huY⟩, ms_rtg_val Y imF ys him hsub hr⟩

end Edges


section Flip
variable (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)

/-- The concrete flip test of a component is the target's. -/
theorem ms_good_iff (x : Fin s.g.n → ℕ) (a b : ℕ) (en ori : List (Fin s.g.n))
    (enF oriF : Finset (Fin s.g.n)) (hen : ∀ i, i ∈ enF ↔ i ∈ en) (hori : ∀ i, i ∈ oriF ↔ i ∈ ori)
    (ys : List (Fin s.g.n × Fin s.g.n)) (imF : EdgeSet s.g.n) (him : ∀ e, e ∈ imF ↔ e ∈ ys)
    (hnd : ys.Nodup) (C : Finset (Fin s.g.n)) :
    ms_good (ctxOf s γ) (List.ofFn x) a b (en.map Fin.val) (ori.map Fin.val) (ys.map ms_φ)
        (vlist C) = true ↔ ms_goodF s x a b enF oriF imF C := by
  have hcard : ((ys.map ms_φ).filter fun e => decide (e.1 ∈ vlist C) && decide (e.2 ∈ vlist C)).length
      = (onSet imF C).card := by
    rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext e
    rw [List.mem_toFinset, List.mem_filter]
    unfold onSet
    rw [Finset.mem_filter, him]
    simp [ms_φ, mg_mem_vlist_val]
  have key : ∀ i : Fin s.g.n,
      (decide (exchange a b ((List.ofFn x).getD i.val 0) ∈ (ms_lists (ctxOf s γ)).getD i.val []) ||
        (decide (exchange a b ((List.ofFn x).getD i.val 0) = ms_blank (ctxOf s γ) i.val) &&
          decide (i.val ∈ en.map Fin.val))) = true ↔
      (exchange a b (x i) ∈ s.g.L i ∨ (exchange a b (x i) = s.blank i ∧ i ∈ enF)) := by
    intro i
    rw [ms_getD_ofFn, ms_lists_getD, ms_blank_ctxOf]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sort,
      ms_mem_map_val, hen]
  unfold ms_good ms_goodF
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hcard, mg_vlist_length, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [List.all_eq_true]
    constructor
    · intro h i hi
      exact (key i).mp (h i.val (mg_mem_vlist_val.mpr hi))
    · intro h u hu
      obtain ⟨hu', huC⟩ := mg_mem_vlist.mp hu
      exact (key ⟨u, hu'⟩).mpr (h _ huC)
  · rw [List.any_eq_true]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨hu', huC⟩ := mg_mem_vlist.mp hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      refine ⟨⟨u, hu'⟩, huC, (hori _).mpr ((ms_mem_map_val ori ⟨u, hu'⟩).mp h.1), fun j hj => ?_⟩
      exact Fin.le_def.mpr (h.2 j.val (mg_mem_vlist_val.mpr hj))
    · rintro ⟨i, hi, hio, hmin⟩
      refine ⟨i.val, mg_mem_vlist_val.mpr hi, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨(ms_mem_map_val ori i).mpr ((hori i).mp hio), fun u hu => ?_⟩
      obtain ⟨hu', huC⟩ := mg_mem_vlist.mp hu
      exact Fin.le_def.mp (hmin ⟨u, hu'⟩ huC)

/-- **Flip set.** The concrete flip set over the images of the selected lists is the sorted
list of the target's flip set. -/
theorem cFlipSet_spec (x : Fin s.g.n → ℕ) (a b : ℕ) (en ori : List (Fin s.g.n))
    (enF oriF : Finset (Fin s.g.n)) (hen : ∀ i, i ∈ enF ↔ i ∈ en) (hori : ∀ i, i ∈ oriF ↔ i ∈ ori)
    (ys : List (Fin s.g.n × Fin s.g.n)) (imF : EdgeSet s.g.n) (him : ∀ e, e ∈ imF ↔ e ∈ ys)
    (hnd : ys.Nodup) (hsub : ∀ e ∈ ys, e.1 ∈ s.eligible x a b ∧ e.2 ∈ s.eligible x a b) :
    cFlipSet (ctxOf s γ) (List.ofFn x) a b (en.map Fin.val) (ori.map Fin.val) (ys.map ms_φ)
      = vlist (s.flipSet x a b enF oriF imF) := by
  have key : ∀ i : Fin s.g.n, i.val ∈ cFlipSet (ctxOf s γ) (List.ofFn x) a b (en.map Fin.val)
      (ori.map Fin.val) (ys.map ms_φ) ↔ i ∈ s.flipSet x a b enF oriF imF := by
    intro i
    obtain ⟨C, hC⟩ : ∃ C : Finset (Fin s.g.n), ∀ j, j ∈ C ↔ j ∈ s.eligible x a b ∧
        Relation.ReflTransGen (adjacent (onSet imF (s.eligible x a b))) i j :=
      ⟨_, fun j => Finset.mem_filter⟩
    rw [ms_mem_flipSet s x a b enF oriF imF i C hC]
    unfold cFlipSet
    rw [cEligible_spec, List.mem_filter, mg_mem_vlist_val]
    refine and_congr_right fun hi => ?_
    have hc : ms_comp (ys.map ms_φ) (vlist (s.eligible x a b)) i.val = vlist C :=
      mg_eq_vlist ((mg_vlist_pairwise _).filter _) fun u => by
        rw [ms_comp_spec (s.eligible x a b) imF ys him hsub i hi u]
        simp only [hC]
    rw [hc, ms_good_iff s γ x a b en ori enF oriF hen hori ys imF him hnd C]
  refine mg_eq_vlist ?_ fun u => ?_
  · unfold cFlipSet
    rw [cEligible_spec]
    exact (mg_vlist_pairwise _).filter _
  · constructor
    · intro hu
      have hu' : u < s.g.n := by
        unfold cFlipSet at hu
        rw [cEligible_spec, List.mem_filter] at hu
        exact (mg_mem_vlist.mp hu.1).1
      exact ⟨hu', (key ⟨u, hu'⟩).mp hu⟩
    · rintro ⟨hu', hf⟩
      exact (key ⟨u, hu'⟩).mpr hf

end Flip

theorem ms_apply_spec {n : ℕ} (x : Fin n → ℕ) (a b : ℕ) (F : Finset (Fin n)) :
    ms_apply (List.ofFn x) a b (vlist F) =
      List.ofFn (fun i => if i ∈ F then exchange a b (x i) else x i) := by
  apply List.ext_getElem
  · simp [ms_apply]
  · intro k h1 h2
    have hk : k < n := by simpa using h2
    simp only [ms_apply, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [ms_getD_ofFn' x hk]
    by_cases hF : (⟨k, hk⟩ : Fin n) ∈ F
    · have hk' : k ∈ vlist F := mg_mem_vlist_val.mpr hF
      simp [hk', hF]
    · have hk' : k ∉ vlist F := fun h => hF ((mg_mem_vlist_val (v := ⟨k, hk⟩)).mp h)
      simp [hk', hF]

/-! ## Refinement -/

section Run
variable (s : Estimator.Setup) (γ : Fin s.g.n → Fin s.g.n → ℚ)

theorem ms_refresh_eq (x : Fin s.g.n → ℕ) (a b : ℕ) :
    s.refresh γ x a b = if a = b then pure x else
      (select ((s.eligible x a b).sort (· ≤ ·))
          (fun i => if x i = s.blank i then pure true else Estimator.flag s.blankWeight)
          >>= fun enabled =>
        select (((onSet s.g.activeEdges (s.eligible x a b)).filter fun e => x e.1 ≠ x e.2).sort
            (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j)) (fun e => Estimator.flag (1 - γ e.1 e.2))
          >>= fun imposed =>
        select ((s.eligible x a b).sort (· ≤ ·)) (fun _ => Estimator.toss) >>= fun orient =>
        pure (fun i => if i ∈ s.flipSet x a b enabled orient imposed
          then exchange a b (x i) else x i)) := rfl

theorem ms_step_eq (x : Fin s.g.n → ℕ) :
    s.step γ x = (Estimator.toss >>= fun move => if !move then pure x else
      (Estimator.bits s.r >>= fun a => Estimator.bits s.r >>= fun b =>
        match s.labels[a]?, s.labels[b]? with
        | some c, some d => s.refresh γ x c d
        | _, _ => pure x)) := rfl

/-- **Refinement of `refresh`.** -/
theorem cRefresh_run (x : Fin s.g.n → ℕ) (a b : ℕ) (w : Bit.Bits) :
    (cRefresh (ctxOf s γ) (List.ofFn x) a b).run w
      = ((s.refresh γ x a b).run w).map (fun p => (List.ofFn p.1, p.2)) := by
  rw [ms_refresh_eq]
  unfold cRefresh
  by_cases hab : a = b
  · rw [if_pos hab, if_pos hab]
    rfl
  · rw [if_neg hab, if_neg hab, ms_select_bind]
    refine ms_bind_run (List.map Fin.val) _ (fun _ => True) w ?_ (fun _ _ _ => trivial) ?_
    · rw [cEligible_spec s γ x a b]
      exact ms_filterM_map Fin.val _ _ _ (fun i _ w' => by
        simp only [ms_enable, ms_getD_ofFn]
        rfl) w
    · intro en w1 _
      rw [ms_select_bind]
      refine ms_bind_run (List.map ms_φ) _ (fun ys : List (Fin s.g.n × Fin s.g.n) => ys.Sublist
        (((onSet s.g.activeEdges (s.eligible x a b)).filter fun e => x e.1 ≠ x e.2).sort
          (fun i j => Prod.Lex (· < ·) (· ≤ ·) i j))) w1 ?_ ?_ ?_
      · rw [cEdgesE_spec s γ x a b]
        refine ms_filterM_map ms_φ _ _ _ (fun e he w' => ?_) w1
        have he' := (Finset.mem_sort _).mp he
        rw [Finset.mem_filter] at he'
        unfold onSet at he'
        rw [Finset.mem_filter] at he'
        rw [ms_gam_ctxOf s γ e he'.1.1]
      · intro ys w2 h
        exact ms_filterM_sub _ _ _ _ _ h
      · intro im w2 him
        rw [ms_select_bind]
        refine ms_bind_run (List.map Fin.val) _ (fun _ => True) w2 ?_ (fun _ _ _ => trivial) ?_
        · rw [cEligible_spec s γ x a b]
          exact ms_filterM_map Fin.val _ _ _ (fun _ _ _ => rfl) w2
        · intro ori w3 _
          have hnd : im.Nodup := (Finset.sort_nodup _ _).sublist him
          have hsub : ∀ e ∈ im, e.1 ∈ s.eligible x a b ∧ e.2 ∈ s.eligible x a b := by
            intro e he
            have he' := (Finset.mem_sort _).mp (him.subset he)
            rw [Finset.mem_filter] at he'
            unfold onSet at he'
            rw [Finset.mem_filter] at he'
            exact he'.1.2
          show some (ms_apply (List.ofFn x) a b (cFlipSet (ctxOf s γ) (List.ofFn x) a b
            (en.map Fin.val) (ori.map Fin.val) (im.map ms_φ)), w3) = some (List.ofFn _, w3)
          rw [cFlipSet_spec s γ x a b en ori (ms_toF en) (ms_toF ori) (ms_mem_toF en)
            (ms_mem_toF ori) im (ms_toF im) (ms_mem_toF im) hnd hsub, ms_apply_spec]

/-- **Refinement of `step`.** On every coin word the concrete step reads the same coins and
returns the list image of the target's result. -/
theorem cStep_run (x : Fin s.g.n → ℕ) (w : Bit.Bits) :
    (cStep (ctxOf s γ) (List.ofFn x)).run w
      = ((s.step γ x).run w).map (fun p => (List.ofFn p.1, p.2)) := by
  rw [ms_step_eq]
  unfold cStep
  refine ms_bind_same _ w fun move w1 => ?_
  cases move
  · rw [if_pos (by decide), if_pos (by decide)]
    rfl
  · rw [if_neg (by decide), if_neg (by decide)]
    refine ms_bind_same _ w1 fun a w2 => ms_bind_same _ w2 fun b w3 => ?_
    rw [ms_labels_ctxOf]
    rcases ha : s.labels[a]? with _ | c <;> rcases hb : s.labels[b]? with _ | d
    · rw [if_neg (by simp)]
      rfl
    · rw [if_neg (by simp)]
      rfl
    · rw [if_neg (by simp)]
      rfl
    · rw [if_pos (by simp), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ha, hb,
        Option.getD_some, Option.getD_some]
      exact cRefresh_run s γ x c d w3

end Run


/-! ## Polynomial time -/

section PTs
variable {α : Type*} [Code α]

theorem ms_act_comp {f : α → Ctx} (h : PT f) : PT (fun t => ms_act (f t)) :=
  PT.fst (PT.fst h)
theorem ms_lists_comp {f : α → Ctx} (h : PT f) : PT (fun t => ms_lists (f t)) :=
  PT.fst (PT.snd (PT.fst h))
theorem ms_rem_comp {f : α → Ctx} (h : PT f) : PT (fun t => ms_rem (f t)) :=
  PT.snd (PT.snd (PT.fst h))
theorem ms_labels_comp {f : α → Ctx} (h : PT f) : PT (fun t => ms_labels (f t)) :=
  PT.fst (PT.fst (PT.snd h))
theorem ms_top_comp {f : α → Ctx} (h : PT f) : PT (fun t => ms_top (f t)) :=
  PT.fst (PT.snd (PT.fst (PT.snd h)))
theorem ms_lam_comp {f : α → Ctx} (h : PT f) : PT (fun t => ms_lam (f t)) :=
  PT.fst (PT.snd (PT.snd (PT.fst (PT.snd h))))
theorem ms_r_comp {f : α → Ctx} (h : PT f) : PT (fun t => ms_r (f t)) :=
  PT.snd (PT.snd (PT.snd (PT.fst (PT.snd h))))
theorem ms_gamT_comp {f : α → Ctx} (h : PT f) : PT (fun t => ms_gamT (f t)) :=
  PT.snd (PT.snd h)

theorem ms_blank_comp {f : α → Ctx} {i : α → ℕ} (hf : PT f) (hi : PT i) :
    PT (fun t => ms_blank (f t) (i t)) :=
  PT.add (PT.add (ms_top_comp hf) (PT.const 1)) hi

theorem ms_exchange_comp {a b x : α → ℕ} (ha : PT a) (hb : PT b) (hx : PT x) :
    PT (fun t => exchange (a t) (b t) (x t)) := by
  unfold exchange
  exact PT.ite (PT.dec_eq hx ha) hb (PT.ite (PT.dec_eq hx hb) ha hx)

theorem ms_gam_comp {T : α → List ((ℕ × ℕ) × ℚ)} {e : α → ℕ × ℕ} (hT : PT T) (he : PT e) :
    PT (fun t => ms_gam (T t) (e t)) := by
  have hp : PT (fun q : α × ((ℕ × ℕ) × ℚ) => decide (q.2.1 = e q.1)) :=
    PT.dec_eq_of_faithful (Faithful.pair Faithful.nat Faithful.nat) (PT.fst (PT.snd PT.id))
      (he.comp (PT.fst PT.id))
  have hfind := PT.find? (xs := T) (p := fun t p => decide (p.1 = e t)) hT hp
  have hmap := PT.option_map (o := fun t => (T t).find? fun p => decide (p.1 = e t))
    (f := fun _ p => p.2) hfind (PT.snd (PT.snd PT.id))
  exact PT.getD hmap (PT.const 0)

theorem ms_cEligible_comp {f : α → Ctx} {xs : α → List ℕ} {a b : α → ℕ} (hf : PT f)
    (hxs : PT xs) (ha : PT a) (hb : PT b) : PT (fun t => cEligible (f t) (xs t) (a t) (b t)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hg : PT (fun q : α × ℕ => (xs q.1).getD q.2 0) := PT.listGetD (hxs.comp q1) q2 (PT.const 0)
  have hp : PT (fun q : α × ℕ =>
      decide ((xs q.1).getD q.2 0 = a q.1) || decide ((xs q.1).getD q.2 0 = b q.1)) :=
    PT.or (PT.dec_eq hg (ha.comp q1)) (PT.dec_eq hg (hb.comp q1))
  exact PT.filter (xs := fun t => ms_rem (f t))
    (p := fun t i => decide ((xs t).getD i 0 = a t) || decide ((xs t).getD i 0 = b t))
    (ms_rem_comp hf) hp

theorem ms_cEdgesE_comp {f : α → Ctx} {xs : α → List ℕ} {a b : α → ℕ} (hf : PT f)
    (hxs : PT xs) (ha : PT a) (hb : PT b) : PT (fun t => cEdgesE (f t) (xs t) (a t) (b t)) := by
  have q1 : PT (fun q : α × (ℕ × ℕ) => q.1) := PT.fst PT.id
  have q21 : PT (fun q : α × (ℕ × ℕ) => q.2.1) := PT.fst (PT.snd PT.id)
  have q22 : PT (fun q : α × (ℕ × ℕ) => q.2.2) := PT.snd (PT.snd PT.id)
  have hE : PT (fun q : α × (ℕ × ℕ) => cEligible (f q.1) (xs q.1) (a q.1) (b q.1)) :=
    ms_cEligible_comp (hf.comp q1) (hxs.comp q1) (ha.comp q1) (hb.comp q1)
  have hp : PT (fun q : α × (ℕ × ℕ) =>
      decide (q.2.1 ∈ cEligible (f q.1) (xs q.1) (a q.1) (b q.1)) &&
        decide (q.2.2 ∈ cEligible (f q.1) (xs q.1) (a q.1) (b q.1)) &&
        !decide ((xs q.1).getD q.2.1 0 = (xs q.1).getD q.2.2 0)) :=
    PT.and (PT.and (mg_dec_mem_nat q21 hE) (mg_dec_mem_nat q22 hE))
      (PT.not (PT.dec_eq (PT.listGetD (hxs.comp q1) q21 (PT.const 0))
        (PT.listGetD (hxs.comp q1) q22 (PT.const 0))))
  exact PT.filter (xs := fun t => ms_act (f t))
    (p := fun t e => decide (e.1 ∈ cEligible (f t) (xs t) (a t) (b t)) &&
      decide (e.2 ∈ cEligible (f t) (xs t) (a t) (b t)) &&
      !decide ((xs t).getD e.1 0 = (xs t).getD e.2 0))
    (ms_act_comp hf) hp

theorem ms_expand_comp {I : α → List (ℕ × ℕ)} {A B : α → List ℕ} (hI : PT I) (hA : PT A)
    (hB : PT B) : PT (fun t => ms_expand (I t) (A t) (B t)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have r11 : PT (fun q : (α × ℕ) × ℕ => q.1.1) := PT.fst (PT.fst PT.id)
  have r12 : PT (fun q : (α × ℕ) × ℕ => q.1.2) := PT.snd (PT.fst PT.id)
  have r2 : PT (fun q : (α × ℕ) × ℕ => q.2) := PT.snd PT.id
  have hany0 : PT (fun q : (α × ℕ) × ℕ =>
      decide ((q.2, q.1.2) ∈ I q.1.1) || decide ((q.1.2, q.2) ∈ I q.1.1)) :=
    PT.or (mg_dec_mem_pair (PT.prodMk r2 r12) (hI.comp r11))
      (mg_dec_mem_pair (PT.prodMk r12 r2) (hI.comp r11))
  have hany := PT.any (xs := fun q : α × ℕ => B q.1)
    (p := fun (q : α × ℕ) (w : ℕ) => decide ((w, q.2) ∈ I q.1) || decide ((q.2, w) ∈ I q.1))
    (hB.comp q1) hany0
  have hp : PT (fun q : α × ℕ => decide (q.2 ∈ B q.1) ||
      (B q.1).any fun w => decide ((w, q.2) ∈ I q.1) || decide ((q.2, w) ∈ I q.1)) :=
    PT.or (mg_dec_mem_nat q2 (hB.comp q1)) hany
  exact PT.filter (xs := A) (p := fun t u => decide (u ∈ B t) ||
    (B t).any fun w => decide ((w, u) ∈ I t) || decide ((u, w) ∈ I t)) hA hp

theorem ms_ball_comp {I : α → List (ℕ × ℕ)} {A : α → List ℕ} {v : α → ℕ} (hI : PT I)
    (hA : PT A) (hv : PT v) : PT (fun t => ms_ball (I t) (A t) (v t) (A t).length) := by
  have hlen : PT (fun t => (A t).length) := PT.length hA
  have hw : PT (fun t => Word.unary (size (A t))) := PT.unary_size hA
  have hc : PT (fun t => Word.unary (A t).length) :=
    PT.unary hlen hw fun t => by rw [Word.len_unary]; exact length_le_size _
  have h0 : PT (fun t => [v t]) := PT.cons hv (PT.const [])
  have hstep : PT (fun p : α × List ℕ => ms_expand (I p.1) (A p.1) p.2) :=
    ms_expand_comp (hI.comp (PT.fst PT.id)) (hA.comp (PT.fst PT.id)) (PT.snd PT.id)
  obtain ⟨B, hB⟩ := hA.size_le
  have hit := PT.iterate_growth (c := fun t => Word.unary (A t).length) (s₀ := fun t => [v t])
    (f := fun t L => ms_expand (I t) (A t) L) hc h0 hstep ⟨B, fun t L => by
      have h1 : size (ms_expand (I t) (A t) L) ≤ size (A t) := size_sublist List.filter_sublist
      have h2 := hB t
      beta_reduce at h2
      omega⟩
  refine hit.congr fun t => ?_
  rw [Word.len_unary]
  rfl

theorem ms_comp_comp {I : α → List (ℕ × ℕ)} {A : α → List ℕ} {v : α → ℕ} (hI : PT I)
    (hA : PT A) (hv : PT v) : PT (fun t => ms_comp (I t) (A t) (v t)) := by
  have hR := ms_ball_comp hI hA hv
  exact PT.filter (xs := A) (p := fun t u => decide (u ∈ ms_ball (I t) (A t) (v t) (A t).length))
    hA (mg_dec_mem_nat (PT.snd PT.id) (hR.comp (PT.fst PT.id)))

theorem ms_good_comp {f : α → Ctx} {xs : α → List ℕ} {a b : α → ℕ} {en ori : α → List ℕ}
    {I : α → List (ℕ × ℕ)} {C : α → List ℕ} (hf : PT f) (hxs : PT xs) (ha : PT a) (hb : PT b)
    (hen : PT en) (hori : PT ori) (hI : PT I) (hC : PT C) :
    PT (fun t => ms_good (f t) (xs t) (a t) (b t) (en t) (ori t) (I t) (C t)) := by
  have e1 : PT (fun q : α × (ℕ × ℕ) => decide (q.2.1 ∈ C q.1) && decide (q.2.2 ∈ C q.1)) :=
    PT.and (mg_dec_mem_nat (PT.fst (PT.snd PT.id)) (hC.comp (PT.fst PT.id)))
      (mg_dec_mem_nat (PT.snd (PT.snd PT.id)) (hC.comp (PT.fst PT.id)))
  have h1 : PT (fun t => decide
      (((I t).filter fun e => decide (e.1 ∈ C t) && decide (e.2 ∈ C t)).length + 1 =
        (C t).length)) :=
    PT.dec_eq (PT.add (PT.length (PT.filter (xs := I)
      (p := fun t e => decide (e.1 ∈ C t) && decide (e.2 ∈ C t)) hI e1)) (PT.const 1))
      (PT.length hC)
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hz : PT (fun q : α × ℕ => exchange (a q.1) (b q.1) ((xs q.1).getD q.2 0)) :=
    ms_exchange_comp (ha.comp q1) (hb.comp q1) (PT.listGetD (hxs.comp q1) q2 (PT.const 0))
  have hadm : PT (fun q : α × ℕ =>
      decide (exchange (a q.1) (b q.1) ((xs q.1).getD q.2 0) ∈ (ms_lists (f q.1)).getD q.2 []) ||
        (decide (exchange (a q.1) (b q.1) ((xs q.1).getD q.2 0) = ms_blank (f q.1) q.2) &&
          decide (q.2 ∈ en q.1))) :=
    PT.or (mg_dec_mem_nat hz (PT.listGetD (ms_lists_comp (hf.comp q1)) q2 (PT.const [])))
      (PT.and (PT.dec_eq hz (ms_blank_comp (hf.comp q1) q2)) (mg_dec_mem_nat q2 (hen.comp q1)))
  have h2 := PT.all (xs := C) (p := fun t i =>
    decide (exchange (a t) (b t) ((xs t).getD i 0) ∈ (ms_lists (f t)).getD i []) ||
      (decide (exchange (a t) (b t) ((xs t).getD i 0) = ms_blank (f t) i) &&
        decide (i ∈ en t))) hC hadm
  have hle : PT (fun q : (α × ℕ) × ℕ => decide (q.1.2 ≤ q.2)) :=
    PT.dec_le (PT.snd (PT.fst PT.id)) (PT.snd PT.id)
  have hall := PT.all (xs := fun q : α × ℕ => C q.1) (p := fun q j => decide (q.2 ≤ j))
    (hC.comp q1) hle
  have hor : PT (fun q : α × ℕ => decide (q.2 ∈ ori q.1) && (C q.1).all fun j => decide (q.2 ≤ j)) :=
    PT.and (mg_dec_mem_nat q2 (hori.comp q1)) hall
  have h3 := PT.any (xs := C) (p := fun t i => decide (i ∈ ori t) && (C t).all fun j => decide (i ≤ j))
    hC hor
  exact PT.and (PT.and h1 h2) h3

theorem ms_cFlipSet_comp {f : α → Ctx} {xs : α → List ℕ} {a b : α → ℕ} {en ori : α → List ℕ}
    {I : α → List (ℕ × ℕ)} (hf : PT f) (hxs : PT xs) (ha : PT a) (hb : PT b) (hen : PT en)
    (hori : PT ori) (hI : PT I) :
    PT (fun t => cFlipSet (f t) (xs t) (a t) (b t) (en t) (ori t) (I t)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have hA := ms_cEligible_comp hf hxs ha hb
  have hcomp : PT (fun q : α × ℕ =>
      ms_comp (I q.1) (cEligible (f q.1) (xs q.1) (a q.1) (b q.1)) q.2) :=
    ms_comp_comp (hI.comp q1) (hA.comp q1) (PT.snd PT.id)
  have hp : PT (fun q : α × ℕ => ms_good (f q.1) (xs q.1) (a q.1) (b q.1) (en q.1) (ori q.1)
      (I q.1) (ms_comp (I q.1) (cEligible (f q.1) (xs q.1) (a q.1) (b q.1)) q.2)) :=
    ms_good_comp (hf.comp q1) (hxs.comp q1) (ha.comp q1) (hb.comp q1) (hen.comp q1)
      (hori.comp q1) (hI.comp q1) hcomp
  exact PT.filter (xs := fun t => cEligible (f t) (xs t) (a t) (b t))
    (p := fun t u => ms_good (f t) (xs t) (a t) (b t) (en t) (ori t) (I t)
      (ms_comp (I t) (cEligible (f t) (xs t) (a t) (b t)) u)) hA hp

theorem ms_apply_comp {xs : α → List ℕ} {a b : α → ℕ} {F : α → List ℕ} (hxs : PT xs)
    (ha : PT a) (hb : PT b) (hF : PT F) : PT (fun t => ms_apply (xs t) (a t) (b t) (F t)) := by
  have q1 : PT (fun q : α × ℕ => q.1) := PT.fst PT.id
  have q2 : PT (fun q : α × ℕ => q.2) := PT.snd PT.id
  have hg : PT (fun q : α × ℕ => (xs q.1).getD q.2 0) := PT.listGetD (hxs.comp q1) q2 (PT.const 0)
  have he : PT (fun q : α × ℕ => if q.2 ∈ F q.1
      then exchange (a q.1) (b q.1) ((xs q.1).getD q.2 0) else (xs q.1).getD q.2 0) :=
    PT.ite (mg_dec_mem_nat q2 (hF.comp q1)) (ms_exchange_comp (ha.comp q1) (hb.comp q1) hg) hg
  exact PT.map (xs := fun t => List.range (xs t).length)
    (f := fun t i => if i ∈ F t then exchange (a t) (b t) ((xs t).getD i 0) else (xs t).getD i 0)
    (PT.range_length hxs) he

end PTs


/-! ### The draws -/

/-- The parameters of `cRefresh`: context, state and the two labels. -/
abbrev ms_P := Ctx × List ℕ × ℕ × ℕ

/-- After the enable flags and the edge flags: orientation coins, then the result. -/
theorem ms_stage3_ptd : PTD (fun q : (ms_P × List ℕ) × List (ℕ × ℕ) =>
    (cEligible q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2).filterM (fun _ => Estimator.toss)
      >>= fun ori => (pure (ms_apply q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2
        (cFlipSet q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 ori q.2)) : Draw (List ℕ))) := by
  have pc : PT (fun q : (ms_P × List ℕ) × List (ℕ × ℕ) => q.1.1.1) :=
    PT.fst (PT.fst (PT.fst PT.id))
  have px : PT (fun q : (ms_P × List ℕ) × List (ℕ × ℕ) => q.1.1.2.1) :=
    PT.fst (PT.snd (PT.fst (PT.fst PT.id)))
  have pa : PT (fun q : (ms_P × List ℕ) × List (ℕ × ℕ) => q.1.1.2.2.1) :=
    PT.fst (PT.snd (PT.snd (PT.fst (PT.fst PT.id))))
  have pb : PT (fun q : (ms_P × List ℕ) × List (ℕ × ℕ) => q.1.1.2.2.2) :=
    PT.snd (PT.snd (PT.snd (PT.fst (PT.fst PT.id))))
  have pen : PT (fun q : (ms_P × List ℕ) × List (ℕ × ℕ) => q.1.2) := PT.snd (PT.fst PT.id)
  have pim : PT (fun q : (ms_P × List ℕ) × List (ℕ × ℕ) => q.2) := PT.snd PT.id
  have hsel : PTD (fun q : (ms_P × List ℕ) × List (ℕ × ℕ) =>
      (cEligible q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2).filterM (fun _ => Estimator.toss)) :=
    PTD.filterM (xs := fun q : (ms_P × List ℕ) × List (ℕ × ℕ) =>
        cEligible q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2)
      (p := fun _ _ => Estimator.toss) (ms_cEligible_comp pc px pa pb) PTD.toss
  have r1 : PT (fun r : ((ms_P × List ℕ) × List (ℕ × ℕ)) × List ℕ => r.1) := PT.fst PT.id
  have hfin : PT (fun r : ((ms_P × List ℕ) × List (ℕ × ℕ)) × List ℕ =>
      ms_apply r.1.1.1.2.1 r.1.1.1.2.2.1 r.1.1.1.2.2.2
        (cFlipSet r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2.1 r.1.1.1.2.2.2 r.1.1.2 r.2 r.1.2)) :=
    ms_apply_comp (px.comp r1) (pa.comp r1) (pb.comp r1)
      (ms_cFlipSet_comp (pc.comp r1) (px.comp r1) (pa.comp r1) (pb.comp r1) (pen.comp r1)
        (PT.snd PT.id) (pim.comp r1))
  exact PTD.bind (d := fun q : (ms_P × List ℕ) × List (ℕ × ℕ) =>
      (cEligible q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2).filterM (fun _ => Estimator.toss))
    (f := fun q ori => (pure (ms_apply q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2
        (cFlipSet q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 ori q.2)) : Draw (List ℕ)))
    hsel (PTD.pure hfin)

/-- After the enable flags: edge flags, orientation coins, then the result. -/
theorem ms_stage2_ptd : PTD (fun q : ms_P × List ℕ =>
    (cEdgesE q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2).filterM
        (fun e => Estimator.flag (1 - ms_gam (ms_gamT q.1.1) e)) >>= fun im =>
      (cEligible q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2).filterM (fun _ => Estimator.toss)
        >>= fun ori => (pure (ms_apply q.1.2.1 q.1.2.2.1 q.1.2.2.2
          (cFlipSet q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 ori im)) : Draw (List ℕ))) := by
  have pc : PT (fun q : ms_P × List ℕ => q.1.1) := PT.fst (PT.fst PT.id)
  have px : PT (fun q : ms_P × List ℕ => q.1.2.1) := PT.fst (PT.snd (PT.fst PT.id))
  have pa : PT (fun q : ms_P × List ℕ => q.1.2.2.1) := PT.fst (PT.snd (PT.snd (PT.fst PT.id)))
  have pb : PT (fun q : ms_P × List ℕ => q.1.2.2.2) := PT.snd (PT.snd (PT.snd (PT.fst PT.id)))
  have r1 : PT (fun r : (ms_P × List ℕ) × (ℕ × ℕ) => r.1) := PT.fst PT.id
  have hflag : PTD (fun r : (ms_P × List ℕ) × (ℕ × ℕ) =>
      Estimator.flag (1 - ms_gam (ms_gamT r.1.1.1) r.2)) :=
    PTD.flag (p := fun r : (ms_P × List ℕ) × (ℕ × ℕ) => 1 - ms_gam (ms_gamT r.1.1.1) r.2)
      (PT.rat_sub (PT.const 1) (ms_gam_comp (ms_gamT_comp (pc.comp r1)) (PT.snd PT.id)))
  have hsel : PTD (fun q : ms_P × List ℕ => (cEdgesE q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2).filterM
      (fun e => Estimator.flag (1 - ms_gam (ms_gamT q.1.1) e))) :=
    PTD.filterM (xs := fun q : ms_P × List ℕ => cEdgesE q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)
      (p := fun q e => Estimator.flag (1 - ms_gam (ms_gamT q.1.1) e))
      (ms_cEdgesE_comp pc px pa pb) hflag
  exact PTD.bind (d := fun q : ms_P × List ℕ => (cEdgesE q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2).filterM
      (fun e => Estimator.flag (1 - ms_gam (ms_gamT q.1.1) e)))
    (f := fun q im => (cEligible q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2).filterM
        (fun _ => Estimator.toss) >>= fun ori => (pure (ms_apply q.1.2.1 q.1.2.2.1 q.1.2.2.2
          (cFlipSet q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 ori im)) : Draw (List ℕ)))
    hsel ms_stage3_ptd

theorem ms_enable_ptd : PTD (fun r : ms_P × ℕ => ms_enable r.1.1 r.1.2.1 r.2) := by
  have pc : PT (fun r : ms_P × ℕ => r.1.1) := PT.fst (PT.fst PT.id)
  have px : PT (fun r : ms_P × ℕ => r.1.2.1) := PT.fst (PT.snd (PT.fst PT.id))
  have pi : PT (fun r : ms_P × ℕ => r.2) := PT.snd PT.id
  unfold ms_enable
  exact PTD.ite (c := fun r : ms_P × ℕ => r.1.2.1.getD r.2 0 = ms_blank r.1.1 r.2)
    (PT.dec_eq (PT.listGetD px pi (PT.const 0)) (ms_blank_comp pc pi))
    (PTD.pure (PT.const true)) (PTD.flag (ms_lam_comp pc))

/-- **`cRefresh` runs in polynomial time.** -/
theorem cRefresh_ptd : PTD (fun p : Ctx × List ℕ × ℕ × ℕ => cRefresh p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have pc : PT (fun p : ms_P => p.1) := PT.fst PT.id
  have px : PT (fun p : ms_P => p.2.1) := PT.fst (PT.snd PT.id)
  have pa : PT (fun p : ms_P => p.2.2.1) := PT.fst (PT.snd (PT.snd PT.id))
  have pb : PT (fun p : ms_P => p.2.2.2) := PT.snd (PT.snd (PT.snd PT.id))
  have hsel : PTD (fun p : ms_P =>
      (cEligible p.1 p.2.1 p.2.2.1 p.2.2.2).filterM (ms_enable p.1 p.2.1)) :=
    PTD.filterM (xs := fun p : ms_P => cEligible p.1 p.2.1 p.2.2.1 p.2.2.2)
      (p := fun p i => ms_enable p.1 p.2.1 i) (ms_cEligible_comp pc px pa pb) ms_enable_ptd
  have h1 := PTD.bind (d := fun p : ms_P =>
      (cEligible p.1 p.2.1 p.2.2.1 p.2.2.2).filterM (ms_enable p.1 p.2.1))
    (f := fun p en => (cEdgesE p.1 p.2.1 p.2.2.1 p.2.2.2).filterM
        (fun e => Estimator.flag (1 - ms_gam (ms_gamT p.1) e)) >>= fun im =>
      (cEligible p.1 p.2.1 p.2.2.1 p.2.2.2).filterM (fun _ => Estimator.toss)
        >>= fun ori => (pure (ms_apply p.2.1 p.2.2.1 p.2.2.2
          (cFlipSet p.1 p.2.1 p.2.2.1 p.2.2.2 en ori im)) : Draw (List ℕ)))
    hsel ms_stage2_ptd
  have h := PTD.ite (c := fun p : ms_P => p.2.2.1 = p.2.2.2) (PT.dec_eq pa pb) (PTD.pure px) h1
  exact h.congr fun p w => rfl

/-- **`cStep` runs in polynomial time.** -/
theorem cStep_ptd : PTD (fun p : Ctx × List ℕ => cStep p.1 p.2) := by
  -- the last stage, after the hold coin and the two label indices
  have tc : PT (fun t : (((Ctx × List ℕ) × Bool) × ℕ) × ℕ => t.1.1.1.1) :=
    PT.fst (PT.fst (PT.fst (PT.fst PT.id)))
  have tx : PT (fun t : (((Ctx × List ℕ) × Bool) × ℕ) × ℕ => t.1.1.1.2) :=
    PT.snd (PT.fst (PT.fst (PT.fst PT.id)))
  have ta : PT (fun t : (((Ctx × List ℕ) × Bool) × ℕ) × ℕ => t.1.2) := PT.snd (PT.fst PT.id)
  have tb : PT (fun t : (((Ctx × List ℕ) × Bool) × ℕ) × ℕ => t.2) := PT.snd PT.id
  have hl := ms_labels_comp tc
  have hcond : PT (fun t : (((Ctx × List ℕ) × Bool) × ℕ) × ℕ =>
      decide (((ms_labels t.1.1.1.1)[t.1.2]?.isSome &&
        (ms_labels t.1.1.1.1)[t.2]?.isSome) = true)) :=
    (PT.and (PT.isSome (PT.getElem? hl ta)) (PT.isSome (PT.getElem? hl tb))).congr
      fun t => (Bool.decide_eq_true).symm
  have hargs : PT (fun t : (((Ctx × List ℕ) × Bool) × ℕ) × ℕ =>
      (t.1.1.1.1, t.1.1.1.2, (ms_labels t.1.1.1.1).getD t.1.2 0,
        (ms_labels t.1.1.1.1).getD t.2 0)) :=
    PT.prodMk tc (PT.prodMk tx (PT.prodMk (PT.listGetD hl ta (PT.const 0))
      (PT.listGetD hl tb (PT.const 0))))
  have hlast : PTD (fun t : (((Ctx × List ℕ) × Bool) × ℕ) × ℕ =>
      if ((ms_labels t.1.1.1.1)[t.1.2]?.isSome && (ms_labels t.1.1.1.1)[t.2]?.isSome) = true
      then cRefresh t.1.1.1.1 t.1.1.1.2 ((ms_labels t.1.1.1.1).getD t.1.2 0)
        ((ms_labels t.1.1.1.1).getD t.2 0)
      else pure t.1.1.1.2) :=
    PTD.ite hcond (dp_comp cRefresh_ptd hargs) (PTD.pure tx)
  -- the second label index
  have sc : PT (fun t : ((Ctx × List ℕ) × Bool) × ℕ => t.1.1.1) := PT.fst (PT.fst (PT.fst PT.id))
  have h2 := PTD.bind (d := fun t : ((Ctx × List ℕ) × Bool) × ℕ => Estimator.bits (ms_r t.1.1.1))
    (f := fun t b =>
      if ((ms_labels t.1.1.1)[t.2]?.isSome && (ms_labels t.1.1.1)[b]?.isSome) = true
      then cRefresh t.1.1.1 t.1.1.2 ((ms_labels t.1.1.1).getD t.2 0)
        ((ms_labels t.1.1.1).getD b 0)
      else pure t.1.1.2)
    (PTD.bits (ms_r_comp sc)) hlast
  -- the first label index
  have uc : PT (fun u : (Ctx × List ℕ) × Bool => u.1.1) := PT.fst (PT.fst PT.id)
  have h3 := PTD.bind (d := fun u : (Ctx × List ℕ) × Bool => Estimator.bits (ms_r u.1.1))
    (f := fun u a => Estimator.bits (ms_r u.1.1) >>= fun b =>
      if ((ms_labels u.1.1)[a]?.isSome && (ms_labels u.1.1)[b]?.isSome) = true
      then cRefresh u.1.1 u.1.2 ((ms_labels u.1.1).getD a 0) ((ms_labels u.1.1).getD b 0)
      else pure u.1.2)
    (PTD.bits (ms_r_comp uc)) h2
  -- the hold coin
  have hmove : PT (fun u : (Ctx × List ℕ) × Bool => decide ((!u.2) = true)) :=
    (PT.not (PT.snd PT.id)).congr fun u => by cases u.2 <;> rfl
  have h4 := PTD.ite (c := fun u : (Ctx × List ℕ) × Bool => (!u.2) = true) hmove
    (PTD.pure (PT.snd (PT.fst PT.id))) h3
  have h5 := PTD.bind (d := fun _ : Ctx × List ℕ => Estimator.toss)
    (f := fun p move => if (!move) = true then (pure p.2 : Draw (List ℕ)) else
      Estimator.bits (ms_r p.1) >>= fun a => Estimator.bits (ms_r p.1) >>= fun b =>
        if ((ms_labels p.1)[a]?.isSome && (ms_labels p.1)[b]?.isSome) = true
        then cRefresh p.1 p.2 ((ms_labels p.1).getD a 0) ((ms_labels p.1).getD b 0)
        else pure p.2)
    PTD.toss h4
  exact h5.congr fun p w => rfl


/-! ## Shape of the result (for iterating the step) -/

theorem ms_apply_shape (xs : List ℕ) (a b : ℕ) (F : List ℕ) :
    (ms_apply xs a b F).length = xs.length ∧ ∀ y ∈ ms_apply xs a b F, y ∈ xs ∨ y = a ∨ y = b := by
  refine ⟨by simp [ms_apply], fun y hy => ?_⟩
  unfold ms_apply at hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at hi
  have hg : xs.getD i 0 ∈ xs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  by_cases hF : i ∈ F
  · rw [if_pos hF]
    unfold exchange
    by_cases h1 : xs.getD i 0 = a
    · rw [if_pos h1]; exact Or.inr (Or.inr rfl)
    · rw [if_neg h1]
      by_cases h2 : xs.getD i 0 = b
      · rw [if_pos h2]; exact Or.inr (Or.inl rfl)
      · rw [if_neg h2]; exact Or.inl hg
  · rw [if_neg hF]
    exact Or.inl hg

theorem ms_refresh_shape (c : Ctx) (xs : List ℕ) (a b : ℕ) (w : Bit.Bits) (ys : List ℕ)
    (w' : Bit.Bits) (h : (cRefresh c xs a b).run w = some (ys, w')) :
    ys.length = xs.length ∧ ∀ y ∈ ys, y ∈ xs ∨ y = a ∨ y = b := by
  unfold cRefresh at h
  by_cases hab : a = b
  · rw [if_pos hab] at h
    have h' : (some (xs, w) : Option (List ℕ × Bit.Bits)) = some (ys, w') := h
    cases h'
    exact ⟨rfl, fun y hy => Or.inl hy⟩
  · rw [if_neg hab] at h
    obtain ⟨en, w1, _, h1⟩ := dp_bind_some h
    obtain ⟨im, w2, _, h2⟩ := dp_bind_some h1
    obtain ⟨ori, w3, _, h3⟩ := dp_bind_some h2
    have h3' : (some (ms_apply xs a b (cFlipSet c xs a b en ori im), w3) :
        Option (List ℕ × Bit.Bits)) = some (ys, w') := h3
    cases h3'
    exact ms_apply_shape xs a b _

theorem ms_getD_mem {l : List ℕ} {a : ℕ} (h : l[a]?.isSome = true) : l.getD a 0 ∈ l := by
  have ha : a < l.length := by simpa using h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  exact List.getElem_mem ha

/-- **Shape of a step.** A successful concrete step keeps the length of the state, and every
entry of the result is an entry of the state or a label of the context. -/
theorem ms_step_shape (c : Ctx) (xs : List ℕ) (w : Bit.Bits) (ys : List ℕ) (w' : Bit.Bits)
    (h : (cStep c xs).run w = some (ys, w')) :
    ys.length = xs.length ∧ ∀ y ∈ ys, y ∈ xs ∨ y ∈ ms_labels c := by
  unfold cStep at h
  obtain ⟨move, w1, _, h1⟩ := dp_bind_some h
  cases move
  · rw [if_pos (by decide)] at h1
    have h' : (some (xs, w1) : Option (List ℕ × Bit.Bits)) = some (ys, w') := h1
    cases h'
    exact ⟨rfl, fun y hy => Or.inl hy⟩
  · rw [if_neg (by decide)] at h1
    obtain ⟨a, w2, _, h2⟩ := dp_bind_some h1
    obtain ⟨b, w3, _, h3⟩ := dp_bind_some h2
    by_cases hc : ((ms_labels c)[a]?.isSome && (ms_labels c)[b]?.isSome) = true
    · rw [if_pos hc] at h3
      rw [Bool.and_eq_true] at hc
      obtain ⟨hl, hm⟩ := ms_refresh_shape c xs _ _ w3 ys w' h3
      refine ⟨hl, fun y hy => ?_⟩
      rcases hm y hy with h | h | h
      · exact Or.inl h
      · rw [h]; exact Or.inr (ms_getD_mem hc.1)
      · rw [h]; exact Or.inr (ms_getD_mem hc.2)
    · rw [if_neg hc] at h3
      have h' : (some (xs, w3) : Option (List ℕ × Bit.Bits)) = some (ys, w') := h3
      cases h'
      exact ⟨rfl, fun y hy => Or.inl hy⟩

end Forest.Est
