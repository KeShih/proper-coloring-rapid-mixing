import Endpoint.External.RouteProbabilityChain

/-! # Records and reverse kernels for uniform chains (`route:record`)

Each source `u` runs its own uniform chain from `start u` with weight `w u`.
Label every step of a run. Suppose that every forward step, at a reachable
state, is dominated by `c` times a reverse kernel `Q` that depends only on the
time and the label, with row sums at most one. Then the weighted mass of the
runs with a prescribed label sequence that end at `y` is at most `M` times the
product of the factors, where `M` bounds the total weight of the sources with
a common start (`record_bound`). The reverse branches may lead to different
starts; summing the start weights at each start first is what makes the
bound uniform. Summing over the realised label sequences bounds the visit
mass (`visits_le`).
-/

open Finset

namespace Endpoint.External.RouteChain

namespace UChain

variable {σ : Type*} [DecidableEq σ] (C : UChain σ)

/-- The step kernel. -/
noncomputable def kernel (k : ℕ) (s t : σ) : ℝ :=
  if t ∈ C.opts k s then 1 / ((C.opts k s).card : ℝ) else 0

/-- `s` is reached at time `k` from `s₀`. -/
def Reach (s₀ : σ) (k : ℕ) (s : σ) : Prop := ∃ l ∈ C.runs 0 k s₀, stateAt s₀ l k = s

end UChain

variable {σ Λ U : Type*} [DecidableEq σ] [DecidableEq Λ]

/-- The labels of the steps of a run. -/
def labelList (lab : ℕ → σ → σ → Λ) (s : σ) (l : List σ) : List Λ :=
  (List.range l.length).map fun j => lab j (UChain.stateAt s l j) (UChain.stateAt s l (j + 1))

/-- The product of the factors of a label sequence. -/
def factorProd (c : ℕ → Λ → ℝ) (ls : List Λ) : ℝ := (ls.mapIdx fun j x => c j x).prod

omit [DecidableEq σ] in
private theorem stateAt_append_le {s t : σ} {l : List σ} {j : ℕ} (hj : j ≤ l.length) :
    UChain.stateAt s (l ++ [t]) j = UChain.stateAt s l j := by
  unfold UChain.stateAt
  cases j with
  | zero => rfl
  | succ j =>
    simp only [List.getD_cons_succ]
    exact List.getD_append _ _ _ _ (by omega)

omit [DecidableEq σ] in
private theorem stateAt_append_last {s t : σ} {l : List σ} :
    UChain.stateAt s (l ++ [t]) (l.length + 1) = t := by
  simp [UChain.stateAt]

omit [DecidableEq σ] [DecidableEq Λ] in
private theorem labelList_length {lab : ℕ → σ → σ → Λ} {s : σ} {l : List σ} :
    (labelList lab s l).length = l.length := by
  simp [labelList]

omit [DecidableEq σ] [DecidableEq Λ] in
private theorem labelList_append {lab : ℕ → σ → σ → Λ} {s t : σ} {l : List σ} :
    labelList lab s (l ++ [t]) =
      labelList lab s l ++ [lab l.length (UChain.stateAt s l l.length) t] := by
  unfold labelList
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [stateAt_append_le (by omega), stateAt_append_le (by omega)]
  · simp only [List.map_cons, List.map_nil]
    rw [stateAt_append_le le_rfl, stateAt_append_last]

omit [DecidableEq Λ] in
private theorem factorProd_append (c : ℕ → Λ → ℝ) (ls : List Λ) (x : Λ) :
    factorProd c (ls ++ [x]) = factorProd c ls * c ls.length x := by
  simp [factorProd, List.mapIdx_concat, List.prod_append]

omit [DecidableEq Λ] in
private theorem factorProd_nonneg {c : ℕ → Λ → ℝ} (hc : ∀ k x, 0 ≤ c k x) (ls : List Λ) :
    0 ≤ factorProd c ls := by
  induction ls using List.reverseRecOn with
  | nil => simp [factorProd]
  | append_singleton ls x ih => rw [factorProd_append]; exact mul_nonneg ih (hc _ _)

private theorem sum_runs_succ (C : UChain σ) (k n : ℕ) (s : σ) (f : List σ → ℝ) :
    ∑ l ∈ C.runs k (n + 1) s, f l =
      ∑ l ∈ C.runs k n s, ∑ t ∈ C.opts (k + n) (UChain.stateAt s l n), f (l ++ [t]) := by
  rw [← Finset.sum_sigma (C.runs k n s) (fun l => C.opts (k + n) (UChain.stateAt s l n))
    (fun p => f (p.1 ++ [p.2]))]
  have hsplit : ∀ l ∈ C.runs k (n + 1) s, l.take n ++ [UChain.stateAt s l (n + 1)] = l := by
    intro l hl
    have hlen := C.length_of_mem_runs hl
    rcases List.eq_nil_or_concat' l with h | ⟨L, b, rfl⟩
    · subst h; simp at hlen
    · simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      subst hlen
      rw [stateAt_append_last]
      simp
  refine Finset.sum_nbij' (fun l => ⟨l.take n, UChain.stateAt s l (n + 1)⟩)
    (fun p => p.1 ++ [p.2]) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_sigma]
    refine ⟨C.take_mem_runs hl (Nat.le_succ n), ?_⟩
    rw [UChain.stateAt_take le_rfl]
    exact C.step_mem hl (Nat.lt_succ_self n)
  · rintro ⟨l, t⟩ hp
    simp only [Finset.mem_sigma] at hp
    obtain ⟨hl, ht⟩ := hp
    have hlen := C.length_of_mem_runs hl
    dsimp only
    refine C.mem_runs_of_steps (by simp [hlen]) ?_
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [stateAt_append_le (by omega), stateAt_append_le (by omega)]
      exact C.step_mem hl hj
    · rw [stateAt_append_le (by omega)]
      have : UChain.stateAt s (l ++ [t]) (j + 1) = t := by
        rw [← hlen]; exact stateAt_append_last
      rw [this]; exact ht
  · intro l hl
    exact hsplit l hl
  · rintro ⟨l, t⟩ hp
    simp only [Finset.mem_sigma] at hp
    have hlen := C.length_of_mem_runs hp.1
    subst hlen
    dsimp only
    rw [stateAt_append_last]
    simp
  · intro l hl
    dsimp only
    rw [hsplit l hl]

/-- The mass of the runs from `s` of `n` steps with label list `ls` ending at `y`. -/
private noncomputable def mass (C : UChain σ) (s : σ) (labu : ℕ → σ → σ → Λ) (n : ℕ) (y : σ)
    (ls : List Λ) : ℝ :=
  ∑ l ∈ (C.runs 0 n s).filter (fun l => labelList labu s l = ls ∧ UChain.stateAt s l n = y),
    C.prob 0 s l

private theorem mass_nonneg (C : UChain σ) (s : σ) (labu : ℕ → σ → σ → Λ) (n : ℕ) (y : σ)
    (ls : List Λ) : 0 ≤ mass C s labu n y ls :=
  Finset.sum_nonneg fun _ _ => C.prob_nonneg _ _ _

private theorem mass_eq_zero (C : UChain σ) (s : σ) (labu : ℕ → σ → σ → Λ) {n : ℕ} (y : σ)
    {ls : List Λ} (h : ls.length ≠ n) : mass C s labu n y ls = 0 := by
  unfold mass
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  rintro l hl ⟨h1, _⟩
  apply h
  rw [← h1, labelList_length, C.length_of_mem_runs hl]

private theorem mass_zero (C : UChain σ) (s : σ) (labu : ℕ → σ → σ → Λ) (y : σ)
    (ls : List Λ) : mass C s labu 0 y ls = if ls = [] ∧ s = y then 1 else 0 := by
  unfold mass
  rw [UChain.runs_zero, Finset.filter_singleton]
  have h1 : labelList labu s [] = [] := by simp [labelList]
  have h2 : UChain.stateAt s [] 0 = s := rfl
  have h3 : C.prob 0 s [] = 1 := by simp [UChain.prob]
  rw [h1, h2]
  by_cases h : ls = [] ∧ s = y
  · obtain ⟨rfl, rfl⟩ := h
    simp [h3]
  · rw [if_neg (by tauto), if_neg h, Finset.sum_empty]

private theorem mass_succ_le (C : UChain σ) (s : σ) (labu : ℕ → σ → σ → Λ)
    (Q : ℕ → Λ → σ → σ → ℝ) (c : ℕ → Λ → ℝ)
    (hQ : ∀ k x t s, 0 ≤ Q k x t s) (hc : ∀ k x, 0 ≤ c k x)
    (hdom : ∀ k s' t, C.Reach s k s' → t ∈ C.opts k s' →
      C.kernel k s' t ≤ c k (labu k s' t) * Q k (labu k s' t) t s')
    (n : ℕ) (y : σ) (ls : List Λ) (x : Λ) :
    mass C s labu (n + 1) y (ls ++ [x]) ≤
      c n x * ∑ l ∈ C.runs 0 n s, if labelList labu s l = ls then
        C.prob 0 s l * Q n x y (UChain.stateAt s l n) else 0 := by
  unfold mass
  rw [Finset.sum_filter, sum_runs_succ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have hlen := C.length_of_mem_runs hl
  simp only [zero_add]
  set st := UChain.stateAt s l n with hst
  have hterm : ∀ t ∈ C.opts n st,
      (if labelList labu s (l ++ [t]) = ls ++ [x] ∧ UChain.stateAt s (l ++ [t]) (n + 1) = y
        then C.prob 0 s (l ++ [t]) else 0) =
      if t = y then (if labelList labu s l = ls ∧ labu n st t = x then
        C.prob 0 s l * C.kernel n st t else 0) else 0 := by
    intro t ht
    have e1 : labelList labu s (l ++ [t]) = labelList labu s l ++ [labu n st t] := by
      rw [labelList_append, hlen]
    have e2 : UChain.stateAt s (l ++ [t]) (n + 1) = t := by
      rw [← hlen]; exact stateAt_append_last
    have e3 : C.prob 0 s (l ++ [t]) = C.prob 0 s l * C.kernel n st t := by
      rw [C.prob_append, hlen, zero_add, ← hst]
      simp [UChain.prob, UChain.kernel, ht]
    have e4 : labelList labu s l ++ [labu n st t] = ls ++ [x] ↔
        labelList labu s l = ls ∧ labu n st t = x := by
      constructor
      · intro h
        have := List.append_inj' h rfl
        simpa using this
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    rw [e1, e2, e3]
    by_cases hty : t = y
    · subst hty
      simp only [and_true, if_true]
      by_cases hc' : labelList labu s l = ls ∧ labu n st t = x
      · rw [if_pos (e4.mpr hc'), if_pos hc']
      · rw [if_neg (fun h => hc' (e4.mp h)), if_neg hc']
    · simp [hty]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hR : 0 ≤ (if labelList labu s l = ls then C.prob 0 s l * Q n x y st else 0) := by
    split_ifs
    · exact mul_nonneg (C.prob_nonneg _ _ _) (hQ _ _ _ _)
    · exact le_rfl
  by_cases hy : y ∈ C.opts n st
  · rw [if_pos hy]
    by_cases hcond : labelList labu s l = ls ∧ labu n st y = x
    · rw [if_pos hcond, if_pos hcond.1]
      have hk := hdom n st y ⟨l, hl, rfl⟩ hy
      rw [hcond.2] at hk
      calc C.prob 0 s l * C.kernel n st y ≤ C.prob 0 s l * (c n x * Q n x y st) :=
            mul_le_mul_of_nonneg_left hk (C.prob_nonneg _ _ _)
        _ = c n x * (C.prob 0 s l * Q n x y st) := by ring
    · rw [if_neg hcond]
      exact mul_nonneg (hc _ _) hR
  · rw [if_neg hy]
    exact mul_nonneg (hc _ _) hR

private theorem sum_split_end (C : UChain σ) (s : σ) (labu : ℕ → σ → σ → Λ) (n : ℕ)
    (ls : List Λ) (g : σ → ℝ) (T : Finset σ)
    (hT : ∀ l ∈ C.runs 0 n s, UChain.stateAt s l n ∈ T) :
    ∑ l ∈ C.runs 0 n s, (if labelList labu s l = ls then
        C.prob 0 s l * g (UChain.stateAt s l n) else 0) =
      ∑ t ∈ T, g t * mass C s labu n t ls := by
  unfold mass
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : labelList labu s l = ls
  · simp only [h, true_and, if_true]
    rw [Finset.sum_eq_single_of_mem (UChain.stateAt s l n) (hT l hl)]
    · rw [if_pos rfl]; ring
    · intro t _ ht
      rw [if_neg (Ne.symm ht), mul_zero]
  · simp [h]

private theorem record_aux (us : Finset U) (C : U → UChain σ) (start : U → σ) (w : U → ℝ)
    (hw : ∀ u, 0 ≤ w u) (lab : U → ℕ → σ → σ → Λ) (Q : ℕ → Λ → σ → σ → ℝ) (c : ℕ → Λ → ℝ)
    (hQ : ∀ k x t s, 0 ≤ Q k x t s) (hrow : ∀ k x t (F : Finset σ), ∑ s ∈ F, Q k x t s ≤ 1)
    (hc : ∀ k x, 0 ≤ c k x)
    (hdom : ∀ u ∈ us, ∀ k s t, (C u).Reach (start u) k s → t ∈ (C u).opts k s →
      (C u).kernel k s t ≤ c k (lab u k s t) * Q k (lab u k s t) t s)
    {M : ℝ} (hM : ∀ x, ∑ u ∈ us.filter (fun u => start u = x), w u ≤ M) (n : ℕ) :
    ∀ (y : σ) (ls : List Λ),
      ∑ u ∈ us, w u * mass (C u) (start u) (lab u) n y ls ≤ M * factorProd c ls := by
  have hM0 : ∀ y : σ, 0 ≤ M := fun y =>
    le_trans (Finset.sum_nonneg fun u _ => hw u) (hM y)
  induction n with
  | zero =>
    intro y ls
    simp_rw [mass_zero]
    by_cases hls : ls = []
    · subst hls
      simp only [true_and, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      simpa [factorProd] using hM y
    · simp only [hls, false_and, if_false, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (hM0 y) (factorProd_nonneg hc ls)
  | succ n ih =>
    intro y ls
    by_cases hlen : ls.length = n + 1
    · obtain ⟨ls', x, rfl⟩ : ∃ ls' x, ls = ls' ++ [x] := by
        rcases List.eq_nil_or_concat' ls with h | h
        · subst h; simp at hlen
        · exact h
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      set T : Finset σ := us.biUnion fun u =>
        ((C u).runs 0 n (start u)).image fun l => UChain.stateAt (start u) l n with hTdef
      have hT : ∀ u ∈ us, ∀ l ∈ (C u).runs 0 n (start u), UChain.stateAt (start u) l n ∈ T := by
        intro u hu l hl
        rw [hTdef, Finset.mem_biUnion]
        exact ⟨u, hu, Finset.mem_image_of_mem _ hl⟩
      have hfp := factorProd_nonneg hc ls'
      calc ∑ u ∈ us, w u * mass (C u) (start u) (lab u) (n + 1) y (ls' ++ [x])
          ≤ ∑ u ∈ us, w u * (c n x * ∑ t ∈ T, Q n x y t * mass (C u) (start u) (lab u) n t ls') := by
            apply Finset.sum_le_sum
            intro u hu
            apply mul_le_mul_of_nonneg_left _ (hw u)
            rw [← sum_split_end (C u) (start u) (lab u) n ls' (fun t => Q n x y t) T (hT u hu)]
            exact mass_succ_le (C u) (start u) (lab u) Q c hQ hc (hdom u hu) n y ls' x
        _ = c n x * ∑ t ∈ T, Q n x y t *
              ∑ u ∈ us, w u * mass (C u) (start u) (lab u) n t ls' := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro t _
            apply Finset.sum_congr rfl
            intro u _
            ring
        _ ≤ c n x * ∑ t ∈ T, Q n x y t * (M * factorProd c ls') := by
            apply mul_le_mul_of_nonneg_left _ (hc _ _)
            apply Finset.sum_le_sum
            intro t _
            exact mul_le_mul_of_nonneg_left (ih t ls') (hQ _ _ _ _)
        _ = c n x * (M * factorProd c ls') * ∑ t ∈ T, Q n x y t := by
            rw [← Finset.sum_mul]; ring
        _ ≤ c n x * (M * factorProd c ls') * 1 := by
            apply mul_le_mul_of_nonneg_left (hrow n x y T)
            exact mul_nonneg (hc _ _) (mul_nonneg (hM0 y) hfp)
        _ = M * factorProd c (ls' ++ [x]) := by
            rw [factorProd_append, hlen]; ring
    · simp only [mass_eq_zero _ _ _ _ hlen, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (hM0 y) (factorProd_nonneg hc ls)

/-- `route:record` for uniform chains. -/
theorem record_bound (us : Finset U) (C : U → UChain σ) (start : U → σ) (w : U → ℝ)
    (hw : ∀ u, 0 ≤ w u) (lab : U → ℕ → σ → σ → Λ) (Q : ℕ → Λ → σ → σ → ℝ) (c : ℕ → Λ → ℝ)
    (hQ : ∀ k x t s, 0 ≤ Q k x t s) (hrow : ∀ k x t (F : Finset σ), ∑ s ∈ F, Q k x t s ≤ 1)
    (hc : ∀ k x, 0 ≤ c k x)
    (hdom : ∀ u ∈ us, ∀ k s t, (C u).Reach (start u) k s → t ∈ (C u).opts k s →
      (C u).kernel k s t ≤ c k (lab u k s t) * Q k (lab u k s t) t s)
    {M : ℝ} (hM : ∀ x, ∑ u ∈ us.filter (fun u => start u = x), w u ≤ M)
    (n : ℕ) (y : σ) (ls : List Λ) :
    ∑ u ∈ us, w u * ∑ l ∈ ((C u).runs 0 n (start u)).filter
        (fun l => labelList (lab u) (start u) l = ls ∧ UChain.stateAt (start u) l n = y),
        (C u).prob 0 (start u) l ≤ M * factorProd c ls := by
  exact record_aux us C start w hw lab Q c hQ hrow hc hdom hM n y ls

/-- The label sequences realised by runs of length `n` ending at `y`. -/
def realized (us : Finset U) (C : U → UChain σ) (start : U → σ) (lab : U → ℕ → σ → σ → Λ)
    (n : ℕ) (y : σ) : Finset (List Λ) :=
  us.biUnion fun u => (((C u).runs 0 n (start u)).filter
    (fun l => UChain.stateAt (start u) l n = y)).image (labelList (lab u) (start u))

/-- The visit mass at `y` is at most `M` times the sum of the factors of the
realised label sequences. -/
theorem visits_le (us : Finset U) (C : U → UChain σ) (start : U → σ) (w : U → ℝ)
    (hw : ∀ u, 0 ≤ w u) (lab : U → ℕ → σ → σ → Λ) (Q : ℕ → Λ → σ → σ → ℝ) (c : ℕ → Λ → ℝ)
    (hQ : ∀ k x t s, 0 ≤ Q k x t s) (hrow : ∀ k x t (F : Finset σ), ∑ s ∈ F, Q k x t s ≤ 1)
    (hc : ∀ k x, 0 ≤ c k x)
    (hdom : ∀ u ∈ us, ∀ k s t, (C u).Reach (start u) k s → t ∈ (C u).opts k s →
      (C u).kernel k s t ≤ c k (lab u k s t) * Q k (lab u k s t) t s)
    {M : ℝ} (hM : ∀ x, ∑ u ∈ us.filter (fun u => start u = x), w u ≤ M) (n : ℕ) (y : σ) :
    ∑ u ∈ us, w u * ∑ l ∈ ((C u).runs 0 n (start u)).filter
        (fun l => UChain.stateAt (start u) l n = y), (C u).prob 0 (start u) l ≤
      M * ∑ ls ∈ realized us C start lab n y, factorProd c ls := by
  have hsplit : ∀ u ∈ us, ∑ l ∈ ((C u).runs 0 n (start u)).filter
      (fun l => UChain.stateAt (start u) l n = y), (C u).prob 0 (start u) l =
      ∑ ls ∈ realized us C start lab n y, ∑ l ∈ ((C u).runs 0 n (start u)).filter
        (fun l => labelList (lab u) (start u) l = ls ∧ UChain.stateAt (start u) l n = y),
        (C u).prob 0 (start u) l := by
    intro u hu
    rw [← Finset.sum_fiberwise_of_maps_to (g := labelList (lab u) (start u))
      (t := realized us C start lab n y)]
    · apply Finset.sum_congr rfl
      intro ls _
      rw [Finset.filter_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      apply Finset.filter_congr
      intro l _
      exact and_comm
    · intro l hl
      unfold realized
      rw [Finset.mem_biUnion]
      exact ⟨u, hu, Finset.mem_image_of_mem _ hl⟩
  calc ∑ u ∈ us, w u * ∑ l ∈ ((C u).runs 0 n (start u)).filter
        (fun l => UChain.stateAt (start u) l n = y), (C u).prob 0 (start u) l
      = ∑ ls ∈ realized us C start lab n y, ∑ u ∈ us, w u * ∑ l ∈ ((C u).runs 0 n (start u)).filter
        (fun l => labelList (lab u) (start u) l = ls ∧ UChain.stateAt (start u) l n = y),
        (C u).prob 0 (start u) l := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u hu
        rw [hsplit u hu, Finset.mul_sum]
    _ ≤ ∑ ls ∈ realized us C start lab n y, M * factorProd c ls := by
        apply Finset.sum_le_sum
        intro ls _
        exact record_bound us C start w hw lab Q c hQ hrow hc hdom hM n y ls
    _ = M * ∑ ls ∈ realized us C start lab n y, factorProd c ls := by
        rw [Finset.mul_sum]

end Endpoint.External.RouteChain
