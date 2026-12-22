import Endpoint.External.RouteDefs

/-! # Walks on the colouring space

A walk of length `n` is a sequence of proper colourings `y 0, …, y n` in which
step `k` changes only sites of the block `part (blk k)`. Sequential
single-site recolourings, concatenations and reversals of walks are walks.
A walk of length at most `N` gives a padded path `Fin (N+1) → Ω` whose steps
keep the block means: the `move` field of `Routing.Paths`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Route

section Seq

variable {W C : Type*} [Fintype W] [DecidableEq W] [DecidableEq C] {G : SimpleGraph W}
  [DecidableRel G.Adj] {L : W → Finset C}

/-- Recolour the sites of `l` in order: after `k` steps the first `k` sites carry `c`. -/
def seqRecolor (l : List W) (c x : W → C) (k : ℕ) : W → C :=
  overwrite (l.take k).toFinset c x

/-- Step `k` of the sequential recolouring is legal at the current colouring. -/
def SeqLegal (G : SimpleGraph W) (L : W → Finset C) (l : List W) (c x : W → C) : Prop :=
  ∀ k (hk : k < l.length), c (l[k]'hk) ∈ L (l[k]'hk) ∧
    ∀ w, G.Adj (l[k]'hk) w → seqRecolor l c x k w ≠ c (l[k]'hk)

omit [Fintype W] [DecidableEq C] in
theorem seqRecolor_zero (l : List W) (c x : W → C) : seqRecolor l c x 0 = x := by
  unfold seqRecolor
  simp [overwrite_empty]

omit [Fintype W] [DecidableEq C] in
theorem seqRecolor_of_length_le (l : List W) (c x : W → C) {k : ℕ} (hk : l.length ≤ k) :
    seqRecolor l c x k = overwrite l.toFinset c x := by
  unfold seqRecolor
  rw [List.take_of_length_le hk]

omit [Fintype W] in
omit [DecidableEq W] in
private lemma mem_take_succ_iff {l : List W} {k : ℕ} (hk : k < l.length) (v : W) :
    v ∈ l.take (k + 1) ↔ v ∈ l.take k ∨ v = l[k]'hk := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
    List.mem_singleton]

omit [Fintype W] [DecidableEq C] in
theorem seqRecolor_succ {l : List W} (_hl : l.Nodup) (c x : W → C) {k : ℕ} (hk : k < l.length) :
    seqRecolor l c x (k + 1) = recolor (seqRecolor l c x k) (l[k]'hk) (c (l[k]'hk)) := by
  funext v
  by_cases hv : v = l[k]'hk
  · subst hv
    have hm : l[k]'hk ∈ (l.take (k + 1)).toFinset :=
      List.mem_toFinset.mpr ((mem_take_succ_iff hk _).mpr (Or.inr rfl))
    simp only [seqRecolor, recolor, Function.update_self]
    exact overwrite_of_mem hm
  · simp only [seqRecolor, recolor, Function.update_of_ne hv, overwrite, List.mem_toFinset,
      mem_take_succ_iff hk, hv, or_false]

/-- Every state of a legal sequential recolouring is proper. -/
theorem seqRecolor_mem {l : List W} (hl : l.Nodup) {c x : W → C} (hx : x ∈ Ω G L)
    (h : SeqLegal G L l c x) (k : ℕ) : seqRecolor l c x k ∈ Ω G L := by
  induction k with
  | zero => rw [seqRecolor_zero]; exact hx
  | succ k ih =>
    by_cases hk : k < l.length
    · rw [seqRecolor_succ hl c x hk]
      apply recolor_mem_Ω ih
      rw [avail, Finset.mem_filter]
      exact ⟨(h k hk).1, (h k hk).2⟩
    · rw [seqRecolor_of_length_le l c x (by omega : l.length ≤ k + 1),
        ← seqRecolor_of_length_le l c x (by omega : l.length ≤ k)]
      exact ih

omit [Fintype W] [DecidableEq C] in
/-- Only the `k`-th site changes at step `k`. -/
theorem seqRecolor_local {l : List W} (hl : l.Nodup) (c x : W → C) {k : ℕ}
    (hk : k < l.length) (v : W) (hv : v ≠ l[k]'hk) :
    seqRecolor l c x (k + 1) v = seqRecolor l c x k v := by
  rw [seqRecolor_succ hl c x hk]
  simp only [recolor, Function.update_of_ne hv]

end Seq

section Walk

variable {W C β : Type*} [Fintype W] [DecidableEq W] [DecidableEq C] {G : SimpleGraph W}
  [DecidableRel G.Adj] {L : W → Finset C}

/-- A walk of length `n`: proper states, and step `k` changes only the block `part (blk k)`. -/
def IsWalk (G : SimpleGraph W) [DecidableRel G.Adj] (L : W → Finset C)
    (part : β → Finset W) (y : ℕ → W → C) (n : ℕ) (blk : ℕ → β) : Prop :=
  (∀ k ≤ n, y k ∈ Ω G L) ∧ ∀ k < n, ∀ v, v ∉ part (blk k) → y (k + 1) v = y k v

/-- The block of each step of a list of single-site moves. -/
def listBlock (owner : W → β) (l : List W) (b₀ : β) : ℕ → β :=
  fun k => if h : k < l.length then owner (l[k]'h) else b₀

/-- Concatenate two sequences; the second starts at step `n₁`. -/
def walkConcat (y₁ : ℕ → W → C) (n₁ : ℕ) (y₂ : ℕ → W → C) : ℕ → W → C :=
  fun k => if k ≤ n₁ then y₁ k else y₂ (k - n₁)

def blkConcat (b₁ : ℕ → β) (n₁ : ℕ) (b₂ : ℕ → β) : ℕ → β :=
  fun k => if k < n₁ then b₁ k else b₂ (k - n₁)

/-- Run a sequence of length `n` backwards. -/
def walkReverse (y : ℕ → W → C) (n : ℕ) : ℕ → W → C := fun k => y (n - k)

def blkReverse (b : ℕ → β) (n : ℕ) : ℕ → β := fun k => b (n - 1 - k)

theorem IsWalk.seqRecolor {part : β → Finset W} {owner : W → β}
    (hown : ∀ v, v ∈ part (owner v)) {l : List W} (hl : l.Nodup) {c x : W → C}
    (hx : x ∈ Ω G L) (h : SeqLegal G L l c x) (b₀ : β) :
    IsWalk G L part (seqRecolor l c x) l.length (listBlock owner l b₀) := by
  refine ⟨fun k _ => seqRecolor_mem hl hx h k, fun k hk v hv => ?_⟩
  refine seqRecolor_local hl c x hk v fun e => hv ?_
  simp only [listBlock, hk, dite_true]
  rw [e]
  exact hown _

omit [Fintype W] [DecidableEq W] [DecidableEq C] in
theorem walkConcat_zero (y₁ : ℕ → W → C) (n₁ : ℕ) (y₂ : ℕ → W → C) :
    walkConcat y₁ n₁ y₂ 0 = y₁ 0 := by
  simp [walkConcat]

omit [Fintype W] [DecidableEq W] [DecidableEq C] in
theorem walkConcat_left (y₁ : ℕ → W → C) (n₁ : ℕ) (y₂ : ℕ → W → C) {k : ℕ} (hk : k ≤ n₁) :
    walkConcat y₁ n₁ y₂ k = y₁ k := by
  simp [walkConcat, hk]

omit [Fintype W] [DecidableEq W] [DecidableEq C] in
theorem walkConcat_right {y₁ : ℕ → W → C} {n₁ : ℕ} {y₂ : ℕ → W → C} (hj : y₁ n₁ = y₂ 0)
    (k : ℕ) : walkConcat y₁ n₁ y₂ (n₁ + k) = y₂ k := by
  unfold walkConcat
  split_ifs with h
  · have hk0 : k = 0 := by omega
    subst hk0
    simpa using hj
  · congr 1
    omega

theorem IsWalk.concat {part : β → Finset W} {y₁ y₂ : ℕ → W → C} {n₁ n₂ : ℕ}
    {b₁ b₂ : ℕ → β} (h₁ : IsWalk G L part y₁ n₁ b₁) (h₂ : IsWalk G L part y₂ n₂ b₂)
    (hj : y₁ n₁ = y₂ 0) :
    IsWalk G L part (walkConcat y₁ n₁ y₂) (n₁ + n₂) (blkConcat b₁ n₁ b₂) := by
  refine ⟨fun k hk => ?_, fun k hk v hv => ?_⟩
  · by_cases hk1 : k ≤ n₁
    · rw [walkConcat_left y₁ n₁ y₂ hk1]
      exact h₁.1 k hk1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk1)
      rw [walkConcat_right hj]
      exact h₂.1 j (by omega)
  · by_cases hk1 : k < n₁
    · rw [walkConcat_left y₁ n₁ y₂ (by omega), walkConcat_left y₁ n₁ y₂ (by omega)]
      have hb : blkConcat b₁ n₁ b₂ k = b₁ k := by simp [blkConcat, hk1]
      rw [hb] at hv
      exact h₁.2 k hk1 v hv
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk1)
      have hb : blkConcat b₁ n₁ b₂ (n₁ + j) = b₂ j := by
        simp only [blkConcat, hk1, if_false]
        congr 1
        omega
      rw [hb] at hv
      rw [show n₁ + j + 1 = n₁ + (j + 1) by omega, walkConcat_right hj, walkConcat_right hj]
      exact h₂.2 j (by omega) v hv

omit [Fintype W] [DecidableEq W] [DecidableEq C] in
theorem walkReverse_zero (y : ℕ → W → C) (n : ℕ) : walkReverse y n 0 = y n := by
  simp [walkReverse]

omit [Fintype W] [DecidableEq W] [DecidableEq C] in
theorem walkReverse_self (y : ℕ → W → C) (n : ℕ) : walkReverse y n n = y 0 := by
  simp [walkReverse]

theorem IsWalk.reverse {part : β → Finset W} {y : ℕ → W → C} {n : ℕ} {b : ℕ → β}
    (h : IsWalk G L part y n b) : IsWalk G L part (walkReverse y n) n (blkReverse b n) := by
  refine ⟨fun k _ => h.1 (n - k) (Nat.sub_le n k), fun k hk v hv => ?_⟩
  simp only [walkReverse]
  simp only [blkReverse] at hv
  have h1 : n - (k + 1) = n - 1 - k := by omega
  have h2 : n - k = n - 1 - k + 1 := by omega
  rw [h1, h2]
  exact (h.2 (n - 1 - k) (by omega) v hv).symm

end Walk

section Paths

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The padded path of a walk of length `n ≤ N`, as states of the colouring space. -/
def walkPath (P : BlockPartition G q) {y : ℕ → W → ℕ} {n : ℕ} {blk : ℕ → Fin P.blocks}
    (hw : IsWalk G (unifList q) P.part y n blk) (N : ℕ) :
    Fin (N + 1) → ↥(Ω G (unifList q)) :=
  fun k => ⟨y (min k n), hw.1 _ (min_le_right _ _)⟩

/-- The block of each step of a padded path. -/
def walkStep {β : Type*} (blk : ℕ → β) (N : ℕ) : Fin N → β := fun r => blk r

theorem walkPath_zero (P : BlockPartition G q) {y : ℕ → W → ℕ} {n : ℕ}
    {blk : ℕ → Fin P.blocks} (hw : IsWalk G (unifList q) P.part y n blk) (N : ℕ) :
    (walkPath P hw N 0).val = y 0 := by
  simp [walkPath]

theorem walkPath_last (P : BlockPartition G q) {y : ℕ → W → ℕ} {n : ℕ}
    {blk : ℕ → Fin P.blocks} (hw : IsWalk G (unifList q) P.part y n blk) {N : ℕ} (hn : n ≤ N) :
    (walkPath P hw N (Fin.last N)).val = y n := by
  simp [walkPath, Fin.val_last, min_eq_right hn]

/-- Every step of the padded path keeps the mean of its block. -/
theorem walkPath_move (P : BlockPartition G q) {y : ℕ → W → ℕ} {n : ℕ}
    {blk : ℕ → Fin P.blocks} (hw : IsWalk G (unifList q) P.part y n blk) (N : ℕ)
    (f : (W → ℕ) → ℝ) (r : Fin N) :
    blockMean P f (walkStep blk N r) (walkPath P hw N r.castSucc) =
      blockMean P f (walkStep blk N r) (walkPath P hw N r.succ) := by
  apply blockMean_eq P f
  intro v hv
  simp only [walkPath, Fin.val_castSucc, Fin.val_succ]
  by_cases hr : (r : ℕ) < n
  · rw [min_eq_left hr.le, min_eq_left (Nat.succ_le_of_lt hr)]
    exact (hw.2 r hr v hv).symm
  · rw [min_eq_right (not_lt.mp hr), min_eq_right (by omega : n ≤ (r : ℕ) + 1)]

/-- A site's block in a covering partition. -/
noncomputable def blockOwner (P : BlockPartition G q) (hc : P.Covers) (v : W) :
    Fin P.blocks :=
  Classical.choose (hc v)

theorem blockOwner_mem (P : BlockPartition G q) (hc : P.Covers) (v : W) :
    v ∈ P.part (blockOwner P hc v) :=
  Classical.choose_spec (hc v)

end Paths

end Endpoint.External.Route
