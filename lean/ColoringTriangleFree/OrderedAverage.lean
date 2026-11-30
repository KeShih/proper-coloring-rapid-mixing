import ColoringTriangleFree.OrderedEnvelope

/-!
# Section 6 (general graphs): existence of a good ordering

This file replaces the "uniformly random ordering" of the proof of Proposition O by an
elementary induction.  For a finite set `X` of vertices and functions `f i : ℕ → ℝ`, there is an
ordering `w_1, …, w_d` of `X` such that
`∑_p f(w_p)(n_p) ≤ ∑_{i ∈ X} (m_i + 1)⁻¹ ∑_{n = 0}^{m_i} f(i)(n)`,
where `n_p` is the number of neighbours of `w_p` among `w_1, …, w_{p-1}` and `m_i = |N(i) ∩ X|`
(`exists_ordering`).  The proof chooses the first vertex: the average over the choice of the
first vertex of the bound given by the induction hypothesis is exactly the right-hand side.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.OC

section Ordering

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sum_fin_cons (a : V) (ws : List V) (c : Finset V → V → ℝ) :
    ∑ p : Fin (a :: ws).length, c ((a :: ws).take p.1).toFinset ((a :: ws).get p) =
      c ∅ a + ∑ p : Fin ws.length, c (insert a (ws.take p.1).toFinset) (ws.get p) := by
  have h : ∑ p : Fin (a :: ws).length, c ((a :: ws).take p.1).toFinset ((a :: ws).get p) =
      ∑ p : Fin (ws.length + 1), c ((a :: ws).take p.1).toFinset ((a :: ws).get p) := rfl
  rw [h, Fin.sum_univ_succ]
  simp

variable (F : SimpleGraph V) [DecidableRel F.Adj]

lemma avg_adj (f : V → ℕ → ℝ) {X : Finset V} {k a : V} (ha : a ∈ X) (hadj : F.Adj k a) :
    avgF (fun m => f k (m + 1))
        ((F.neighborFinset k ∩ X.erase a).card) =
      (∑ n ∈ Finset.range ((F.neighborFinset k ∩ X).card + 1), f k n - f k 0) /
        ((F.neighborFinset k ∩ X).card : ℝ) := by
  have hmem : a ∈ F.neighborFinset k ∩ X := by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]; exact ⟨hadj, ha⟩
  have hset : F.neighborFinset k ∩ X.erase a = (F.neighborFinset k ∩ X).erase a :=
    Finset.inter_erase a _ _
  have h1 : (F.neighborFinset k ∩ X.erase a).card = (F.neighborFinset k ∩ X).card - 1 := by
    rw [hset, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (F.neighborFinset k ∩ X).card := Finset.card_pos.mpr ⟨a, hmem⟩
  obtain ⟨c, hc⟩ : ∃ c, (F.neighborFinset k ∩ X).card = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero hpos.ne'
  unfold avgF
  rw [h1, hc, Nat.add_sub_cancel, Finset.sum_range_succ' (fun n => f k n) (c + 1)]
  push_cast
  ring

lemma avg_nonadj (f : V → ℕ → ℝ) {X : Finset V} {k a : V} (hadj : ¬ F.Adj k a) :
    avgF (fun m => f k (m + 0))
        ((F.neighborFinset k ∩ X.erase a).card) =
      avgF (f k) ((F.neighborFinset k ∩ X).card) := by
  have hnot : a ∉ F.neighborFinset k ∩ X := by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]; exact fun h => hadj h.1
  have hset : F.neighborFinset k ∩ X.erase a = F.neighborFinset k ∩ X := by
    rw [Finset.inter_erase, Finset.erase_eq_of_notMem hnot]
  rw [hset]
  simp only [add_zero]

/-- The average over the first vertex `a` of the inductive bound, for a fixed `k`. -/
lemma avg_first (f : V → ℕ → ℝ) {X : Finset V} {k : V} (hk : k ∈ X) :
    f k 0 + ∑ a ∈ X.erase k, avgF (fun m => f k (m + if F.Adj k a then 1 else 0))
        ((F.neighborFinset k ∩ X.erase a).card) =
      (X.card : ℝ) * avgF (f k) ((F.neighborFinset k ∩ X).card) := by
  have h1 : ∑ a ∈ X.erase k, avgF (fun m => f k (m + if F.Adj k a then 1 else 0))
        ((F.neighborFinset k ∩ X.erase a).card) =
      ∑ a ∈ X.erase k, if F.Adj k a then
        (∑ n ∈ Finset.range ((F.neighborFinset k ∩ X).card + 1), f k n - f k 0) /
          ((F.neighborFinset k ∩ X).card : ℝ)
        else avgF (f k) ((F.neighborFinset k ∩ X).card) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    split_ifs with hadj
    · exact avg_adj F f (Finset.mem_of_mem_erase ha) hadj
    · exact avg_nonadj F f hadj
  rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hf1 : (X.erase k).filter (fun a => F.Adj k a) = F.neighborFinset k ∩ X := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨fun h => F.ne_of_adj h3 h.symm, h2⟩, h3⟩
  have hf2 : (((X.erase k).filter (fun a => ¬ F.Adj k a)).card : ℝ) =
      (X.card : ℝ) - 1 - ((F.neighborFinset k ∩ X).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := X.erase k)
      (fun a => F.Adj k a)
    rw [hf1, Finset.card_erase_of_mem hk] at h
    have hpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨k, hk⟩
    have h' : (F.neighborFinset k ∩ X).card +
        ((X.erase k).filter (fun a => ¬ F.Adj k a)).card + 1 = X.card := by omega
    have h'' : ((F.neighborFinset k ∩ X).card : ℝ) +
        (((X.erase k).filter (fun a => ¬ F.Adj k a)).card : ℝ) + 1 = (X.card : ℝ) := by
      exact_mod_cast h'
    linarith
  rw [hf1, hf2]
  unfold avgF
  by_cases hm : (F.neighborFinset k ∩ X).card = 0
  · rw [hm]
    simp
    ring
  · have hm' : ((F.neighborFinset k ∩ X).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hm1 : ((F.neighborFinset k ∩ X).card : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **Existence of a good ordering.**  For every finite set `X` and functions `f i : ℕ → ℝ`
there is an ordering `ws` of `X` such that the sum of `f(w_p)(n_p)`, `n_p` the number of
neighbours of `w_p` preceding it, is at most the sum over `i ∈ X` of the average of
`f(i)(0), …, f(i)(m_i)`, `m_i = |N(i) ∩ X|`. -/
theorem exists_ordering (n : ℕ) : ∀ (X : Finset V), X.card = n → ∀ f : V → ℕ → ℝ,
    ∃ ws : List V, ws.Nodup ∧ ws.toFinset = X ∧
      ∑ p : Fin ws.length,
        f (ws.get p) ((F.neighborFinset (ws.get p) ∩ (ws.take p.1).toFinset).card) ≤
        ∑ i ∈ X, avgF (f i) ((F.neighborFinset i ∩ X).card) := by
  induction n with
  | zero =>
    intro X hX f
    have h0 : X = ∅ := Finset.card_eq_zero.mp hX
    subst h0
    exact ⟨[], List.nodup_nil, rfl, by simp⟩
  | succ n ih =>
    intro X hX f
    have hXne : X.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hIH : ∀ a ∈ X, ∃ ws : List V, ws.Nodup ∧ ws.toFinset = X.erase a ∧
        ∑ p : Fin ws.length, f (ws.get p)
          ((F.neighborFinset (ws.get p) ∩ (ws.take p.1).toFinset).card +
            if F.Adj (ws.get p) a then 1 else 0) ≤
        ∑ k ∈ X.erase a, avgF (fun m => f k (m + if F.Adj k a then 1 else 0))
          ((F.neighborFinset k ∩ X.erase a).card) := by
      intro a ha
      exact ih (X.erase a) (by rw [Finset.card_erase_of_mem ha, hX]; rfl)
        (fun k m => f k (m + if F.Adj k a then 1 else 0))
    -- the average over the first vertex
    have hT : ∑ a ∈ X, (f a 0 + ∑ k ∈ X.erase a,
          avgF (fun m => f k (m + if F.Adj k a then 1 else 0))
            ((F.neighborFinset k ∩ X.erase a).card)) =
        ∑ a ∈ X, ∑ i ∈ X, avgF (f i) ((F.neighborFinset i ∩ X).card) := by
      have hswap : ∑ a ∈ X, ∑ k ∈ X.erase a,
            avgF (fun m => f k (m + if F.Adj k a then 1 else 0))
              ((F.neighborFinset k ∩ X.erase a).card) =
          ∑ k ∈ X, ∑ a ∈ X.erase k,
            avgF (fun m => f k (m + if F.Adj k a then 1 else 0))
              ((F.neighborFinset k ∩ X.erase a).card) := by
        refine Finset.sum_comm' ?_
        intro a k
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨fun h => h2 h.symm, h1⟩, h3⟩
        · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, fun h => h2 h.symm, h3⟩
      rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun k hk => avg_first F f hk), Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum]
    obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hXne hT.le
    obtain ⟨ws, hnd, hset, hsum⟩ := hIH a ha
    have hnotin : a ∉ ws := by
      intro h
      have h' : a ∈ ws.toFinset := List.mem_toFinset.mpr h
      rw [hset] at h'
      exact Finset.notMem_erase a X h'
    refine ⟨a :: ws, List.nodup_cons.mpr ⟨hnotin, hnd⟩, ?_, ?_⟩
    · rw [List.toFinset_cons, hset, Finset.insert_erase ha]
    · rw [sum_fin_cons a ws (fun P i => f i ((F.neighborFinset i ∩ P).card))]
      have hterm : ∀ p : Fin ws.length,
          f (ws.get p) ((F.neighborFinset (ws.get p) ∩ insert a (ws.take p.1).toFinset).card) =
          f (ws.get p) ((F.neighborFinset (ws.get p) ∩ (ws.take p.1).toFinset).card +
            if F.Adj (ws.get p) a then 1 else 0) := by
        intro p
        have hnot : a ∉ (ws.take p.1).toFinset := by
          intro h
          exact hnotin (List.mem_of_mem_take (List.mem_toFinset.mp h))
        congr 1
        by_cases hadj : F.Adj (ws.get p) a
        · rw [if_pos hadj, Finset.inter_insert_of_mem
            (by rw [SimpleGraph.mem_neighborFinset]; exact hadj),
            Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_inter.mp h).2)]
        · rw [if_neg hadj, Finset.inter_insert_of_notMem
            (by rw [SimpleGraph.mem_neighborFinset]; exact hadj), add_zero]
      rw [Finset.sum_congr rfl (fun p _ => hterm p)]
      have h0 : (F.neighborFinset a ∩ (∅ : Finset V)).card = 0 := by simp
      rw [h0]
      linarith

end Ordering

end ColoringTriangleFree.OC
