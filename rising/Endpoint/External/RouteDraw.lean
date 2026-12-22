import Endpoint.External.RouteProbabilitySupport
import Endpoint.External.RouteProbabilityLive

/-! # The draw bound `hdraw` for the actual route distribution

The opposite lift `X†` of a run is determined by `X`, the tree and the
boundary draws, and conversely `X†` restricted to `B_T` is the list of
boundary draws (`dagger_boundary`). Hence all runs ending at a prescribed
`X†` share their first `|B_T|` states. Summing over all later choices
(`prefix_sum_le`) and using at least `A/2` choices per boundary draw
(`boundary_card`), their total probability is at most `(2/A)^{|B_T|}`
(`draw_le`).
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteChain

namespace Endpoint.External.RouteModel

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : BlockPartition G q}

namespace Setup

variable (S : Setup P)

private lemma at'_succ_eq_getElem {l : List (State W)} {j : ℕ} (hj : j < l.length) :
    S.at' l (j + 1) = l[j] := by
  simp [at', UChain.stateAt, List.getD, hj]

private lemma nB_le_len : S.nB ≤ S.len := by
  unfold len tR tH tD tC; omega

/-- Runs with the same opposite lift share their boundary stage. -/
theorem boundary_of_dagger (hS : S.Valid) (b₀ : Fin P.blocks) {l l' : List (State W)}
    (hl : l ∈ S.chain.runs 0 S.len S.init) (hl' : l' ∈ S.chain.runs 0 S.len S.init)
    (h : (S.toMeeting l b₀).dagger = (S.toMeeting l' b₀).dagger) :
    l.take S.nB = l'.take S.nB := by
  have hlen := S.run_length hl
  have hlen' := S.run_length hl'
  have hnB := S.nB_le_len
  have hc : ∀ s ∈ S.bList, (S.at' l S.nB).1 s = (S.at' l' S.nB).1 s := by
    intro s hs
    rw [← S.dagger_boundary hS hl b₀ hs, ← S.dagger_boundary hS hl' b₀ hs, h]
  apply List.ext_getElem
  · simp [hlen, hlen', hnB]
  · intro j h1 h2
    simp only [List.getElem_take]
    have hj : j < S.nB := by simp at h1; omega
    rw [← S.at'_succ_eq_getElem (by omega), ← S.at'_succ_eq_getElem (by omega),
      S.at_boundary hS hl (by omega : j + 1 ≤ S.nB), S.at_boundary hS hl' (by omega)]
    congr 1
    funext v
    simp only [seqRecolor, overwrite]
    split_ifs with hv
    · exact hc v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    · rfl

/-- `hdraw`: the runs reaching a prescribed opposite lift have total probability
at most `(2/A)^{|B_T|}`. -/
theorem draw_le (hS : S.Valid) {A : ℕ} (hA : 0 < A) (hN : S.Numeric A) (b₀ : Fin P.blocks)
    (d : W → ℕ) :
    ∑ l ∈ (S.chain.runs 0 S.len S.init).filter (fun l => (S.toMeeting l b₀).dagger = d),
        S.chain.prob 0 S.init l ≤ (2 / (A : ℝ)) ^ S.bList.toFinset.card := by
  rcases Finset.eq_empty_or_nonempty
      ((S.chain.runs 0 S.len S.init).filter (fun l => (S.toMeeting l b₀).dagger = d)) with hF | hF
  · rw [hF, Finset.sum_empty]
    positivity
  obtain ⟨l₀, hl₀⟩ := hF
  rw [Finset.mem_filter] at hl₀
  have hnB := S.nB_le_len
  have hlen₀ := S.run_length hl₀.1
  have htake : (l₀.take S.nB).length = S.nB := by simp [hlen₀, hnB]
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  calc ∑ l ∈ (S.chain.runs 0 S.len S.init).filter (fun l => (S.toMeeting l b₀).dagger = d),
        S.chain.prob 0 S.init l
      ≤ ∑ l ∈ (S.chain.runs 0 S.len S.init).filter (fun l => l.take S.nB = l₀.take S.nB),
        S.chain.prob 0 S.init l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          rw [Finset.mem_filter] at hl ⊢
          exact ⟨hl.1, S.boundary_of_dagger hS b₀ hl.1 hl₀.1 (hl.2.trans hl₀.2.symm)⟩
        · intro l _ _
          exact S.chain.prob_nonneg 0 S.init l
    _ ≤ S.chain.prob 0 S.init (l₀.take S.nB) :=
        S.chain.prefix_sum_le 0 S.len S.nB S.init (l₀.take S.nB) htake
    _ ≤ (2 / (A : ℝ)) ^ (l₀.take S.nB).length := by
        apply S.chain.prob_le_pow hAr
        intro j hj
        rw [htake] at hj
        have hrun : l₀.take j ∈ S.chain.runs 0 j S.init :=
          S.chain.take_mem_runs hl₀.1 (by omega)
        have hj' : j < S.tC := lt_of_lt_of_le hj (by unfold tC; omega)
        have key := S.draw_card hS hN hrun (Or.inl hj')
        have e1 : S.at' (l₀.take j) j = UChain.stateAt S.init (l₀.take S.nB) j := by
          unfold at'
          rw [UChain.stateAt_take le_rfl, UChain.stateAt_take hj.le]
        rw [e1] at key
        rw [Nat.zero_add]
        exact_mod_cast key
    _ = (2 / (A : ℝ)) ^ S.bList.toFinset.card := by
        rw [htake, List.toFinset_card_of_nodup hS.bnodup]
        rfl

end Setup

end Endpoint.External.RouteModel
