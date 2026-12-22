import Endpoint.KeyFactorStep

/-! # Accumulating label costs up to a visit
Each island contributes a deletion factor at its own time, and the vector
contributes once. Every lost visible user outside the islands requires a draw.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.RouteChain

noncomputable section
namespace Endpoint.External.RouteVisits
universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : Endpoint.External.BlockPartition G q}

private theorem kd_prod (S : Setup P) (τ : ℕ) :
    ∏ k ∈ range τ, stageCost S k =
      (∏ i : Fin S.m, if 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < τ
        then omega G (S.Y i) (S.zA i, S.zB i) else 1) *
      (if S.tD < τ then (cv q)^S.m' else 1) := by
  let f (i : Fin S.m) := if 127 < (S.zA i).card + (S.zB i).card
    then omega G (S.Y i) (S.zA i, S.zB i) else 1
  have eq (k : ℕ) : stageCost S k =
      (∏ i : Fin S.m, if k = S.tC + i.val then f i else 1) *
        (if k = S.tD then (cv q)^S.m' else 1) := by
    unfold stageCost
    congr 1
    split
    next h =>
      let i : Fin S.m := ⟨k - S.tC, by omega⟩
      have he : k = S.tC + i.val := by dsimp [i]; omega
      rw [prod_eq_single i, if_pos he]
      · intro b _ hn
        exact if_neg (fun hb => hn (Fin.ext (by omega)))
      · simp
    next h =>
      exact (prod_eq_one fun i _ => if_neg (by omega)).symm
  simp_rw [eq]
  rw [prod_mul_distrib, prod_comm]
  have vec := prod_ite_eq' (range τ) S.tD (fun _ => (cv q)^S.m')
  rw [vec]
  simp only [mem_range]
  congr 1
  refine prod_congr rfl ?_
  intro i _
  rw [prod_ite_eq' (range τ) (S.tC + i.val) (fun _ => f i)]
  simp only [mem_range]
  unfold f
  split_ifs <;> first | rfl | tauto

private theorem kd_stage_nonneg (S : Setup P) (hq : 4 ≤ q) (n : ℕ) :
    0 ≤ ∏ k ∈ range n, stageCost S k := by
  rw [kd_prod]
  have hc : 0 ≤ cv q := by
    have h4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : 0 < (q : ℝ) - 2 := by linarith
    have h3 : 0 < (q : ℝ) - 3 := by linarith
    unfold cv
    positivity
  have hI : ∀ Y U : Finset W, 0 ≤ islandFactor G Y releaseC.{u} U := fun _ _ =>
    prod_nonneg fun _ _ => div_nonneg releaseC_pos.le (by positivity)
  apply mul_nonneg
  · apply prod_nonneg
    intro i _
    split
    · exact mul_nonneg (hI _ _) (hI _ _)
    · exact zero_le_one
  · split <;> positivity

private theorem kd_list_eq (S : Setup P) (A : ℕ) (l : List (State W)) :
    factorProd (fun _ => factor G q A) (labelList S.label S.init l) =
      ∏ k ∈ range l.length, factor G q A (S.label k (S.at' l k) (S.at' l (k+1))) := by
  have aux (ls : List (Label W)) : factorProd (fun _ => factor G q A) ls =
      (ls.map (factor G q A)).prod := by
    unfold factorProd
    induction ls using List.reverseRecOn with
    | nil => rfl
    | append_singleton ls x ih =>
      simp only [List.mapIdx_concat, List.map_append, List.map_singleton, List.prod_append, ih]
  rw [aux, labelList, List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

theorem factorProd_bound (S : Setup P) (I : Finset W) (hI : ∀ i, Disjoint (S.Y i) I)
    (hq : 4 ≤ q) (A : ℕ) (hA : 2 ≤ A) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ S.chain.runs 0 τ S.init) :
    factorProd (fun _ => factor G q A) (labelList S.label S.init l) ≤
      (∏ i : Fin S.m, if 127 < (S.zA i).card + (S.zB i).card ∧ S.tC + i.val < τ
        then omega G (S.Y i) (S.zA i, S.zB i) else 1) *
      (if S.tD < τ then (cv q)^S.m' else 1) *
      (2/(A : ℝ)) ^ ((vis S.a S.b S.X ∩ I) \ vis S.a S.b ((S.at' l τ).1)).card := by
  let N (k : ℕ) := ((vis S.a S.b S.X ∩ I) \ vis S.a S.b (S.at' l k).1).card
  let F (k : ℕ) := factor G q A (S.label k (S.at' l k) (S.at' l (k+1)))
  have aux (n : ℕ) (hn : n ≤ τ) : ∃ d : ℕ, N n ≤ d ∧
      ∏ k ∈ range n, F k = (∏ k ∈ range n, stageCost S k) * (2/(A : ℝ)) ^ d := by
    induction n with
    | zero =>
      refine ⟨0, ?_, by simp⟩
      change ((vis S.a S.b S.X ∩ I) \ vis S.a S.b S.X).card ≤ 0
      rw [sdiff_eq_empty_iff_subset.mpr inter_subset_left]
      simp
    | succ n ih =>
      obtain ⟨d, hd, he⟩ := ih (by omega)
      have ht := S.chain.step_mem hl (j := n) (by omega)
      rw [zero_add] at ht
      obtain ⟨b,hb,hN⟩ := factor_step S I hI hq A (s := S.at' l n) (t := S.at' l (n+1)) ht
      refine ⟨d+b, hN.trans (Nat.add_le_add_right hd b), ?_⟩
      rw [prod_range_succ, he, prod_range_succ, pow_add, show F n = _ from hb]
      exact mul_mul_mul_comm _ _ _ _
  obtain ⟨d, hd, he⟩ := aux τ le_rfl
  rw [kd_list_eq, S.chain.length_of_mem_runs hl, ← kd_prod]
  refine he.le.trans (mul_le_mul_of_nonneg_left ?_ (kd_stage_nonneg S hq _))
  exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hA)
    (by positivity)) hd

end Endpoint.External.RouteVisits
