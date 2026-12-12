import Endpoint.External.MeetingFlip
import Endpoint.External.MeetingDonate
import Endpoint.External.OppositeLegal

/-! # Two paths with a common endpoint

All random choices are recorded in `MeetingData`. The first path starts at
`x`, recolours the boundary `B_T` (reaching `X_c`), clears the remaining
singleton users of the pair, compresses the islands, moves the last
neighbours `H₁` and replaces the islands by their donors. The second path
starts at `X† = X_c^T` and makes the same moves, with the still-unchanged
tree sites in their second orientation. Under the local conditions of
`MeetingHyp` (each one a condition of the paper on the random choices) both
paths consist of proper colourings, every step changes one block of the
partition, and the two paths meet (`meeting`). The route from `x` to `X†` is
the first path followed by the second path backwards; its length is
`|B_T| + 2 (singletons + compressions + |H₁| + islands)`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Donor

namespace Endpoint.External.Route

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The random choices of the two paths. -/
structure MeetingData (P : BlockPartition G q) where
  a : ℕ
  b : ℕ
  x : W → ℕ
  T : Finset W
  clearList : List W
  clearColor : W → ℕ
  singleList : List W
  singleColor : W → ℕ
  compLen : ℕ
  comp : ℕ → W → ℕ
  compBlock : ℕ → Fin P.blocks
  h1List : List W
  h1Color : W → ℕ
  islands : ℕ
  island : Fin islands → Fin P.blocks
  pair : Fin islands → ℕ × ℕ

namespace MeetingData

variable {P : BlockPartition G q} (D : MeetingData P)

/-- `X_c`. -/
def Xc : W → ℕ := cleared D.clearList D.clearColor D.x

/-- `X†`. -/
def dagger : W → ℕ := opposite D.a D.b D.T D.clearList D.clearColor D.x

def afterSingles : W → ℕ := overwrite D.singleList.toFinset D.singleColor D.Xc

/-- The colouring `z` after all compressions. -/
def z : W → ℕ := D.comp D.compLen

/-- `z` after the moves of the last neighbours. -/
def z₁ : W → ℕ := overwrite D.h1List.toFinset D.h1Color D.z

def islandSet (i : Fin D.islands) : Finset W := P.part (D.island i)

/-- The common part of the first path, from `X_c`. -/
noncomputable def common : ℕ → W → ℕ :=
  walkConcat (seqRecolor D.singleList D.singleColor D.Xc) D.singleList.length
    (walkConcat D.comp D.compLen
      (walkConcat (seqRecolor D.h1List D.h1Color D.z) D.h1List.length
        (donate D.islandSet D.a D.b D.pair D.z₁)))

def commonLen : ℕ := D.singleList.length + (D.compLen + (D.h1List.length + D.islands))

noncomputable def commonBlock (owner : W → Fin P.blocks) (b₀ : Fin P.blocks) :
    ℕ → Fin P.blocks :=
  blkConcat (listBlock owner D.singleList b₀) D.singleList.length
    (blkConcat D.compBlock D.compLen
      (blkConcat (listBlock owner D.h1List b₀) D.h1List.length
        (fun k => if h : k < D.islands then D.island ⟨k, h⟩ else b₀)))

/-- The first path, from `x`. -/
noncomputable def first : ℕ → W → ℕ :=
  walkConcat (seqRecolor D.clearList D.clearColor D.x) D.clearList.length D.common

/-- The second path, from `X†`. -/
noncomputable def second : ℕ → W → ℕ := secondPath D.a D.b D.common D.T

/-- The route from `x` to `X†`. -/
noncomputable def route : ℕ → W → ℕ :=
  walkConcat D.first (D.clearList.length + D.commonLen) (walkReverse D.second D.commonLen)

def routeLen : ℕ := D.clearList.length + D.commonLen + D.commonLen

noncomputable def routeBlock (owner : W → Fin P.blocks) (b₀ : Fin P.blocks) :
    ℕ → Fin P.blocks :=
  blkConcat (blkConcat (listBlock owner D.clearList b₀) D.clearList.length
      (D.commonBlock owner b₀))
    (D.clearList.length + D.commonLen) (blkReverse (D.commonBlock owner b₀) D.commonLen)

end MeetingData

/-- The local conditions on the random choices. -/
structure MeetingHyp {P : BlockPartition G q} (D : MeetingData P) (owner : W → Fin P.blocks) :
    Prop where
  owner_mem : ∀ v, v ∈ P.part (owner v)
  opp : OppositeInput G (unifList q) D.a D.b D.T D.clearList D.clearColor D.x
  single_nodup : D.singleList.Nodup
  single_legal : SeqLegal G (unifList q) D.singleList D.singleColor D.Xc
  single_off : ∀ v ∈ D.singleList, D.singleColor v ≠ D.a ∧ D.singleColor v ≠ D.b
  comp_start : D.comp 0 = D.afterSingles
  comp_walk : IsWalk G (unifList q) P.part D.comp D.compLen D.compBlock
  comp_delete : ∀ k < D.compLen, ∀ w, (D.comp (k + 1) w = D.a ∨ D.comp (k + 1) w = D.b) →
    D.comp (k + 1) w = D.comp k w
  h1_nodup : D.h1List.Nodup
  h1_legal : SeqLegal G (unifList q) D.h1List D.h1Color D.z
  h1_off : ∀ v ∈ D.h1List, D.h1Color v ≠ D.a ∧ D.h1Color v ≠ D.b
  donate : DonateHyp G (unifList q) D.a D.b D.islandSet D.pair D.z D.z₁
  cover : ∀ v ∈ D.T, v ∈ D.singleList ∨ ∃ i, v ∈ D.islandSet i

namespace MeetingData

variable {P : BlockPartition G q} {D : MeetingData P} {owner : W → Fin P.blocks}

omit [Fintype W] in
private lemma seqRecolor_new {l : List W} {c x : W → ℕ} {k : ℕ} {w : W}
    (hne : seqRecolor l c x (k + 1) w ≠ seqRecolor l c x k w) :
    w ∈ l ∧ seqRecolor l c x (k + 1) w = c w := by
  unfold seqRecolor at hne ⊢
  by_cases h1 : w ∈ (l.take (k + 1)).toFinset
  · exact ⟨List.mem_of_mem_take (List.mem_toFinset.mp h1), overwrite_of_mem h1⟩
  · have h0 : w ∉ (l.take k).toFinset := fun h => h1 (List.mem_toFinset.mpr
      (List.take_subset_take_left l (Nat.le_succ k) (List.mem_toFinset.mp h)))
    rw [overwrite_of_not_mem h1, overwrite_of_not_mem h0] at hne
    exact absurd rfl hne

private lemma junction1 (h : MeetingHyp D owner) :
    seqRecolor D.singleList D.singleColor D.Xc D.singleList.length =
      walkConcat D.comp D.compLen (walkConcat (seqRecolor D.h1List D.h1Color D.z)
        D.h1List.length (donate D.islandSet D.a D.b D.pair D.z₁)) 0 := by
  rw [walkConcat_zero, seqRecolor_of_length_le _ _ _ le_rfl, h.comp_start]
  rfl

private lemma junction2 (D : MeetingData P) :
    D.comp D.compLen = walkConcat (seqRecolor D.h1List D.h1Color D.z) D.h1List.length
        (donate D.islandSet D.a D.b D.pair D.z₁) 0 := by
  rw [walkConcat_zero, seqRecolor_zero]
  rfl

private lemma junction3 (D : MeetingData P) :
    seqRecolor D.h1List D.h1Color D.z D.h1List.length =
      donate D.islandSet D.a D.b D.pair D.z₁ 0 := by
  rw [seqRecolor_of_length_le _ _ _ le_rfl, donate_zero]
  rfl

private lemma common_zero (D : MeetingData P) : D.common 0 = D.Xc := by
  rw [MeetingData.common, walkConcat_zero, seqRecolor_zero]

private lemma common_single (D : MeetingData P) {k : ℕ} (hk : k ≤ D.singleList.length) :
    D.common k = seqRecolor D.singleList D.singleColor D.Xc k :=
  walkConcat_left _ _ _ hk

private lemma common_c2 (h : MeetingHyp D owner) (k : ℕ) :
    D.common (D.singleList.length + k) =
      walkConcat D.comp D.compLen (walkConcat (seqRecolor D.h1List D.h1Color D.z)
        D.h1List.length (donate D.islandSet D.a D.b D.pair D.z₁)) k :=
  walkConcat_right (junction1 h) k

private lemma common_comp (h : MeetingHyp D owner) {k : ℕ} (hk : k ≤ D.compLen) :
    D.common (D.singleList.length + k) = D.comp k := by
  rw [common_c2 h, walkConcat_left _ _ _ hk]

private lemma common_h1 (h : MeetingHyp D owner) {k : ℕ} (hk : k ≤ D.h1List.length) :
    D.common (D.singleList.length + D.compLen + k) = seqRecolor D.h1List D.h1Color D.z k := by
  rw [Nat.add_assoc, common_c2 h, walkConcat_right (junction2 D), walkConcat_left _ _ _ hk]

private lemma common_don (h : MeetingHyp D owner) (k : ℕ) :
    D.common (D.singleList.length + D.compLen + D.h1List.length + k) =
      donate D.islandSet D.a D.b D.pair D.z₁ k := by
  rw [show D.singleList.length + D.compLen + D.h1List.length + k =
      D.singleList.length + (D.compLen + (D.h1List.length + k)) by omega,
    common_c2 h, walkConcat_right (junction2 D), walkConcat_right (junction3 D)]

private lemma common_n1 (D : MeetingData P) :
    D.common D.singleList.length = D.afterSingles := by
  rw [common_single D le_rfl, seqRecolor_of_length_le _ _ _ le_rfl]
  rfl

private lemma common_n12 (h : MeetingHyp D owner) :
    D.common (D.singleList.length + D.compLen) = D.z :=
  common_comp h le_rfl

private lemma common_n123 (h : MeetingHyp D owner) :
    D.common (D.singleList.length + D.compLen + D.h1List.length) = D.z₁ := by
  rw [common_h1 h le_rfl, seqRecolor_of_length_le _ _ _ le_rfl]
  rfl

/-- A tracked tree site is not adjacent to a new donor position of the island being replaced. -/
private lemma tracked_don (h : MeetingHyp D owner) {j : ℕ} (hj : j < D.islands) {w v : W}
    (hw : w ∈ D.islandSet ⟨j, hj⟩)
    (hz : D.z w = (D.pair ⟨j, hj⟩).1 ∨ D.z w = (D.pair ⟨j, hj⟩).2)
    (hv : v ∈ tracked D.common D.T
      (D.singleList.length + D.compLen + D.h1List.length + j + 1)) :
    ¬ G.Adj v w := by
  intro hvw
  simp only [tracked, Finset.mem_filter] at hv
  obtain ⟨hvT, hfix⟩ := hv
  have hXc : D.Xc v = D.a ∨ D.Xc v = D.b := (cleared_sealed h.opp).uses v hvT
  have hfix' : ∀ j' ≤ D.singleList.length + D.compLen + D.h1List.length + j + 1,
      D.common j' v = D.Xc v := fun j' hj' => by
    rw [hfix j' hj', common_zero]
  rcases h.cover v hvT with hs | ⟨i', hi'⟩
  · have e := hfix' D.singleList.length (by omega)
    rw [common_n1, MeetingData.afterSingles, overwrite_of_mem (List.mem_toFinset.mpr hs)] at e
    obtain ⟨ha, hb⟩ := h.single_off v hs
    rw [← e] at hXc
    exact hXc.elim ha hb
  · have ez : D.z v = D.Xc v := by
      have e := hfix' (D.singleList.length + D.compLen) (by omega)
      rwa [common_n12 h] at e
    have ez₁ : D.z₁ v = D.Xc v := by
      have e := hfix' (D.singleList.length + D.compLen + D.h1List.length) (by omega)
      rwa [common_n123 h] at e
    have hdisj := h.donate.disjoint
    rcases Nat.lt_or_ge j i'.val with hlt | hle
    · have hne : i' ≠ ⟨j, hj⟩ := fun e => by
        rw [e] at hlt
        exact absurd hlt (lt_irrefl _)
      have hvY : v ∉ D.islandSet ⟨j, hj⟩ := fun hv' =>
        Finset.disjoint_left.mp (hdisj _ _ hne) hi' hv'
      obtain ⟨j', hj'lt, hj'v⟩ :=
        h.donate.test3 ⟨j, hj⟩ w hw hz v hvY hvw.symm (by rw [ez₁]; exact hXc)
      have hne' : j' ≠ i' := fun e => by
        rw [e, Fin.lt_def] at hj'lt
        simp only at hj'lt
        omega
      exact Finset.disjoint_left.mp (hdisj _ _ hne') hj'v hi'
    · have hch := donate_changes_user h.donate i' hi' (by rw [ez]; exact hXc)
      have e := hfix' (D.singleList.length + D.compLen + D.h1List.length + ((i' : ℕ) + 1))
        (by omega)
      rw [common_don h] at e
      exact hch (e.trans ez.symm)

private lemma common_hnew (h : MeetingHyp D owner) :
    ∀ k < D.commonLen, ∀ w, (D.common (k + 1) w = D.a ∨ D.common (k + 1) w = D.b) →
      D.common (k + 1) w ≠ D.common k w → ∀ v ∈ tracked D.common D.T (k + 1),
        ¬ G.Adj v w := by
  intro k hk w hab hne v hv
  have hlen : D.commonLen =
      D.singleList.length + (D.compLen + (D.h1List.length + D.islands)) := rfl
  rcases Nat.lt_or_ge k D.singleList.length with h1 | h1
  · rw [common_single D h1, common_single D h1.le] at hne
    rw [common_single D h1] at hab
    obtain ⟨hm, heq⟩ := seqRecolor_new hne
    rw [heq] at hab
    obtain ⟨ha, hb⟩ := h.single_off w hm
    exact (hab.elim ha hb).elim
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  rcases Nat.lt_or_ge k D.compLen with h2 | h2
  · have e1 : D.common (D.singleList.length + k + 1) = D.comp (k + 1) := by
      rw [Nat.add_assoc]; exact common_comp h h2
    have e0 : D.common (D.singleList.length + k) = D.comp k := common_comp h h2.le
    rw [e1, e0] at hne
    rw [e1] at hab
    exact (hne (h.comp_delete k h2 w hab)).elim
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
  rcases Nat.lt_or_ge k D.h1List.length with h3 | h3
  · have e1 : D.common (D.singleList.length + (D.compLen + k) + 1) =
        seqRecolor D.h1List D.h1Color D.z (k + 1) := by
      rw [show D.singleList.length + (D.compLen + k) + 1 =
        D.singleList.length + D.compLen + (k + 1) by omega]
      exact common_h1 h h3
    have e0 : D.common (D.singleList.length + (D.compLen + k)) =
        seqRecolor D.h1List D.h1Color D.z k := by
      rw [← Nat.add_assoc]; exact common_h1 h h3.le
    rw [e1, e0] at hne
    rw [e1] at hab
    obtain ⟨hm, heq⟩ := seqRecolor_new hne
    rw [heq] at hab
    obtain ⟨ha, hb⟩ := h.h1_off w hm
    exact (hab.elim ha hb).elim
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
  have hj : j < D.islands := by omega
  have e1 : D.common (D.singleList.length + (D.compLen + (D.h1List.length + j)) + 1) =
      donate D.islandSet D.a D.b D.pair D.z₁ (j + 1) := by
    rw [show D.singleList.length + (D.compLen + (D.h1List.length + j)) + 1 =
      D.singleList.length + D.compLen + D.h1List.length + (j + 1) by omega]
    exact common_don h _
  have e0 : D.common (D.singleList.length + (D.compLen + (D.h1List.length + j))) =
      donate D.islandSet D.a D.b D.pair D.z₁ j := by
    rw [show D.singleList.length + (D.compLen + (D.h1List.length + j)) =
      D.singleList.length + D.compLen + D.h1List.length + j by omega]
    exact common_don h _
  rw [e1, e0] at hne
  rw [e1] at hab
  obtain ⟨hwY, hwz⟩ := donate_new_users h.donate ⟨j, hj⟩ hab hne
  refine tracked_don h hj hwY hwz ?_
  rw [show D.singleList.length + D.compLen + D.h1List.length + j + 1 =
    D.singleList.length + (D.compLen + (D.h1List.length + j)) + 1 by omega]
  exact hv

private lemma common_changes (h : MeetingHyp D owner) :
    ∀ v ∈ D.T, ∃ j ≤ D.commonLen, D.common j v ≠ D.common 0 v := by
  intro v hvT
  have hlen : D.commonLen =
      D.singleList.length + (D.compLen + (D.h1List.length + D.islands)) := rfl
  rw [common_zero]
  have hXc : D.Xc v = D.a ∨ D.Xc v = D.b := (cleared_sealed h.opp).uses v hvT
  rcases h.cover v hvT with hs | ⟨i, hi⟩
  · refine ⟨D.singleList.length, by omega, ?_⟩
    rw [common_n1, MeetingData.afterSingles, overwrite_of_mem (List.mem_toFinset.mpr hs)]
    intro e
    obtain ⟨ha, hb⟩ := h.single_off v hs
    rw [← e] at hXc
    exact hXc.elim ha hb
  · have hi' := i.isLt
    by_cases hz : D.z v = D.Xc v
    · refine ⟨D.singleList.length + D.compLen + D.h1List.length + ((i : ℕ) + 1), by omega, ?_⟩
      rw [common_don h]
      have := donate_changes_user h.donate i hi (by rw [hz]; exact hXc)
      rwa [hz] at this
    · refine ⟨D.singleList.length + D.compLen, by omega, ?_⟩
      rw [common_n12 h]
      exact hz

private lemma first_junction (D : MeetingData P) :
    seqRecolor D.clearList D.clearColor D.x D.clearList.length = D.common 0 := by
  rw [common_zero, cleared_eq]
  rfl

/-- The common part of the first path is a walk from `X_c`. -/
theorem common_walk (h : MeetingHyp D owner) (b₀ : Fin P.blocks) :
    IsWalk G (unifList q) P.part D.common D.commonLen (D.commonBlock owner b₀) ∧
      D.common 0 = D.Xc := by
  have hXc : D.Xc ∈ Ω G (unifList q) := cleared_mem h.opp
  have w1 := IsWalk.seqRecolor h.owner_mem h.single_nodup hXc h.single_legal b₀
  have hz : D.z ∈ Ω G (unifList q) := h.comp_walk.1 _ le_rfl
  have w3 := IsWalk.seqRecolor h.owner_mem h.h1_nodup hz h.h1_legal b₀
  have w4 := donate_walk (part := P.part) h.donate
    (fun k => if hk : k < D.islands then D.island ⟨k, hk⟩ else b₀)
    (fun i => by simp [MeetingData.islandSet])
  exact ⟨w1.concat (h.comp_walk.concat (w3.concat w4 (junction3 D)) (junction2 D))
    (junction1 h), common_zero D⟩

/-- The first path is a walk from `x`. -/
theorem first_walk (h : MeetingHyp D owner) (b₀ : Fin P.blocks) :
    IsWalk G (unifList q) P.part D.first (D.clearList.length + D.commonLen)
        (blkConcat (listBlock owner D.clearList b₀) D.clearList.length (D.commonBlock owner b₀)) ∧
      D.first 0 = D.x := by
  obtain ⟨hc, hc0, -⟩ := clear_walk h.owner_mem h.opp b₀
  obtain ⟨hw, -⟩ := common_walk h b₀
  refine ⟨hc.concat hw (first_junction D), ?_⟩
  rw [MeetingData.first, walkConcat_zero, hc0]

/-- The second path is a walk from `X†` with the same blocks as the common part. -/
theorem second_walk (h : MeetingHyp D owner) (b₀ : Fin P.blocks) :
    IsWalk G (unifList q) P.part D.second D.commonLen (D.commonBlock owner b₀) ∧
      D.second 0 = D.dagger := by
  obtain ⟨hw, h0⟩ := common_walk h b₀
  refine ⟨IsWalk.second hw h.opp.lists (by rw [h0]; exact cleared_sealed h.opp)
    (common_hnew h), ?_⟩
  rw [MeetingData.second, secondPath_zero, h0]
  rfl

/-- The two paths meet. -/
theorem meet (h : MeetingHyp D owner) :
    D.first (D.clearList.length + D.commonLen) = D.second D.commonLen := by
  rw [MeetingData.first, walkConcat_right (first_junction D), MeetingData.second]
  exact (secondPath_meet _ _ (common_changes h)).symm

/-- Every state of the route is proper, every step changes one block, the route
starts at `x` and ends at `X†`, and the two paths meet. -/
theorem meeting (h : MeetingHyp D owner) (b₀ : Fin P.blocks) :
    IsWalk G (unifList q) P.part D.route D.routeLen (D.routeBlock owner b₀) ∧
      D.route 0 = D.x ∧ D.route D.routeLen = D.dagger ∧
      D.first (D.clearList.length + D.commonLen) = D.second D.commonLen := by
  have hm := meet h
  obtain ⟨hf, hf0⟩ := first_walk h b₀
  obtain ⟨hs, hs0⟩ := second_walk h b₀
  have hj : D.first (D.clearList.length + D.commonLen) = walkReverse D.second D.commonLen 0 := by
    rw [walkReverse_zero]
    exact hm
  refine ⟨hf.concat hs.reverse hj, ?_, ?_, hm⟩
  · rw [MeetingData.route, walkConcat_zero, hf0]
  · rw [MeetingData.routeLen, MeetingData.route, walkConcat_right hj, walkReverse_self, hs0]

/-- The length bound: with each phase of length at most `ℓ` (`ℓ = O(L)`), the
route has length at most `9 ℓ`. -/
theorem routeLen_le {ℓ : ℕ} (hc : D.clearList.length ≤ ℓ) (hs : D.singleList.length ≤ ℓ)
    (hk : D.compLen ≤ ℓ) (hh : D.h1List.length ≤ ℓ) (hm : D.islands ≤ ℓ) :
    D.routeLen ≤ 9 * ℓ := by
  unfold MeetingData.routeLen MeetingData.commonLen
  omega

end MeetingData

end Endpoint.External.Route
