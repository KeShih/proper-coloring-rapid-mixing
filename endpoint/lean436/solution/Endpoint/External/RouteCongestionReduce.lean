import Endpoint.External.RouteConcrete
import Endpoint.External.RouteRecordsKernel

/-! # Reducing `hv` to a sum over records

A path of `ofRoutes` visits `x` either on its first half, at a state of the
route chain whose colouring is `x`, or on its second half, at a state whose
flip on the tracked tree sites with the source's pair is `x`; the padding
repeats `X†` at most `N + 1` times. The source masses at lifts of a common
colouring `X` sum to at most `2J μ(X)` (`source_sum_le`, `incidence_le`,
`hμ`). With `record_bound` and `kernel_le`, the routed visit mass at `x` is
at most `2J/|Ω|` times `N + 1` times the sum, over times `τ`, of the factors
of the records realised at `x` (`visits_le_records`). The records of a visit
on the first half are the label sequences of the run up to the visit; on the
second half they also record the tracked sites and the pair, as in the paper.
Bounding these record sums is `route:visits`.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Routing Endpoint.Pinning
  Endpoint.External.Route Endpoint.External.RouteChain

namespace Endpoint.External.RouteModel

universe u

variable {W H : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ} {t : TerminalLaw G q f p k₀}

namespace Setup

variable {P : BlockPartition G q} (S : Setup P)

/-- The tree sites not changed between time `nB` and time `τ`. -/
def trackedAt (l : List (State W)) (τ : ℕ) : Finset W :=
  S.T.filter fun v => ∀ j, S.nB ≤ j → j ≤ τ → (S.at' l j).1 v = (S.at' l S.nB).1 v

/-- The second-path colouring corresponding to time `τ` of the chain. -/
def secondAt (l : List (State W)) (τ : ℕ) : W → ℕ :=
  pairFlip S.a S.b (S.trackedAt l τ) (S.at' l τ).1

/-- The index on the common part of the first path of chain time `σ`. -/
private def rho (b s m h hc σ : ℕ) : ℕ :=
  if σ ≤ b + s + m then σ - b
  else if σ ≤ b + s + m + 1 + hc then s + m + min (σ - (b + s + m + 1)) h
  else s + m + h + (σ - (b + s + m + 1 + hc))

/-- The chain time of index `j` on the common part of the first path. -/
private def tau (b s m h hc j : ℕ) : ℕ :=
  if j ≤ s + m then b + j
  else if j ≤ s + m + h then b + s + m + 1 + (j - s - m)
  else b + s + m + 1 + hc + (j - s - m - h)

private lemma rho_mono {b s m h hc σ₁ σ₂ : ℕ} (hh : h ≤ hc) (hσ : σ₁ ≤ σ₂) :
    rho b s m h hc σ₁ ≤ rho b s m h hc σ₂ := by
  unfold rho; split_ifs <;> omega

private lemma rho_tau {b s m h hc j : ℕ} (hh : h ≤ hc) :
    rho b s m h hc (tau b s m h hc j) = j := by
  unfold rho tau; split_ifs <;> omega

private lemma tau_mono {b s m h hc j₁ j₂ : ℕ} (hh : h ≤ hc) (hj : j₁ ≤ j₂) :
    tau b s m h hc j₁ ≤ tau b s m h hc j₂ := by
  unfold tau; split_ifs <;> omega

private lemma tau_ge (b s m h hc j : ℕ) : b ≤ tau b s m h hc j := by
  unfold tau; split_ifs <;> omega

private lemma tau_le {b s m h hc m' j : ℕ} (hh : h ≤ hc) (hj : j ≤ s + (m + (h + m'))) :
    tau b s m h hc j ≤ b + s + m + 1 + hc + m' := by
  unfold tau; split_ifs <;> omega

end Setup

section Common

variable {P : BlockPartition G q} (D : MeetingData P)

private lemma common_single' {k : ℕ} (hk : k ≤ D.singleList.length) :
    D.common k = seqRecolor D.singleList D.singleColor D.Xc k :=
  walkConcat_left _ _ _ hk

private lemma common_c2' (hJ : seqRecolor D.singleList D.singleColor D.Xc D.singleList.length =
    D.comp 0) (k : ℕ) :
    D.common (D.singleList.length + k) =
      walkConcat D.comp D.compLen (walkConcat (seqRecolor D.h1List D.h1Color D.z)
        D.h1List.length (donate D.islandSet D.a D.b D.pair D.z₁)) k :=
  walkConcat_right (by rw [walkConcat_zero]; exact hJ) k

private lemma junction2' :
    D.comp D.compLen = walkConcat (seqRecolor D.h1List D.h1Color D.z) D.h1List.length
        (donate D.islandSet D.a D.b D.pair D.z₁) 0 := by
  rw [walkConcat_zero, seqRecolor_zero]
  rfl

private lemma junction3' :
    seqRecolor D.h1List D.h1Color D.z D.h1List.length =
      donate D.islandSet D.a D.b D.pair D.z₁ 0 := by
  rw [seqRecolor_of_length_le _ _ _ le_rfl, donate_zero]
  rfl

private lemma common_comp' (hJ : seqRecolor D.singleList D.singleColor D.Xc D.singleList.length =
    D.comp 0) {k : ℕ} (hk : k ≤ D.compLen) :
    D.common (D.singleList.length + k) = D.comp k := by
  rw [common_c2' D hJ, walkConcat_left _ _ _ hk]

private lemma common_h1' (hJ : seqRecolor D.singleList D.singleColor D.Xc D.singleList.length =
    D.comp 0) {k : ℕ} (hk : k ≤ D.h1List.length) :
    D.common (D.singleList.length + D.compLen + k) = seqRecolor D.h1List D.h1Color D.z k := by
  rw [Nat.add_assoc, common_c2' D hJ, walkConcat_right (junction2' D), walkConcat_left _ _ _ hk]

private lemma common_don' (hJ : seqRecolor D.singleList D.singleColor D.Xc D.singleList.length =
    D.comp 0) (k : ℕ) :
    D.common (D.singleList.length + D.compLen + D.h1List.length + k) =
      donate D.islandSet D.a D.b D.pair D.z₁ k := by
  rw [show D.singleList.length + D.compLen + D.h1List.length + k =
      D.singleList.length + (D.compLen + (D.h1List.length + k)) by omega,
    common_c2' D hJ, walkConcat_right (junction2' D), walkConcat_right (junction3' D)]

end Common

namespace Setup

variable {P : BlockPartition G q} (S : Setup P) {l : List (State W)}

private lemma Xc_eq' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init) (b₀ : Fin P.blocks) :
    (S.toMeeting l b₀).Xc = (S.at' l S.nB).1 := by
  have h := congrArg Prod.fst (S.at_boundary hS hl (k := S.nB) le_rfl)
  rw [h]
  exact (seqRecolor_of_length_le S.bList _ S.X (le_refl S.bList.length)).symm

private lemma junction1' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init)
    (b₀ : Fin P.blocks) :
    seqRecolor (S.toMeeting l b₀).singleList (S.toMeeting l b₀).singleColor
      (S.toMeeting l b₀).Xc (S.toMeeting l b₀).singleList.length = (S.toMeeting l b₀).comp 0 := by
  rw [S.Xc_eq' hS hl b₀]
  have h := congrArg Prod.fst (S.at_singles hS hl (k := S.sList.length) le_rfl)
  show seqRecolor S.sList (S.at' l S.tC).1 (S.at' l S.nB).1 S.sList.length =
    (S.at' l (S.tC + min 0 S.m)).1
  rw [Nat.zero_min, Nat.add_zero]
  exact h.symm

private lemma at_common (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init)
    (b₀ : Fin P.blocks) {σ : ℕ} (h1 : S.nB ≤ σ) (h2 : σ ≤ S.len) :
    (S.at' l σ).1 = (S.toMeeting l b₀).common
      (rho S.nB S.sList.length S.m (S.h1List l).length S.hset.card σ) := by
  have hJ := S.junction1' hS hl b₀
  have hXc := S.Xc_eq' hS hl b₀
  have hlen := S.h1_length hS hl
  have e_tC : S.tC = S.nB + S.sList.length := rfl
  have e_tD : S.tD = S.tC + S.m := rfl
  have e_tH : S.tH = S.tD + 1 := rfl
  have e_tR : S.tR = S.tH + S.hset.card := rfl
  have e_len : S.len = S.tR + S.m' := rfl
  have e_s : (S.toMeeting l b₀).singleList.length = S.sList.length := rfl
  have e_m : (S.toMeeting l b₀).compLen = S.m := rfl
  have e_h : (S.toMeeting l b₀).h1List.length = (S.h1List l).length := rfl
  unfold rho
  split_ifs with c1 c2
  · by_cases c : σ ≤ S.tC
    · obtain ⟨j, rfl⟩ : ∃ j, σ = S.nB + j := ⟨σ - S.nB, by omega⟩
      rw [show S.nB + j - S.nB = j by omega,
        common_single' _ (by rw [e_s]; omega), hXc]
      exact congrArg Prod.fst (S.at_singles hS hl (k := j) (by omega))
    · obtain ⟨i, rfl⟩ : ∃ i, σ = S.tC + i := ⟨σ - S.tC, by omega⟩
      rw [show S.tC + i - S.nB = (S.toMeeting l b₀).singleList.length + i by omega,
        common_comp' _ hJ (by rw [e_m]; omega)]
      show _ = (S.at' l (S.tC + min i S.m)).1
      rw [min_eq_left (by omega)]
  · obtain ⟨r, rfl⟩ : ∃ r, σ = S.tH + r := ⟨σ - S.tH, by omega⟩
    rw [show S.sList.length + S.m + min (S.tH + r - (S.nB + S.sList.length + S.m + 1))
        (S.h1List l).length = (S.toMeeting l b₀).singleList.length +
          (S.toMeeting l b₀).compLen + min r (S.h1List l).length by omega,
      common_h1' _ hJ (by rw [e_h]; omega)]
    have e1 : S.at' l (S.tH + r) = S.at' l (S.tH + min r (S.h1List l).length) := by
      by_cases hr : r ≤ (S.h1List l).length
      · rw [min_eq_left hr]
      · rw [S.h1_stay hS hl (by omega) (by omega),
          S.h1_stay hS hl (by rw [min_eq_right (by omega)]) (by omega)]
    rw [e1, S.at_h1 hS hl (by omega)]
    show _ = seqRecolor (S.h1List l) (S.at' l S.tR).1 (S.at' l (S.tC + min S.m S.m)).1 _
    rw [min_self]
    rfl
  · obtain ⟨i, rfl⟩ : ∃ i, σ = S.tR + i := ⟨σ - S.tR, by omega⟩
    rw [show S.sList.length + S.m + (S.h1List l).length +
        (S.tR + i - (S.nB + S.sList.length + S.m + 1 + S.hset.card)) =
          (S.toMeeting l b₀).singleList.length + (S.toMeeting l b₀).compLen +
            (S.toMeeting l b₀).h1List.length + i by omega,
      common_don' _ hJ i, S.at_replace hS hl (by omega)]
    have hz₁ : (S.toMeeting l b₀).z₁ = (S.at' l S.tR).1 := by
      have h3 := congrArg Prod.fst (S.at_h1 hS hl (r := (S.h1List l).length) le_rfl)
      rw [S.h1_stay hS hl le_rfl hlen] at h3
      rw [h3, seqRecolor_of_length_le _ _ _ le_rfl]
      show overwrite (S.h1List l).toFinset (S.at' l S.tR).1 (S.at' l (S.tC + min S.m S.m)).1 = _
      rw [min_self]
      rfl
    rw [hz₁]
    rfl

private lemma common_tau (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init)
    (b₀ : Fin P.blocks) {j : ℕ} (hj : j ≤ (S.toMeeting l b₀).commonLen) :
    (S.toMeeting l b₀).common j =
      (S.at' l (tau S.nB S.sList.length S.m (S.h1List l).length S.hset.card j)).1 := by
  have hlen := S.h1_length hS hl
  have hcl : (S.toMeeting l b₀).commonLen =
      S.sList.length + (S.m + ((S.h1List l).length + S.m')) := rfl
  have e_len : S.len = S.nB + S.sList.length + S.m + 1 + S.hset.card + S.m' := rfl
  rw [S.at_common hS hl b₀ (tau_ge _ _ _ _ _ _)
    (by rw [e_len]; exact tau_le hlen (hj.trans hcl.le)), rho_tau hlen]

private lemma common_zero' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init)
    (b₀ : Fin P.blocks) : (S.toMeeting l b₀).common 0 = (S.at' l S.nB).1 := by
  rw [S.common_tau hS hl b₀ (Nat.zero_le _)]
  congr 2

private lemma tracked_eq (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init)
    (b₀ : Fin P.blocks) {j : ℕ} (hj : j ≤ (S.toMeeting l b₀).commonLen) :
    tracked (S.toMeeting l b₀).common (S.toMeeting l b₀).T j =
      S.trackedAt l (tau S.nB S.sList.length S.m (S.h1List l).length S.hset.card j) := by
  have hlen := S.h1_length hS hl
  have hcl : (S.toMeeting l b₀).commonLen =
      S.sList.length + (S.m + ((S.h1List l).length + S.m')) := rfl
  have e_len : S.len = S.nB + S.sList.length + S.m + 1 + S.hset.card + S.m' := rfl
  have h0 := S.common_zero' hS hl b₀
  have hτ := tau_le (b := S.nB) (s := S.sList.length) (m := S.m) (hc := S.hset.card)
    (m' := S.m') hlen (hj.trans hcl.le)
  ext v
  simp only [tracked, trackedAt, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hall⟩
    refine ⟨hv, fun σ hσ1 hσ2 => ?_⟩
    rw [S.at_common hS hl b₀ hσ1 (by rw [e_len]; omega), hall _ ((rho_mono hlen hσ2).trans_eq
      (rho_tau hlen)), h0]
  · rintro ⟨hv, hall⟩
    refine ⟨hv, fun j' hj' => ?_⟩
    rw [S.common_tau hS hl b₀ (hj'.trans hj), h0]
    exact hall _ (tau_ge _ _ _ _ _ _) (tau_mono hlen hj')

private lemma route_visit' (hS : S.Valid) (hl : l ∈ S.chain.runs 0 S.len S.init)
    (b₀ : Fin P.blocks) (k : ℕ) :
    ∃ τ ≤ S.len, (S.toMeeting l b₀).route k = (S.at' l τ).1 ∨
      (S.nB ≤ τ ∧ (S.toMeeting l b₀).route k = S.secondAt l τ) := by
  have hlen := S.h1_length hS hl
  have hcl : (S.toMeeting l b₀).commonLen =
      S.sList.length + (S.m + ((S.h1List l).length + S.m')) := rfl
  have hclear : (S.toMeeting l b₀).clearList.length = S.nB := rfl
  have e_len : S.len = S.nB + S.sList.length + S.m + 1 + S.hset.card + S.m' := rfl
  by_cases hk1 : k ≤ S.nB + (S.toMeeting l b₀).commonLen
  · rw [MeetingData.route, walkConcat_left _ _ _ (by rw [hclear]; exact hk1)]
    by_cases hk2 : k ≤ S.nB
    · refine ⟨k, by rw [e_len]; omega, Or.inl ?_⟩
      rw [MeetingData.first, walkConcat_left _ _ _ (by rw [hclear]; exact hk2)]
      exact (congrArg Prod.fst (S.at_boundary hS hl hk2)).symm
    · obtain ⟨j, rfl⟩ : ∃ j, k = S.nB + j := ⟨k - S.nB, by omega⟩
      have hjunc : seqRecolor (S.toMeeting l b₀).clearList (S.toMeeting l b₀).clearColor
          (S.toMeeting l b₀).x (S.toMeeting l b₀).clearList.length =
            (S.toMeeting l b₀).common 0 := by
        rw [S.common_zero' hS hl b₀, ← S.Xc_eq' hS hl b₀, seqRecolor_of_length_le _ _ _ le_rfl]
        rfl
      rw [← hclear, MeetingData.first, walkConcat_right hjunc]
      refine ⟨tau S.nB S.sList.length S.m (S.h1List l).length S.hset.card j,
        by rw [e_len]; exact tau_le hlen (by omega), Or.inl ?_⟩
      exact S.common_tau hS hl b₀ (by omega)
  · have hr : (S.toMeeting l b₀).route k = (S.toMeeting l b₀).second
        ((S.toMeeting l b₀).commonLen - (k - (S.nB + (S.toMeeting l b₀).commonLen))) := by
      unfold MeetingData.route walkConcat walkReverse
      rw [if_neg (by rw [hclear]; exact hk1)]
      rfl
    have hj : (S.toMeeting l b₀).commonLen - (k - (S.nB + (S.toMeeting l b₀).commonLen)) ≤
        (S.toMeeting l b₀).commonLen := Nat.sub_le _ _
    refine ⟨tau S.nB S.sList.length S.m (S.h1List l).length S.hset.card
      ((S.toMeeting l b₀).commonLen - (k - (S.nB + (S.toMeeting l b₀).commonLen))),
      by rw [e_len]; exact tau_le hlen (hj.trans hcl.le), Or.inr ⟨tau_ge _ _ _ _ _ _, ?_⟩⟩
    rw [hr]
    unfold MeetingData.second secondPath secondAt
    rw [S.tracked_eq hS hl b₀ hj, S.common_tau hS hl b₀ hj]
    rfl

end Setup

/-- Runs of `n` steps grouped by their prefix of `τ` steps. -/
private lemma prefix_le {σ : Type*} [DecidableEq σ] (C : UChain σ) (s : σ) {n τ : ℕ}
    (hτ : τ ≤ n) (Pr : List σ → Prop) [DecidablePred Pr] :
    ∑ l ∈ C.runs 0 n s, (if Pr (l.take τ) then C.prob 0 s l else 0) ≤
      ∑ l ∈ (C.runs 0 τ s).filter Pr, C.prob 0 s l := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun l => l.take τ) (t := (C.runs 0 τ s).filter Pr)]
  · apply Finset.sum_le_sum
    intro l' hl'
    rw [Finset.mem_filter] at hl'
    rw [Finset.filter_filter]
    calc ∑ l ∈ (C.runs 0 n s).filter (fun l => Pr (l.take τ) ∧ l.take τ = l'), C.prob 0 s l
        ≤ ∑ l ∈ (C.runs 0 n s).filter (fun l => l.take τ = l'), C.prob 0 s l := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            rw [Finset.mem_filter] at hl ⊢
            exact ⟨hl.1, hl.2.2⟩
          · intro l _ _
            exact C.prob_nonneg _ _ _
      _ ≤ C.prob 0 s l' := C.prefix_sum_le 0 n τ s l' (C.length_of_mem_runs hl'.1)
  · intro l hl
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨C.take_mem_runs hl.1 hτ, hl.2⟩

/-- `record_bound` summed over records that determine the label sequence and the end state. -/
private lemma records_le {σ Λ U κ : Type*} [DecidableEq σ] [DecidableEq Λ] [DecidableEq κ]
    (us : Finset U) (C : U → UChain σ) (start : U → σ) (w : U → ℝ)
    (hw : ∀ u, 0 ≤ w u) (lab : U → ℕ → σ → σ → Λ) (Q : ℕ → Λ → σ → σ → ℝ) (c : ℕ → Λ → ℝ)
    (hQ : ∀ k x t s, 0 ≤ Q k x t s) (hrow : ∀ k x t (F : Finset σ), ∑ s ∈ F, Q k x t s ≤ 1)
    (hc : ∀ k x, 0 ≤ c k x)
    (hdom : ∀ u ∈ us, ∀ k s t, (C u).Reach (start u) k s → t ∈ (C u).opts k s →
      (C u).kernel k s t ≤ c k (lab u k s t) * Q k (lab u k s t) t s)
    {M : ℝ} (hM : ∀ x, ∑ u ∈ us.filter (fun u => start u = x), w u ≤ M) (n : ℕ)
    (filt : U → List σ → Prop) [∀ u, DecidablePred (filt u)]
    (Rs : Finset κ) (g : U → List σ → κ) (lsOf : κ → List Λ) (yOf : κ → σ)
    (hmaps : ∀ u ∈ us, ∀ l ∈ (C u).runs 0 n (start u), filt u l → g u l ∈ Rs)
    (hdet : ∀ u ∈ us, ∀ l ∈ (C u).runs 0 n (start u), filt u l →
      labelList (lab u) (start u) l = lsOf (g u l) ∧
        UChain.stateAt (start u) l n = yOf (g u l)) :
    ∑ u ∈ us, w u * ∑ l ∈ ((C u).runs 0 n (start u)).filter (filt u), (C u).prob 0 (start u) l ≤
      M * ∑ r ∈ Rs, factorProd c (lsOf r) := by
  calc ∑ u ∈ us, w u * ∑ l ∈ ((C u).runs 0 n (start u)).filter (filt u), (C u).prob 0 (start u) l
      ≤ ∑ u ∈ us, w u * ∑ r ∈ Rs, ∑ l ∈ ((C u).runs 0 n (start u)).filter
          (fun l => labelList (lab u) (start u) l = lsOf r ∧ UChain.stateAt (start u) l n = yOf r),
          (C u).prob 0 (start u) l := by
        apply Finset.sum_le_sum
        intro u hu
        apply mul_le_mul_of_nonneg_left _ (hw u)
        rw [← Finset.sum_fiberwise_of_maps_to (g := g u) (t := Rs)]
        · apply Finset.sum_le_sum
          intro r _
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            rw [Finset.mem_filter, Finset.mem_filter] at hl
            rw [Finset.mem_filter]
            obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hl
            have := hdet u hu l hl1 hl2
            rw [hl3] at this
            exact ⟨hl1, this⟩
          · intro l _ _
            exact (C u).prob_nonneg _ _ _
        · intro l hl
          rw [Finset.mem_filter] at hl
          exact hmaps u hu l hl.1 hl.2
    _ = ∑ r ∈ Rs, ∑ u ∈ us, w u * ∑ l ∈ ((C u).runs 0 n (start u)).filter
          (fun l => labelList (lab u) (start u) l = lsOf r ∧ UChain.stateAt (start u) l n = yOf r),
          (C u).prob 0 (start u) l := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ r ∈ Rs, M * factorProd c (lsOf r) := by
        apply Finset.sum_le_sum
        intro r _
        exact record_bound us C start w hw lab Q c hQ hrow hc hdom hM n (yOf r) (lsOf r)
    _ = M * ∑ r ∈ Rs, factorProd c (lsOf r) := by rw [Finset.mul_sum]

/-- The vector recorded by a label sequence: the last `.vector` label. -/
private def vecStep (acc : List (ℕ × ℕ)) : Label W → List (ℕ × ℕ)
  | .vector v => v
  | _ => acc

private def vecOf (ls : List (Label W)) : List (ℕ × ℕ) := ls.foldl vecStep []

omit [Fintype W] [LinearOrder W] in
private lemma vecOf_append (ls : List (Label W)) (x : Label W) :
    vecOf (ls ++ [x]) = vecStep (vecOf ls) x := by
  simp [vecOf, List.foldl_append]

private lemma labelList_take {σ Λ : Type*} (lab : ℕ → σ → σ → Λ) (s : σ) (l : List σ) {j : ℕ}
    (hj : j < l.length) :
    (labelList lab s l).take (j + 1) = (labelList lab s l).take j ++
      [lab j (UChain.stateAt s l j) (UChain.stateAt s l (j + 1))] := by
  unfold labelList
  rw [List.take_add_one]
  congr 1
  rw [List.getElem?_map, List.getElem?_range hj]
  rfl

namespace Setup

variable {P : BlockPartition G q} (S : Setup P)

private lemma opts_snd' {k : ℕ} {st st' : State W} (hk : k ≠ S.tD) (h : st' ∈ S.opts k st) :
    st'.2 = st.2 := by
  unfold opts at h
  split_ifs at h <;> simp only [Finset.mem_image, Finset.mem_singleton] at h
  all_goals (obtain ⟨_, _, rfl⟩ := h; rfl)

private lemma vecStep_label {k : ℕ} (hk : k ≠ S.tD) (acc : List (ℕ × ℕ)) (st st' : State W) :
    vecStep acc (S.label k st st') = acc := by
  unfold label
  split_ifs <;> rfl

private lemma label_tD (st st' : State W) : S.label S.tD st st' = .vector st'.2 := by
  have e1 : S.tD = S.bList.length + S.sList.length + S.m := rfl
  have e2 : S.tC = S.bList.length + S.sList.length := rfl
  have h1 : ¬ S.tD < S.bList.length := by omega
  have h2 : ¬ S.tD - S.bList.length < S.sList.length := by omega
  have h3 : ¬ S.tD - S.tC < S.m := by omega
  unfold label
  rw [dif_neg h1, dif_neg h2, dif_neg h3, if_pos rfl]

private lemma snd_vecOf {n : ℕ} {l : List (State W)} (hl : l ∈ S.chain.runs 0 n S.init) :
    (S.at' l n).2 = vecOf (labelList S.label S.init l) := by
  have hlen := S.chain.length_of_mem_runs hl
  have key : ∀ j ≤ n, (S.at' l j).2 = vecOf ((labelList S.label S.init l).take j) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [labelList_take _ _ _ (by omega), vecOf_append, ← ih (by omega)]
      have hstep := S.chain.step_mem hl (j := j) (by omega)
      rw [zero_add] at hstep
      by_cases hjD : j = S.tD
      · subst hjD
        show _ = vecStep _ (S.label S.tD _ _)
        rw [label_tD]
        rfl
      · show _ = vecStep _ (S.label j _ _)
        rw [S.vecStep_label hjD]
        exact S.opts_snd' hjD hstep
  rw [key n le_rfl, List.take_of_length_le]
  simp [labelList, hlen]

private lemma secondAt_take (l : List (State W)) (τ : ℕ) :
    S.secondAt (l.take τ) τ = S.secondAt l τ := by
  have h : ∀ j ≤ τ, S.at' (l.take τ) j = S.at' l j := fun j hj => UChain.stateAt_take hj
  unfold secondAt trackedAt
  rw [h τ le_rfl]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, hall⟩
    refine ⟨hv, fun j h1 h2 => ?_⟩
    have := hall j h1 h2
    rwa [h j h2, h _ (h1.trans h2)] at this
  · rintro ⟨hv, hall⟩
    refine ⟨hv, fun j h1 h2 => ?_⟩
    rw [h j h2, h _ (h1.trans h2)]
    exact hall j h1 h2

private lemma prefixA (τ : ℕ) (y : W → ℕ) :
    ∑ l ∈ S.chain.runs 0 S.len S.init, S.chain.prob 0 S.init l *
        (if τ ≤ S.len ∧ (S.at' l τ).1 = y then 1 else 0) ≤
      ∑ l ∈ (S.chain.runs 0 τ S.init).filter (fun l => (S.at' l τ).1 = y),
        S.chain.prob 0 S.init l := by
  by_cases hτ : τ ≤ S.len
  · refine le_trans (le_of_eq ?_) (prefix_le S.chain S.init hτ (fun l => (S.at' l τ).1 = y))
    apply Finset.sum_congr rfl
    intro l _
    have : S.at' (l.take τ) τ = S.at' l τ := UChain.stateAt_take le_rfl
    rw [this]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.2 h2
    · exact absurd ⟨hτ, h2⟩ h1
    · ring
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun l _ => S.chain.prob_nonneg _ _ _)
    apply Finset.sum_eq_zero
    intro l _
    rw [if_neg (fun h => hτ h.1), mul_zero]

private lemma prefixB (τ : ℕ) (y : W → ℕ) :
    ∑ l ∈ S.chain.runs 0 S.len S.init, S.chain.prob 0 S.init l *
        (if τ ≤ S.len ∧ S.nB ≤ τ ∧ S.secondAt l τ = y then 1 else 0) ≤
      ∑ l ∈ (S.chain.runs 0 τ S.init).filter (fun l => S.nB ≤ τ ∧ S.secondAt l τ = y),
        S.chain.prob 0 S.init l := by
  by_cases hτ : τ ≤ S.len
  · refine le_trans (le_of_eq ?_) (prefix_le S.chain S.init hτ
      (fun l => S.nB ≤ τ ∧ S.secondAt l τ = y))
    apply Finset.sum_congr rfl
    intro l _
    rw [S.secondAt_take]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.2 h2
    · exact absurd ⟨hτ, h2⟩ h1
    · ring
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun l _ => S.chain.prob_nonneg _ _ _)
    apply Finset.sum_eq_zero
    intro l _
    rw [if_neg (fun h => hτ h.1), mul_zero]

end Setup

namespace RouteFamily

variable {E : TerminalEdges t} {J : ℝ} {h : E.IncidenceBound J}
  {good : Fin E.count → Fin t.lifts → Bool} {P : BlockPartition G q} (F : RouteFamily E h good P)

open scoped Classical in
/-- Records of first-half visits at time `τ` with colouring `x`. -/
noncomputable def firstRecords (τ : ℕ) (x : W → ℕ) : Finset (List (Label W)) :=
  (univ.filter fun eu : Fin E.count × Fin t.lifts => (E.lifts h good).source eu.1 eu.2 ≠ 0).biUnion
    fun eu => (((F.setup eu.1 eu.2).chain.runs 0 τ (F.setup eu.1 eu.2).init).filter
      (fun l => ((F.setup eu.1 eu.2).at' l τ).1 = x)).image
        (labelList (F.setup eu.1 eu.2).label (F.setup eu.1 eu.2).init)

open scoped Classical in
/-- Records of second-half visits at time `τ` with colouring `x`: the labels,
the tracked sites and the pair. -/
noncomputable def secondRecords (τ : ℕ) (x : W → ℕ) :
    Finset (List (Label W) × Finset W × ℕ × ℕ) :=
  (univ.filter fun eu : Fin E.count × Fin t.lifts => (E.lifts h good).source eu.1 eu.2 ≠ 0).biUnion
    fun eu => (((F.setup eu.1 eu.2).chain.runs 0 τ (F.setup eu.1 eu.2).init).filter
      (fun l => (F.setup eu.1 eu.2).nB ≤ τ ∧ (F.setup eu.1 eu.2).secondAt l τ = x)).image
        fun l => (labelList (F.setup eu.1 eu.2).label (F.setup eu.1 eu.2).init l,
          (F.setup eu.1 eu.2).trackedAt l τ, (F.setup eu.1 eu.2).a, (F.setup eu.1 eu.2).b)

/-- The record sum at time `τ` and colouring `x`. -/
noncomputable def recordSum (τ : ℕ) (x : W → ℕ) : ℝ :=
  (∑ ls ∈ F.firstRecords τ x, factorProd (fun _ => factor G q F.A) ls) +
    ∑ r ∈ F.secondRecords τ x, factorProd (fun _ => factor G q F.A) r.1

/-- Every visit of a path is a first-half or a second-half visit of its run. -/
theorem route_visit (hc : P.Covers) (i : Fin F.count) {k : ℕ}
    (hk : k ≤ (F.meet i).routeLen) :
    ∃ τ ≤ (F.setup (F.edge i) (F.src i)).len,
      (F.meet i).route k = ((F.setup (F.edge i) (F.src i)).at' (F.run i) τ).1 ∨
        ((F.setup (F.edge i) (F.src i)).nB ≤ τ ∧
          (F.meet i).route k = (F.setup (F.edge i) (F.src i)).secondAt (F.run i) τ) := by
  obtain ⟨hsrc, hl⟩ := F.active i
  exact (F.setup (F.edge i) (F.src i)).route_visit' (F.valid _ _ hsrc) hl F.b₀ k

private lemma sum_entry (G' : Fin E.count × Fin t.lifts × List (State W) → ℝ) :
    ∑ i, G' (F.entry i) = ∑ z ∈ F.idx, G' z := by
  unfold RouteFamily.entry
  rw [← Finset.sum_coe_sort F.idx]
  exact Equiv.sum_comp F.idx.equivFin.symm (fun z => G' z.val)

open scoped Classical in
private lemma sum_idx (G' : Fin E.count × Fin t.lifts × List (State W) → ℝ) :
    ∑ z ∈ F.idx, G' z = ∑ eu ∈ univ.filter (fun eu : Fin E.count × Fin t.lifts =>
      (E.lifts h good).source eu.1 eu.2 ≠ 0),
      ∑ l ∈ (F.setup eu.1 eu.2).chain.runs 0 (F.setup eu.1 eu.2).len (F.setup eu.1 eu.2).init,
        G' (eu.1, eu.2, l) := by
  unfold RouteFamily.idx
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun eu _ => ?_
    rw [Finset.sum_image]
    intro a _ b _ hab
    simpa using hab
  · intro eu _ eu' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [Finset.mem_image] at hz hz'
    obtain ⟨l, _, rfl⟩ := hz
    obtain ⟨l', _, h'⟩ := hz'
    apply hne
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1.symm h'.2.1.symm

open scoped Classical in
private lemma start_mass (hJ : 0 ≤ J)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card) (s : State W) :
    ∑ u ∈ (univ.filter fun eu : Fin E.count × Fin t.lifts =>
        (E.lifts h good).source eu.1 eu.2 ≠ 0).filter (fun u => (F.setup u.1 u.2).init = s),
      (E.lifts h good).source u.1 u.2 ≤ 2 * J * (1 / ((Ω G (unifList q)).card : ℝ)) := by
  have hcard : 0 ≤ 1 / ((Ω G (unifList q)).card : ℝ) := by positivity
  calc _ ≤ ∑ u : Fin E.count × Fin t.lifts, if (t.joint.base u.2).val = s.1 then
          (E.lifts h good).source u.1 u.2 else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rw [← F.base_src _ _ hu.1, ← hu.2]
          rfl
        · intro u _ _
          exact EdgeLifts.source_nonneg _ _ _
    _ = ∑ u' : Fin t.lifts, ∑ e : Fin E.count, if (t.joint.base u').val = s.1 then
          (E.lifts h good).source e u' else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ u' : Fin t.lifts, if (t.joint.base u').val = s.1 then
          2 * J * t.joint.joint u' else 0 := by
        apply Finset.sum_le_sum
        intro u' _
        split_ifs
        · calc ∑ e, (E.lifts h good).source e u' ≤ 2 * (E.lifts h good).incidence u' :=
                EdgeLifts.source_sum_le _ u'
            _ ≤ 2 * (J * t.joint.joint u') := by
                gcongr
                exact E.incidence_le h good u'
            _ = _ := by ring
        · simp
    _ = 2 * J * ∑ u' : Fin t.lifts, if (t.joint.base u').val = s.1 then
          t.joint.joint u' else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        split_ifs <;> simp
    _ ≤ 2 * J * (1 / ((Ω G (unifList q)).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        by_cases hs : s.1 ∈ Ω G (unifList q)
        · refine le_trans (le_of_eq ?_) (hμ ⟨s.1, hs⟩)
          unfold load
          refine Finset.sum_congr rfl fun u' _ => ?_
          by_cases hb : (t.joint.base u').val = s.1
          · rw [if_pos hb, if_pos (Subtype.ext hb)]
          · rw [if_neg hb, if_neg (fun e => hb (congrArg Subtype.val e))]
        · refine le_trans (le_of_eq ?_) hcard
          apply Finset.sum_eq_zero
          intro u' _
          rw [if_neg]
          intro hb
          exact hs (hb ▸ (t.joint.base u').2)

private lemma visits_le_ind (hc : P.Covers) {N : ℕ} (hN : ∀ e u, (E.lifts h good).source e u ≠ 0 →
    (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
      (F.setup e u).hset.card + (F.setup e u).m') ≤ N)
    {L : ℕ} (hL : ∀ e u, (E.lifts h good).source e u ≠ 0 → (F.setup e u).len ≤ L)
    (x : ↥(Ω G (unifList q))) :
    ((E.lifts h good).routed (F.paths hc hN) F.edge).visits x ≤
      ((N : ℝ) + 1) * ∑ τ ∈ range (L + 1), ∑ i,
        (E.lifts h good).source (F.edge i) (F.src i) * F.wt i *
        ((if τ ≤ (F.setup (F.edge i) (F.src i)).len ∧
            ((F.setup (F.edge i) (F.src i)).at' (F.run i) τ).1 = x.val then 1 else 0) +
         (if τ ≤ (F.setup (F.edge i) (F.src i)).len ∧ (F.setup (F.edge i) (F.src i)).nB ≤ τ ∧
            (F.setup (F.edge i) (F.src i)).secondAt (F.run i) τ = x.val then 1 else 0)) := by
  unfold Paths.visits load
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := range (L + 1)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  beta_reduce
  have hsw : 0 ≤ (E.lifts h good).source (F.edge i) (F.src i) * F.wt i :=
    mul_nonneg (EdgeLifts.source_nonneg _ _ _) (F.wt_nonneg i)
  set S := F.setup (F.edge i) (F.src i) with hS
  have hind : ∀ τ, 0 ≤ (if τ ≤ S.len ∧ (S.at' (F.run i) τ).1 = x.val then (1 : ℝ) else 0) +
      (if τ ≤ S.len ∧ S.nB ≤ τ ∧ S.secondAt (F.run i) τ = x.val then (1 : ℝ) else 0) := by
    intro τ
    split_ifs <;> norm_num
  by_cases hex : ∃ k : Fin (N + 1), ((E.lifts h good).routed (F.paths hc hN) F.edge).path i k = x
  · obtain ⟨k, hk⟩ := hex
    have hroute : (F.meet i).route (min (k : ℕ) (F.meet i).routeLen) = x.val :=
      congrArg Subtype.val hk
    obtain ⟨τ, hτ, hor⟩ := F.route_visit hc i (min_le_right (k : ℕ) _)
    have hτL : τ ≤ L := hτ.trans (hL _ _ (F.active i).1)
    have hone : (1 : ℝ) ≤ ∑ τ' ∈ range (L + 1),
        ((if τ' ≤ S.len ∧ (S.at' (F.run i) τ').1 = x.val then (1 : ℝ) else 0) +
          (if τ' ≤ S.len ∧ S.nB ≤ τ' ∧ S.secondAt (F.run i) τ' = x.val then (1 : ℝ) else 0)) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun τ' =>
        (if τ' ≤ S.len ∧ (S.at' (F.run i) τ').1 = x.val then (1 : ℝ) else 0) +
          (if τ' ≤ S.len ∧ S.nB ≤ τ' ∧ S.secondAt (F.run i) τ' = x.val then (1 : ℝ) else 0))
        (fun τ' _ => hind τ') (Finset.mem_range.mpr (by omega : τ < L + 1)))
      rcases hor with h1 | ⟨h1, h2⟩
      · rw [if_pos (show τ ≤ S.len ∧ (S.at' (F.run i) τ).1 = x.val from
          ⟨hτ, h1.symm.trans hroute⟩)]
        split_ifs <;> norm_num
      · rw [if_pos (show τ ≤ S.len ∧ S.nB ≤ τ ∧ S.secondAt (F.run i) τ = x.val from
          ⟨hτ, h1, h2.symm.trans hroute⟩)]
        split_ifs <;> norm_num
    calc _ ≤ ∑ y : Fin (N + 1), (E.lifts h good).source (F.edge i) (F.src i) * F.wt i := by
          apply Finset.sum_le_sum
          intro y _
          split_ifs
          · exact le_rfl
          · exact hsw
      _ = ((N : ℝ) + 1) * ((E.lifts h good).source (F.edge i) (F.src i) * F.wt i) := by
          simp
      _ ≤ ((N : ℝ) + 1) * (((E.lifts h good).source (F.edge i) (F.src i) * F.wt i) *
          ∑ τ' ∈ range (L + 1),
            ((if τ' ≤ S.len ∧ (S.at' (F.run i) τ').1 = x.val then (1 : ℝ) else 0) +
              (if τ' ≤ S.len ∧ S.nB ≤ τ' ∧ S.secondAt (F.run i) τ' = x.val then (1 : ℝ)
                else 0))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hsw hone) (by positivity)
      _ = _ := by rw [Finset.mul_sum]
  · push Not at hex
    rw [Finset.sum_eq_zero fun y _ => if_neg (hex y)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ => mul_nonneg hsw (hind τ))

open scoped Classical in
private lemma sumA_le (hq : 4 ≤ q) (hJ : 0 ≤ J)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card) (τ : ℕ)
    (y : W → ℕ) :
    ∑ i, (E.lifts h good).source (F.edge i) (F.src i) * F.wt i *
      (if τ ≤ (F.setup (F.edge i) (F.src i)).len ∧
          ((F.setup (F.edge i) (F.src i)).at' (F.run i) τ).1 = y then 1 else 0) ≤
      2 * J * (1 / ((Ω G (unifList q)).card : ℝ)) *
        ∑ ls ∈ F.firstRecords τ y, factorProd (fun _ => factor G q F.A) ls := by
  have e := F.sum_entry (fun z : Fin E.count × Fin t.lifts × List (State W) =>
    (E.lifts h good).source z.1 z.2.1 *
      ((F.setup z.1 z.2.1).chain.prob 0 (F.setup z.1 z.2.1).init z.2.2 *
        (if τ ≤ (F.setup z.1 z.2.1).len ∧ ((F.setup z.1 z.2.1).at' z.2.2 τ).1 = y
          then 1 else 0)))
  rw [F.sum_idx] at e
  rw [Finset.sum_congr rfl fun i _ => mul_assoc _ _ _]
  refine (le_of_eq e).trans ?_
  calc ∑ eu ∈ univ.filter (fun eu : Fin E.count × Fin t.lifts =>
          (E.lifts h good).source eu.1 eu.2 ≠ 0),
        ∑ l ∈ (F.setup eu.1 eu.2).chain.runs 0 (F.setup eu.1 eu.2).len (F.setup eu.1 eu.2).init,
          (E.lifts h good).source eu.1 eu.2 *
            ((F.setup eu.1 eu.2).chain.prob 0 (F.setup eu.1 eu.2).init l *
              (if τ ≤ (F.setup eu.1 eu.2).len ∧ ((F.setup eu.1 eu.2).at' l τ).1 = y
                then 1 else 0))
      ≤ ∑ eu ∈ univ.filter (fun eu : Fin E.count × Fin t.lifts =>
          (E.lifts h good).source eu.1 eu.2 ≠ 0),
        (E.lifts h good).source eu.1 eu.2 *
          ∑ l ∈ ((F.setup eu.1 eu.2).chain.runs 0 τ (F.setup eu.1 eu.2).init).filter
            (fun l => ((F.setup eu.1 eu.2).at' l τ).1 = y),
            (F.setup eu.1 eu.2).chain.prob 0 (F.setup eu.1 eu.2).init l := by
        apply Finset.sum_le_sum
        intro eu _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((F.setup eu.1 eu.2).prefixA τ y)
          (EdgeLifts.source_nonneg _ _ _)
    _ ≤ _ := by
        refine records_le (σ := State W) (Λ := Label W) (U := Fin E.count × Fin t.lifts)
          (κ := List (Label W)) _ (fun u => (F.setup u.1 u.2).chain) (fun u => (F.setup u.1 u.2).init)
          (fun u => (E.lifts h good).source u.1 u.2) (fun u => EdgeLifts.source_nonneg _ _ _)
          (fun u => (F.setup u.1 u.2).label) (fun _ x t s => revKernel G q x t s)
          (fun _ x => factor G q F.A x) (fun _ x t s => revKernel_nonneg x t s)
          (fun _ x t Fs => revKernel_row x t Fs) (fun _ x => factor_nonneg F.A hq x) ?_
          (F.start_mass hJ hμ) τ (fun u l => ((F.setup u.1 u.2).at' l τ).1 = y)
          (F.firstRecords τ y) (fun u l => labelList (F.setup u.1 u.2).label (F.setup u.1 u.2).init l)
          id (fun ls => (y, vecOf ls)) ?_ ?_
        · intro u hu k s st hreach hst
          have hu' := (Finset.mem_filter.mp hu).2
          exact (F.setup u.1 u.2).kernel_le (F.valid _ _ hu') F.A_pos (F.numeric _ _ hu')
            (F.donors _ _ hu') hreach hst
        · intro u hu l hl hf
          unfold firstRecords
          rw [Finset.mem_biUnion]
          exact ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl, hf⟩)⟩
        · intro u _ l hl hf
          exact ⟨rfl, Prod.ext hf ((F.setup u.1 u.2).snd_vecOf hl)⟩

open scoped Classical in
private lemma sumB_le (hq : 4 ≤ q) (hJ : 0 ≤ J)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card) (τ : ℕ)
    (y : W → ℕ) :
    ∑ i, (E.lifts h good).source (F.edge i) (F.src i) * F.wt i *
      (if τ ≤ (F.setup (F.edge i) (F.src i)).len ∧ (F.setup (F.edge i) (F.src i)).nB ≤ τ ∧
          (F.setup (F.edge i) (F.src i)).secondAt (F.run i) τ = y then 1 else 0) ≤
      2 * J * (1 / ((Ω G (unifList q)).card : ℝ)) *
        ∑ r ∈ F.secondRecords τ y, factorProd (fun _ => factor G q F.A) r.1 := by
  have e := F.sum_entry (fun z : Fin E.count × Fin t.lifts × List (State W) =>
    (E.lifts h good).source z.1 z.2.1 *
      ((F.setup z.1 z.2.1).chain.prob 0 (F.setup z.1 z.2.1).init z.2.2 *
        (if τ ≤ (F.setup z.1 z.2.1).len ∧ (F.setup z.1 z.2.1).nB ≤ τ ∧
          (F.setup z.1 z.2.1).secondAt z.2.2 τ = y then 1 else 0)))
  rw [F.sum_idx] at e
  rw [Finset.sum_congr rfl fun i _ => mul_assoc _ _ _]
  refine (le_of_eq e).trans ?_
  calc ∑ eu ∈ univ.filter (fun eu : Fin E.count × Fin t.lifts =>
          (E.lifts h good).source eu.1 eu.2 ≠ 0),
        ∑ l ∈ (F.setup eu.1 eu.2).chain.runs 0 (F.setup eu.1 eu.2).len (F.setup eu.1 eu.2).init,
          (E.lifts h good).source eu.1 eu.2 *
            ((F.setup eu.1 eu.2).chain.prob 0 (F.setup eu.1 eu.2).init l *
              (if τ ≤ (F.setup eu.1 eu.2).len ∧ (F.setup eu.1 eu.2).nB ≤ τ ∧
                (F.setup eu.1 eu.2).secondAt l τ = y then 1 else 0))
      ≤ ∑ eu ∈ univ.filter (fun eu : Fin E.count × Fin t.lifts =>
          (E.lifts h good).source eu.1 eu.2 ≠ 0),
        (E.lifts h good).source eu.1 eu.2 *
          ∑ l ∈ ((F.setup eu.1 eu.2).chain.runs 0 τ (F.setup eu.1 eu.2).init).filter
            (fun l => (F.setup eu.1 eu.2).nB ≤ τ ∧ (F.setup eu.1 eu.2).secondAt l τ = y),
            (F.setup eu.1 eu.2).chain.prob 0 (F.setup eu.1 eu.2).init l := by
        apply Finset.sum_le_sum
        intro eu _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((F.setup eu.1 eu.2).prefixB τ y)
          (EdgeLifts.source_nonneg _ _ _)
    _ ≤ _ := by
        refine records_le (σ := State W) (Λ := Label W) (U := Fin E.count × Fin t.lifts)
          (κ := List (Label W) × Finset W × ℕ × ℕ) _ (fun u => (F.setup u.1 u.2).chain)
          (fun u => (F.setup u.1 u.2).init)
          (fun u => (E.lifts h good).source u.1 u.2) (fun u => EdgeLifts.source_nonneg _ _ _)
          (fun u => (F.setup u.1 u.2).label) (fun _ x t s => revKernel G q x t s)
          (fun _ x => factor G q F.A x) (fun _ x t s => revKernel_nonneg x t s)
          (fun _ x t Fs => revKernel_row x t Fs) (fun _ x => factor_nonneg F.A hq x) ?_
          (F.start_mass hJ hμ) τ
          (fun u l => (F.setup u.1 u.2).nB ≤ τ ∧ (F.setup u.1 u.2).secondAt l τ = y)
          (F.secondRecords τ y)
          (fun u l => (labelList (F.setup u.1 u.2).label (F.setup u.1 u.2).init l,
            (F.setup u.1 u.2).trackedAt l τ, (F.setup u.1 u.2).a, (F.setup u.1 u.2).b))
          (fun r => r.1) (fun r => (pairFlip r.2.2.1 r.2.2.2 r.2.1 y, vecOf r.1)) ?_ ?_
        · intro u hu k s st hreach hst
          have hu' := (Finset.mem_filter.mp hu).2
          exact (F.setup u.1 u.2).kernel_le (F.valid _ _ hu') F.A_pos (F.numeric _ _ hu')
            (F.donors _ _ hu') hreach hst
        · intro u hu l hl hf
          unfold secondRecords
          rw [Finset.mem_biUnion]
          exact ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl, hf⟩)⟩
        · intro u _ l hl hf
          refine ⟨rfl, Prod.ext ?_ ((F.setup u.1 u.2).snd_vecOf hl)⟩
          show ((F.setup u.1 u.2).at' l τ).1 = pairFlip (F.setup u.1 u.2).a (F.setup u.1 u.2).b
            ((F.setup u.1 u.2).trackedAt l τ) y
          rw [← hf.2]
          unfold Setup.secondAt
          rw [pairFlip_pairFlip]

/-- `hv` reduced to the record sums. -/
theorem visits_le_records (hc : P.Covers) {N : ℕ} (hN : ∀ e u, (E.lifts h good).source e u ≠ 0 →
    (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
      (F.setup e u).hset.card + (F.setup e u).m') ≤ N)
    (hq : 4 ≤ q) (hJ : 0 ≤ J)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    {L : ℕ} (hL : ∀ e u, (E.lifts h good).source e u ≠ 0 → (F.setup e u).len ≤ L)
    (x : ↥(Ω G (unifList q))) :
    ((E.lifts h good).routed (F.paths hc hN) F.edge).visits x ≤
      (2 * J * (1 / ((Ω G (unifList q)).card : ℝ))) * ((N : ℝ) + 1) *
        ∑ τ ∈ range (L + 1), F.recordSum τ x.val := by
  refine (F.visits_le_ind hc hN hL x).trans ?_
  rw [mul_comm (2 * J * (1 / ((Ω G (unifList q)).card : ℝ))) ((N : ℝ) + 1), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro τ _
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  unfold recordSum
  rw [mul_add]
  exact add_le_add (F.sumA_le hq hJ hμ τ x.val) (F.sumB_le hq hJ hμ τ x.val)

end RouteFamily

end Endpoint.External.RouteModel
