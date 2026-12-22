import Endpoint.External.MeetingTests
import Endpoint.External.OppositeHistory
import Endpoint.External.BlockTerminal

/-! # Connecting the meeting routes to the terminal data

`pathsOfWalks` turns walks on proper colourings, each step inside one block,
into `Routing.Paths` with the block means (padding by the last state).
`pathsOfMeetings` does this for the routes of `MeetingData`, which start at
`x` and end at `X†`. `ofMeetings` is `ofConditionalPathsBlocks` for these
actual paths: the tag is the pair with a further mark,
the region is the neighbourhood of the tree, the moved sites are the cleared
boundary and the old bits record which boundary sites had colour `a`. The
region size bound, the inclusion of the moved sites, and the decoding of the
source are derived (`meetings_size`, `meetings_sub`, `meetings_decode`) from
the opposite-lift decoding `opposite_decode`. `like_of_ratio` turns the
likelihood ratio into the hypothesis `hlike` when the joint law factors
through the likelihood.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Routing Endpoint.Pinning

namespace Endpoint.External.Route

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

section Walks

variable {U ι : Type*}

/-- Paths from walks: the `i`-th path is the walk `y i`, padded to length `N`. -/
noncomputable def pathsOfWalks (P : BlockPartition G q) (Lf : Lift ↥(Ω G (unifList q)) U)
    (f : (W → ℕ) → ℝ) (N : ℕ) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (src dst : ι → U)
    (y : ι → ℕ → W → ℕ) (n : ι → ℕ) (blk : ι → ℕ → Fin P.blocks)
    (hwalk : ∀ i, IsWalk G (unifList q) P.part (y i) (n i) (blk i)) (hn : ∀ i, n i ≤ N)
    (hsrc : ∀ i, (Lf.base (src i)).val = y i 0)
    (hdst : ∀ i, (Lf.base (dst i)).val = y i (n i)) :
    Paths ↥(Ω G (unifList q)) U (Fin P.blocks) ι N Lf (blockMean P f) where
  weight := weight
  nonneg := hw
  src := src
  dst := dst
  path i := walkPath P (hwalk i) N
  start i := Subtype.ext ((walkPath_zero P (hwalk i) N).trans (hsrc i).symm)
  stop i := Subtype.ext ((walkPath_last P (hwalk i) (hn i)).trans (hdst i).symm)
  step i := walkStep (blk i) N
  move i r := walkPath_move P (hwalk i) N f r

/-- Paths from meeting routes: from `x` to `X†`. -/
noncomputable def pathsOfMeetings (P : BlockPartition G q) (Lf : Lift ↥(Ω G (unifList q)) U)
    (f : (W → ℕ) → ℝ) (N : ℕ) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (src dst : ι → U)
    (D : ι → MeetingData P) (owner : W → Fin P.blocks) (b₀ : Fin P.blocks)
    (hD : ∀ i, MeetingHyp (D i) owner) (hN : ∀ i, (D i).routeLen ≤ N)
    (hsrc : ∀ i, (Lf.base (src i)).val = (D i).x)
    (hdst : ∀ i, (Lf.base (dst i)).val = (D i).dagger) :
    Paths ↥(Ω G (unifList q)) U (Fin P.blocks) ι N Lf (blockMean P f) :=
  pathsOfWalks P Lf f N weight hw src dst (fun i => (D i).route) (fun i => (D i).routeLen)
    (fun i => (D i).routeBlock owner b₀) (fun i => (MeetingData.meeting (hD i) b₀).1) hN
    (fun i => (hsrc i).trans (MeetingData.meeting (hD i) b₀).2.1.symm)
    (fun i => (hdst i).trans (MeetingData.meeting (hD i) b₀).2.2.1.symm)

theorem pathsOfMeetings_src (P : BlockPartition G q) (Lf : Lift ↥(Ω G (unifList q)) U)
    (f : (W → ℕ) → ℝ) (N : ℕ) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (src dst : ι → U)
    (D : ι → MeetingData P) (owner : W → Fin P.blocks) (b₀ : Fin P.blocks)
    (hD : ∀ i, MeetingHyp (D i) owner) (hN : ∀ i, (D i).routeLen ≤ N)
    (hsrc : ∀ i, (Lf.base (src i)).val = (D i).x)
    (hdst : ∀ i, (Lf.base (dst i)).val = (D i).dagger) (i : ι) :
    (pathsOfMeetings P Lf f N weight hw src dst D owner b₀ hD hN hsrc hdst).src i = src i ∧
      (pathsOfMeetings P Lf f N weight hw src dst D owner b₀ hD hN hsrc hdst).dst i = dst i ∧
      (pathsOfMeetings P Lf f N weight hw src dst D owner b₀ hD hN hsrc hdst).weight i =
        weight i :=
  ⟨rfl, rfl, rfl⟩

/-- Every state of a meeting path is a state of the route. -/
theorem pathsOfMeetings_path (P : BlockPartition G q) (Lf : Lift ↥(Ω G (unifList q)) U)
    (f : (W → ℕ) → ℝ) (N : ℕ) (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (src dst : ι → U)
    (D : ι → MeetingData P) (owner : W → Fin P.blocks) (b₀ : Fin P.blocks)
    (hD : ∀ i, MeetingHyp (D i) owner) (hN : ∀ i, (D i).routeLen ≤ N)
    (hsrc : ∀ i, (Lf.base (src i)).val = (D i).x)
    (hdst : ∀ i, (Lf.base (dst i)).val = (D i).dagger) (i : ι) (k : Fin (N + 1)) :
    ((pathsOfMeetings P Lf f N weight hw src dst D owner b₀ hD hN hsrc hdst).path i k).val =
      (D i).route (min k (D i).routeLen) :=
  rfl

end Walks

section Terminal

variable {ι : Type*} {lifts m : ℕ}

/-- The tag of a meeting route: its pair of colours and a further mark. -/
def meetingTag {P : BlockPartition G q} (D : ι → MeetingData P)
    (hpair : ∀ i, (D i).a < q ∧ (D i).b < q) (mark : ι → Fin m) (i : ι) :
    Fin q × Fin q × Fin m :=
  (⟨(D i).a, (hpair i).1⟩, ⟨(D i).b, (hpair i).2⟩, mark i)

/-- The region of a tag: the neighbourhood of its tree, if the tree is small. -/
noncomputable def meetingRegion (treeOf : Fin lifts → Fin q × Fin q × Fin m → Finset W)
    (l : ℕ) (u : Fin lifts) (z : Fin q × Fin q × Fin m) : Finset W :=
  if (treeOf u z).card ≤ l then nbhd G (treeOf u z) else ∅

theorem meetings_size (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (treeOf : Fin lifts → Fin q × Fin q × Fin m → Finset W) (l : ℕ) (u : Fin lifts)
    (z : Fin q × Fin q × Fin m) : (meetingRegion (G := G) treeOf l u z).card ≤ q * l := by
  unfold meetingRegion
  split_ifs with h
  · exact (nbhd_card_le (G := G) (T := treeOf u z) (fun v => by have := hdeg v; omega)).trans
      (Nat.mul_le_mul_left q h)
  · simp

theorem meetings_sub {P : BlockPartition G q} {owner : W → Fin P.blocks}
    (D : ι → MeetingData P) (hD : ∀ i, MeetingHyp (D i) owner)
    (hpair : ∀ i, (D i).a < q ∧ (D i).b < q) (mark : ι → Fin m)
    (treeOf : Fin lifts → Fin q × Fin q × Fin m → Finset W) (l : ℕ) (dst : ι → Fin lifts)
    (htree : ∀ i, (D i).T = treeOf (dst i) (meetingTag D hpair mark i))
    (hTl : ∀ i, (D i).T.card ≤ l) (i : ι) :
    (D i).clearList.toFinset ⊆
      meetingRegion (G := G) treeOf l (dst i) (meetingTag D hpair mark i) := by
  unfold meetingRegion
  rw [← htree i, if_pos (hTl i)]
  exact boundary_subset_nbhd (hD i).opp

private theorem decode_aux {P : BlockPartition G q} {owner : W → Fin P.blocks}
    {D D' : MeetingData P} (h : MeetingHyp D owner) (h' : MeetingHyp D' owner)
    (ha : D'.a = D.a) (hb : D'.b = D.b) (hT : D'.T = D.T)
    (hB : D'.clearList.toFinset = D.clearList.toFinset)
    (hold : ∀ v ∈ D.clearList.toFinset, oldBit D'.a D'.x v = oldBit D.a D.x v)
    (hdag : D'.dagger = D.dagger) : D'.x = D.x := by
  have h1 := h'.opp
  have h0 := h.opp
  unfold MeetingData.dagger at hdag
  rw [ha, hb, hT] at h1 hdag
  refine opposite_decode h1 h0 hB (fun v hv => ?_) hdag
  have := hold v (by rw [← hB]; exact List.mem_toFinset.mpr hv)
  rwa [ha] at this

/-- Decoding the source: the destination, the tag, the moved boundary and
its old bits determine the starting colouring, hence (by `hident`) the
edge and the source lift. -/
theorem meetings_decode {P : BlockPartition G q} {owner : W → Fin P.blocks} {U E : Type*}
    (base : U → W → ℕ) (D : ι → MeetingData P) (hD : ∀ i, MeetingHyp (D i) owner)
    (hpair : ∀ i, (D i).a < q ∧ (D i).b < q) (mark : ι → Fin m)
    (treeOf : U → Fin q × Fin q × Fin m → Finset W) (src dst : ι → U) (g : ι → E)
    (_hsrc : ∀ i, base (src i) = (D i).x) (hdst : ∀ i, base (dst i) = (D i).dagger)
    (htree : ∀ i, (D i).T = treeOf (dst i) (meetingTag D hpair mark i))
    (hident : ∀ i i', dst i' = dst i → mark i' = mark i → (D i').a = (D i).a →
      (D i').b = (D i).b → (D i').x = (D i).x → g i' = g i ∧ src i' = src i)
    (i i' : ι) (hd : dst i' = dst i)
    (ht : meetingTag D hpair mark i' = meetingTag D hpair mark i)
    (hm : (D i').clearList.toFinset = (D i).clearList.toFinset)
    (ho : ∀ v ∈ (D i).clearList.toFinset, oldBit (D i').a (D i').x v = oldBit (D i).a (D i).x v) :
    g i' = g i ∧ src i' = src i := by
  simp only [meetingTag, Prod.mk.injEq, Fin.mk.injEq] at ht
  obtain ⟨ha, hb, hmk⟩ := ht
  have hT : (D i').T = (D i).T := by
    rw [htree i', htree i, hd]
    simp only [meetingTag, ha, hb, hmk]
  have hdag : (D i').dagger = (D i).dagger := by rw [← hdst i', ← hdst i, hd]
  have hx : (D i').x = (D i).x := decode_aux (hD i) (hD i') ha hb hT hm ho hdag
  exact hident i i' hd hmk ha hb hx

/-- The likelihood ratio gives `hlike` when the joint law of both ends factors
through the likelihood with a common nonnegative weight. -/
theorem like_of_ratio {U : Type*} (joint : U → ℝ) (Λ : U → ℝ) (κ : ι → ℝ) {K : ℝ}
    (_hK : 0 ≤ K) (src dst : ι → U) (hκ : ∀ i, 0 ≤ κ i)
    (hs : ∀ i, joint (src i) = κ i * Λ (src i)) (hd : ∀ i, joint (dst i) = κ i * Λ (dst i))
    (hratio : ∀ i, Λ (src i) ≤ Λ (dst i) * K) (i : ι) :
    joint (src i) ≤ K * joint (dst i) := by
  rw [hs i, hd i]
  calc κ i * Λ (src i) ≤ κ i * (Λ (dst i) * K) := mul_le_mul_of_nonneg_left (hratio i) (hκ i)
    _ = K * (κ i * Λ (dst i)) := by ring

end Terminal

section Assembly

open scoped Classical in
/-- `ofConditionalPathsBlocks` for the actual meeting routes: the paths are
`pathsOfMeetings`, i.e. the `i`-th path is the route of `D i` from `x` to
`X†` (padded to `length`), so every state is a proper colouring and every
step changes one block by `MeetingData.meeting`. The region size, the
inclusion of the moved sites and the decoding are discharged; the remaining
hypotheses are the normalisation and orientation of the lifts (`hn`, `hs`,
`hd`), the base measure (`hμ`), the exceptional set (`hbad`), the likelihood
ratio at the level of the joint law (`hlike`, see `like_of_ratio`), the draw
bound (`hdraw`), the congestion bound (`hv`) and the numeric budgets. -/
noncomputable def ofMeetings {H : Type u} {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
    {t : TerminalLaw G q f p k₀} (E : TerminalEdges t) {J : ℝ} (h : E.IncidenceBound J)
    (good : Fin E.count → Fin t.lifts → Bool)
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (hT : TreeBound G (unifList q))
    {pathCount length d A m : ℕ}
    (weight : Fin pathCount → ℝ) (hw : ∀ i, 0 ≤ weight i) (src dst : Fin pathCount → Fin t.lifts)
    (g : Fin pathCount → Fin E.count)
    (D : Fin pathCount → MeetingData P) (owner : W → Fin P.blocks) (b₀ : Fin P.blocks)
    (hD : ∀ i, MeetingHyp (D i) owner) (hN : ∀ i, (D i).routeLen ≤ length)
    (hsrc : ∀ i, (t.joint.base (src i)).val = (D i).x)
    (hdst : ∀ i, (t.joint.base (dst i)).val = (D i).dagger)
    (hpair : ∀ i, (D i).a < q ∧ (D i).b < q) (mark : Fin pathCount → Fin m)
    (treeOf : Fin t.lifts → Fin q × Fin q × Fin m → Finset W) {l : ℕ}
    (htree : ∀ i, (D i).T = treeOf (dst i) (meetingTag D hpair mark i))
    (hTl : ∀ i, (D i).T.card ≤ l)
    (hident : ∀ i i', dst i' = dst i → mark i' = mark i → (D i').a = (D i).a →
      (D i').b = (D i).b → (D i').x = (D i).x → g i' = g i ∧ src i' = src i)
    (bad : Finset ↥(Ω G (unifList q)))
    {M K F a : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (ha : 0 < a) (hq : 0 < q)
    (hn : (E.lifts h good).Normalized
      (pathsOfMeetings P t.joint f length weight hw src dst D owner b₀ hD hN hsrc hdst) g)
    (hs : ∀ i, (E.lifts h good).source (g i) (src i) ≠ 0)
    (hd : ∀ i, t.outcome (dst i) = E.finish (g i) (!(E.lifts h good).side (g i)))
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (hbad : ∀ e b u, t.outcome u = E.finish e b → good e u = false →
      t.joint.base u ∈ bad)
    (hlike : ∀ i, t.joint.joint (src i) ≤ K * t.joint.joint (dst i))
    (hdraw : ∀ i,
      ∑ i' ∈ univ.filter (fun i' => dst i' = dst i ∧ g i' = g i ∧ src i' = src i), weight i' ≤
          (2 / (a * q)) ^ ((D i).clearList.toFinset).card)
    (hv : ∀ x, ((E.lifts h good).routed
      (pathsOfMeetings P t.joint f length weight hw src dst D owner b₀ hD hN hsrc hdst) g).visits x ≤
        M * (1 / (Ω G (unifList q)).card))
    (hfirst : 2 * J ≤ F)
    (hlast : Fintype.card (Fin q × Fin q × Fin m) * (2 * (J * K)) * Real.exp (4 * l / a) ≤ F)
    (henergy : 12 * (length : ℝ) * M * (blockC.{u} * (q : ℝ) ^ 80) ≤
      ((Fintype.card W : ℝ) + 1) ^ A)
    (hloss : 6 * F + 8 * J ≤ ((Fintype.card W : ℝ) + 1) ^ A)
    (herror : 8 * (J * ∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card W : ℝ) + 1) ^ d) :
    TerminalData G q f p k₀ d A :=
  ofConditionalPathsBlocks E h good P hdeg hT
    (pathsOfMeetings P t.joint f length weight hw src dst D owner b₀ hD hN hsrc hdst) g
    (meetingTag D hpair mark)
    (meetingRegion (G := G) treeOf l) (fun i => (D i).clearList.toFinset)
    (fun i => oldBit (D i).a (D i).x) bad hM hJ hK ha hq hn hs hd hμ hbad
    (meetings_size hdeg treeOf l)
    (meetings_sub D hD hpair mark treeOf l dst htree hTl)
    (fun i i' hdd ht hm ho => meetings_decode (fun u => (t.joint.base u).val) D hD hpair mark
      treeOf src dst g hsrc hdst htree hident i i' hdd ht hm ho)
    hlike hdraw hv hfirst hlast henergy hloss herror

end Assembly

end Endpoint.External.Route
