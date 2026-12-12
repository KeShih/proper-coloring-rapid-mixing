import Endpoint.External.RouteConcrete

/-! # Uniform bounds on the lengths and ordered colours of the routes -/

open Finset ColoringFiveQuarters Endpoint.Routing
open scoped Classical

namespace Endpoint.External.RouteModel

universe u

variable {W : Type u} [Fintype W] [LinearOrder W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} {P : BlockPartition G q}

namespace Setup

/-- One representative from each discovered island, together with any collection
of the singleton sites, occupies at most the vertex set. -/
theorem Valid.sites_le {S : Setup P} (h : S.Valid) (U : Finset W)
    (hU : U ⊆ S.bList.toFinset ∪ S.sList.toFinset ∪ S.hset) :
    U.card + S.m ≤ Fintype.card W := by
  have hne (i : Fin S.m) : (S.Y i).Nonempty := by
    unfold Y
    rcases P.shape (S.isl i) with ⟨v,hv⟩ | hd
    · rw [hv]
      exact singleton_nonempty _
    · apply card_pos.mp
      have := h.aq
      have := hd.1
      omega
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    exact disjoint_left.mp (P.disjoint _ _ (h.isl_inj.ne hne')) (hf i) (hij.symm ▸ hf j)
  have hd : Disjoint U (univ.image f) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw'
    exact disjoint_left.mp (h.island_off i) (hf i) (hU hw)
  have hb := card_le_univ (U ∪ univ.image f)
  rwa [card_union_of_disjoint hd, card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hb

/-- The boundary and singleton stages are disjoint, and no donor island
appears twice. Two applications of the site count suffice. -/
theorem Valid.length_le {S : Setup P} (h : S.Valid) :
    S.bList.length + 2 * (S.sList.length + S.m + S.hset.card + S.m') ≤ 4 * Fintype.card W := by
  have h₁ := h.sites_le (S.bList.toFinset ∪ S.sList.toFinset) subset_union_left
  rw [card_union_of_disjoint h.bs, List.toFinset_card_of_nodup h.bnodup,
    List.toFinset_card_of_nodup h.snodup] at h₁
  have h₂ := h.sites_le S.hset subset_union_right
  have h₃ := Fintype.card_le_of_injective S.don h.don_inj
  rw [Fintype.card_fin,Fintype.card_fin] at h₃
  omega

end Setup

/-- A common length budget with a graph-independent exponent. -/
theorem route_length_pow (n R : ℕ) (hR : 2 ≤ R) :
    ((4 * n : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ R := by
  refine le_trans ?_ (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) hR)
  push_cast
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

namespace RouteFamily

variable {H : Type u} {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} {E : TerminalEdges t} {J : ℝ}
  {h : E.IncidenceBound J} {good : Fin E.count → Fin t.lifts → Bool} (F : RouteFamily E h good P)

theorem length_bound (e : Fin E.count) (u : Fin t.lifts)
    (hu : (E.lifts h good).source e u ≠ 0) :
    (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
      (F.setup e u).hset.card + (F.setup e u).m') ≤ 4 * Fintype.card W :=
  (F.valid e u hu).length_le

theorem ordered_pair (i : Fin F.count) : (F.meet i).a < q ∧ (F.meet i).b < q :=
  let hv := F.valid _ _ (F.active i).1
  ⟨hv.aq, hv.bq⟩

end RouteFamily

end Endpoint.External.RouteModel
