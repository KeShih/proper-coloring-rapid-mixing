import Endpoint.TerminalDecodePair

/-! # Reconstructing an oriented edge from the target and one marked site -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Routing
open scoped Classical
noncomputable section

namespace Endpoint.TerminalForest.Model

universe u

variable {V H : Type u} [Fintype V] [DecidableEq V] [Fintype H]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {f : (V → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} (M : Model t)

local notation "X" => (V → Fin q)
local notation "Y" => (H × Fin t.pins)

theorem edge_ext {e e' : Fin M.edges.count} (hz : M.edges.history e = M.edges.history e')
    (h₀ : M.endpoint e false = M.endpoint e' false)
    (h₁ : M.endpoint e true = M.endpoint e' true) : e = e' := by
  have hp : M.pair e = M.pair e' := by
    simpa only [endpoint, TerminalEdges.finish, edges, Bool.false_eq_true, if_false, if_true,
      Equiv.symm_apply_apply, Prod.mk.eta] using congrArg₂ Prod.mk h₀ h₁
  let code := fun i : M.Index => (i.1, i.2.val)
  have hi : Function.Injective code := by
    rintro ⟨z,x⟩ ⟨w,y⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    rw [show x = y from Subtype.ext he]
  exact M.index.injective (hi (Prod.ext hz hp))

def mark (e : Fin M.edges.count) (s : Bool) : Fin (Fintype.card (V × Bool)) :=
  Fintype.equivFin (V × Bool) (M.site e s, s)

theorem edge_decode {e e' : Fin M.edges.count} {s s' : Bool}
    (hd : M.edges.finish e (!s) = M.edges.finish e' (!s'))
    (hm : M.mark e s = M.mark e' s')
    (ha : M.first e s = M.first e' s') : e = e' ∧ s = s' := by
  obtain ⟨hi, rfl⟩ := Prod.mk.inj ((Fintype.equivFin (V × Bool)).injective hm)
  have hz : M.edges.history e = M.edges.history e' := congrArg Prod.fst hd
  have hy : M.endpoint e (!s) = M.endpoint e' (!s) :=
    congrArg M.encode.symm (congrArg Prod.snd hd)
  have h1 := (M.endpoint_flip e s).symm
  have h2 := (M.endpoint_flip e' s).symm
  have hmem := M.endpoint_mem e' s
  rw [← hz, ← hy] at h2
  rw [← hz] at hmem
  have hne : M.endpoint e (!s) (M.site e s) ≠ M.endpoint e s (M.site e s) :=
    (M.first_ne_second e s).symm
  have hxy : M.endpoint e s = M.endpoint e' s := by
    unfold first at ha
    rw [← hi] at ha
    exact treeFlip_unique (σ := M.endpoint e (!s))
      (by simpa only [pinned, mem_filter, mem_univ, not_true_eq_false, IsEmpty.forall_iff,
        implies_true, and_true] using M.endpoint_mem e (!s))
      (by simpa only [pinned, mem_filter, mem_univ, not_true_eq_false, IsEmpty.forall_iff,
        implies_true, and_true] using M.endpoint_mem e s)
      (by simpa only [pinned, mem_filter, mem_univ, not_true_eq_false, IsEmpty.forall_iff,
        implies_true, and_true] using hmem)
      h1 h2 (mem_univ _) hne ha
  refine ⟨?_, rfl⟩
  cases s
  · exact M.edge_ext hz hxy hy
  · exact M.edge_ext hz hy hxy

/-- Invalid tags return the empty tree. Valid ones recover the unique
inversion, hence the changed set. -/
def treeOf (u : Fin t.lifts) (tag : Fin q × Fin q × Fin (Fintype.card (V × Bool))) :
    Finset V :=
  if h : ∃ r : Fin M.edges.count × Bool,
      M.edges.finish r.1 (!r.2) = t.outcome u ∧ M.mark r.1 r.2 = tag.2.2 ∧
      M.first r.1 r.2 = tag.1 then
    M.tree h.choose.1 h.choose.2
  else ∅

theorem treeOf_eq {e : Fin M.edges.count} {s : Bool} {u : Fin t.lifts}
    (tag : Fin q × Fin q × Fin (Fintype.card (V × Bool)))
    (hd : t.outcome u = M.edges.finish e (!s)) (hm : M.mark e s = tag.2.2)
    (ha : M.first e s = tag.1) :
    M.tree e s = M.treeOf u tag := by
  unfold treeOf
  split
  · rename_i he
    obtain ⟨hd',hm',ha'⟩ := he.choose_spec
    obtain ⟨h₁,h₂⟩ := M.edge_decode (hd.symm.trans hd'.symm)
      (hm.trans hm'.symm) (ha.trans ha'.symm)
    exact congrArg₂ M.tree h₁ h₂
  · rename_i hn
    exact (hn ⟨(e,s),hd.symm,hm,ha⟩).elim

end Endpoint.TerminalForest.Model
