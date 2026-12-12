import Endpoint.DoubleDelete

/-! # Connectivity under contraction of connected fibers -/

open Finset

namespace Endpoint.Multi

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma connected_iff_closed (G : SimpleGraph V) (d : Finset V) :
    (G.induce (↑d : Set V)).Connected ↔ d.Nonempty ∧
      ∀ P : V → Prop, (∀ i ∈ d, ∀ j ∈ d, G.Adj i j → P i → P j) →
        ∀ i ∈ d, ∀ j ∈ d, P i → P j := by
  constructor
  · intro hc
    obtain ⟨u⟩ := hc.nonempty
    refine ⟨⟨u.val, u.property⟩, ?_⟩
    intro P hP i hi j hj h
    have hr := (SimpleGraph.reachable_iff_reflTransGen ..).mp
      (hc.preconnected ⟨i, hi⟩ ⟨j, hj⟩)
    suffices ∀ z : ↥(↑d : Set V), Relation.ReflTransGen (G.induce (↑d : Set V)).Adj
        ⟨i, hi⟩ z → P z.val from this ⟨j, hj⟩ hr
    intro z hz
    induction hz with
    | refl => exact h
    | @tail a b _ hab ih => exact hP a.val a.property b.val b.property hab ih
  · rintro ⟨⟨i, hi⟩, h⟩
    let G' := G.induce (↑d : Set V)
    let u : ↥(↑d : Set V) := ⟨i, hi⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨u, fun z => ?_⟩
    let P := fun a => ∃ ha : a ∈ d, G'.Reachable u ⟨a, ha⟩
    have hp : ∀ a ∈ d, ∀ b ∈ d, G.Adj a b → P a → P b := by
      rintro a _ b hb hab ⟨ha, hr⟩
      exact ⟨hb, hr.trans (show G'.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable⟩
    exact (h P hp i hi z.val z.property ⟨hi, SimpleGraph.Reachable.rfl⟩).choose_spec

/-- A quotient preserves connectivity on the preimage of every vertex set
when edges project or collapse, quotient edges lift, and fibers are connected.
Fiber connectivity is stated as propagation of adjacency-closed predicates. -/
theorem connected_preimage_iff (π : V → W) (hs : Function.Surjective π)
    (hmap : ∀ i j, G.Adj i j → π i = π j ∨ H.Adj (π i) (π j))
    (hlift : ∀ u w, H.Adj u w → ∃ i j, π i = u ∧ π j = w ∧ G.Adj i j)
    (hf : ∀ u (P : V → Prop),
      (∀ i j, π i = u → π j = u → G.Adj i j → P i → P j) →
      ∀ i j, π i = u → π j = u → P i → P j)
    (d : Finset V) (e : Finset W) (hd : ∀ i, i ∈ d ↔ π i ∈ e) :
    (G.induce (↑d : Set V)).Connected ↔ (H.induce (↑e : Set W)).Connected := by
  rw [connected_iff_closed, connected_iff_closed]
  constructor
  · rintro ⟨⟨i, hi⟩, hc⟩
    refine ⟨⟨π i, (hd i).mp hi⟩, ?_⟩
    intro P hP u hu w hw h
    obtain ⟨a, rfl⟩ := hs u
    obtain ⟨b, rfl⟩ := hs w
    refine hc (fun j => P (π j)) ?_ a ((hd a).mpr hu) b ((hd b).mpr hw) h
    intro j hj k hk hjk hp
    rcases hmap j k hjk with he | ha
    · exact he ▸ hp
    · exact hP _ ((hd j).mp hj) _ ((hd k).mp hk) ha hp
  · rintro ⟨⟨u, hu⟩, hc⟩
    obtain ⟨i, rfl⟩ := hs u
    refine ⟨⟨i, (hd i).mpr hu⟩, ?_⟩
    intro P hP a ha b hb h
    let Q := fun u => ∀ j, π j = u → P j
    have same (j : V) (hj : j ∈ d) (hp : P j) : Q (π j) := by
      intro k hk
      refine hf (π j) P ?_ j k rfl hk hp
      intro m n hm hn hmn
      exact hP m ((hd m).mpr (hm.symm ▸ (hd j).mp hj))
        n ((hd n).mpr (hn.symm ▸ (hd j).mp hj)) hmn
    refine hc Q ?_ (π a) ((hd a).mp ha) (π b) ((hd b).mp hb) (same a ha h) b rfl
    intro j hj k hk hjk hq
    obtain ⟨m, n, rfl, rfl, hmn⟩ := hlift j k hjk
    exact same n ((hd n).mpr hk)
      (hP _ ((hd m).mpr hj) _ ((hd n).mpr hk) hmn (hq m rfl))

end Endpoint.Multi
