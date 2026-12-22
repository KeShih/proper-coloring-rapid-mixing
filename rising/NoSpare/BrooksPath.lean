import ColoringFiveQuarters.Consequences

/-! # Paths between rigid terminals

A leaf can be stripped while preserving all reachability away from it.
If the terminals can be joined while avoiding each nonrigid vertex, and
rigid vertices have at most two neighbors, then the whole terminal
component is a path with rigid interior.
-/

namespace NoSpare.Brooks

variable {V : Type*} {G H : SimpleGraph V} {s t x : V}

/-- The first edge out of a leaf can be discarded, retaining a walk
in any graph containing the remaining edges of its component. -/
theorem after_leaf
    (hs : ∀ x y, G.Adj s x → G.Adj s y → x = y)
    (hx : G.Adj s x) (h : G.Reachable s t) (hts : t ≠ s)
    (he : ∀ a b, G.Reachable s a → G.Adj a b → a ≠ s → b ≠ s → H.Adj a b) :
    H.Reachable x t := by
  revert hts
  induction (SimpleGraph.reachable_iff_reflTransGen ..).mp h with
  | refl => exact fun hh => (hh rfl).elim
  | @tail a b ha hab ih =>
    intro hbs
    by_cases has : a = s
    · subst a
      rw [hs x b hx hab]
    · have hra := (SimpleGraph.reachable_iff_reflTransGen ..).mpr ha
      exact (ih hra has).trans (he a b hra hab has hbs).reachable

private theorem start_neighbor (h : G.Reachable s t) (hst : s ≠ t) :
    ∃ x, G.Adj s x := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact (hst rfl).elim
  | cons h _ => exact ⟨_, h⟩

private def trim (G : SimpleGraph V) (s : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ≠ s ∧ b ≠ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem trim_reach (hs : ∀ x y, G.Adj s x → G.Adj s y → x = y)
    (hx : G.Adj s x) (h : G.Reachable s t) (hts : t ≠ s) :
    (trim G s).Reachable x t :=
  after_leaf hs hx h hts (fun _ _ _ hab ha hb => ⟨hab, ha, hb⟩)

variable [Fintype V]

open scoped Classical

private noncomputable def support (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun v => ∃ x, G.Adj v x

private theorem trim_lt (hx : G.Adj s x) :
    (support (trim G s)).card < (support G).card := by
  apply Finset.card_lt_card
  constructor
  · intro v hv
    obtain ⟨hv, y, hy⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv, y, hy.1⟩
  · intro h
    obtain ⟨_, y, hy⟩ := Finset.mem_filter.mp (h
      (show s ∈ support G from Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩))
    exact hy.2.1 rfl

/-- Strip the first leaf, decreasing the number of nonisolated vertices.
Its successor has to be rigid because every path starts with the same
edge. The same hypotheses then hold with this successor as terminal. -/
theorem rigid_component {G : SimpleGraph V} {s t : V}
    (hs : ∀ x y, G.Adj s x → G.Adj s y → x = y)
    (ht : ∀ x y, G.Adj t x → G.Adj t y → x = y)
    (hst : s ≠ t) (h : G.Reachable s t) (R : V → Prop)
    (hdeg : ∀ v, R v → ∀ x y z, G.Adj v x → G.Adj v y → G.Adj v z →
      x ≠ y → z = x ∨ z = y)
    (hr : ∀ v, ¬ R v → v ≠ s → v ≠ t →
      ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x, ¬ H.Adj v x) ∧ H.Reachable s t) :
    ∀ v, G.Reachable s v → v ≠ s → v ≠ t → R v ∧
      ∃ x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y := by
  obtain ⟨x, hx⟩ := start_neighbor h hst
  have ht' := trim_reach hs hx h hst.symm
  intro v hv hvs hvt
  have hv' := trim_reach hs hx hv hvs
  by_cases hxt : x = t
  · subst x
    obtain ⟨a, ha⟩ := start_neighbor hv' hvt.symm
    exact (ha.2.2 (ht a s ha.1 hx.symm)).elim
  have hxs : R x := by
    by_contra hn
    obtain ⟨H, hle, hzero, hreach⟩ := hr x hn hx.ne' hxt
    obtain ⟨a, ha⟩ := start_neighbor hreach hst
    obtain rfl := hs a x (hle ha) hx
    exact hzero s ha.symm
  by_cases hvx : v = x
  · subst v
    obtain ⟨y, hy⟩ := start_neighbor ht' hxt
    exact ⟨hxs, s, y, hx.symm, hy.1, Ne.symm hy.2.2⟩
  have hxs' : ∀ a b, (trim G s).Adj x a → (trim G s).Adj x b → a = b := by
    intro a b ha hb
    exact ((hdeg x hxs s a b hx.symm ha.1 hb.1 (Ne.symm ha.2.2)).resolve_left hb.2.2).symm
  have hdeg' : ∀ w, R w → ∀ a b c, (trim G s).Adj w a → (trim G s).Adj w b →
      (trim G s).Adj w c → a ≠ b → c = a ∨ c = b :=
    fun w hw a b c ha hb hc => hdeg w hw a b c ha.1 hb.1 hc.1
  have hr' : ∀ w, ¬ R w → w ≠ x → w ≠ t →
      ∃ H : SimpleGraph V, H ≤ trim G s ∧ (∀ a, ¬ H.Adj w a) ∧ H.Reachable x t := by
    intro w hw _ hwt
    by_cases hws : w = s
    · exact ⟨trim G s, le_rfl, fun _ ha => ha.2.1 hws, ht'⟩
    obtain ⟨H, hle, hzero, hreach⟩ := hr w hw hws hwt
    refine ⟨trim H s, fun a b hab => ⟨hle hab.1, hab.2⟩, fun a ha => hzero a ha.1, ?_⟩
    obtain ⟨a, ha⟩ := start_neighbor hreach hst
    rw [← hs a x (hle ha) hx]
    exact trim_reach (fun c d hc hd => hs c d (hle hc) (hle hd)) ha hreach hst.symm
  obtain ⟨hRv, a, b, ha, hb, hab⟩ := rigid_component hxs'
    (fun a b ha hb => ht a b ha.1 hb.1) hxt ht' R hdeg' hr' v hv' hvx hvt
  exact ⟨hRv, a, b, ha.1, hb.1, hab⟩
termination_by (support G).card
decreasing_by exact trim_lt hx

end NoSpare.Brooks
