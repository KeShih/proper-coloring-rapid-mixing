import NoSpare.BrooksRigid

/-! # One preliminary swap makes a short repair available

Take nonadjacent terminals `s₁, s₂` (no `K_{q+1}`), a third color, and the
neighbor `u` of `s₁` on the `12` path. Swap the `13` path. If the result
were rigid again, `u` would lie on the new `12` and `23` paths through the
common terminal `s₂`, contradicting `rigid_meet`.
-/

open Finset ColoringFiveQuarters

namespace NoSpare.Brooks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {x : V → ℕ} {v : V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem kempe_comm (σ : V → ℕ) (a b : ℕ) :
    kempeGraph G σ a b = kempeGraph G σ b a := by
  ext u w
  simp only [kempeGraph]
  tauto

/-- A rigid configuration becomes nonrigid after one suitable swap. -/
theorem swap_breaks_rigid (hq : 3 ≤ q) (hΔ : ∀ i, G.degree i ≤ q)
    (hcl : G.CliqueFree (q + 1)) (hx : x ∈ Ω G (ordFull q)) (hv : x v = blank q v)
    (hR : Rigid G q v x) :
    ∃ s c, G.Adj v s ∧ x s < q ∧ c < q ∧ ¬ Rigid G q v (kempeFlip G x s c) := by
  have hp := ((mem_Ω_iff ..).mp hx).2
  obtain ⟨s₁, s₂, h₁, h₂, h12, hn12⟩ := no_clique_pair hcl hR.allColors
  have hq₁ := hR.publicColor s₁ h₁
  have hc12 : x s₁ ≠ x s₂ := fun e => h12 (hR.inj s₁ s₂ h₁ h₂ e)
  obtain ⟨c₃, hc₃, hc31, hc32⟩ : ∃ c < q, c ≠ x s₁ ∧ c ≠ x s₂ := by
    by_contra hn
    push Not at hn
    have e0 := hn 0 (by omega)
    have e1 := hn 1 (by omega)
    have e2 := hn 2 (by omega)
    omega
  obtain ⟨s₃, h₃, hx₃⟩ := hR.allColors c₃ hc₃
  subst hx₃
  have hq₃ := hR.publicColor s₃ h₃
  have hc13 : x s₁ ≠ x s₃ := Ne.symm hc31
  have hc23 : x s₂ ≠ x s₃ := Ne.symm hc32
  have hj12 := hR.joined s₁ s₂ h₁ h₂
  obtain ⟨u, hu⟩ : ∃ u, (kempeGraph G x (x s₁) (x s₂)).Adj s₁ u := by
    obtain ⟨p⟩ := hj12
    cases p with
    | nil => exact (h12 rfl).elim
    | cons h _ => exact ⟨_, h⟩
  have hxu : x u = x s₂ := hu.2.2.resolve_left (fun e => hp s₁ u hu.1 e.symm)
  have hus₂ : u ≠ s₂ := fun e => hn12 (e ▸ hu.1)
  refine ⟨s₁, x s₃, h₁, hq₁, hq₃, fun hR' => hus₂ ?_⟩
  obtain ⟨hx'Ω, hb'⟩ := flip_ok hx hq₁ hq₃
  have hv' : kempeFlip G x s₁ (x s₃) v = blank q v :=
    mem_blanks.mp (hb' ▸ mem_blanks.mpr hv)
  have hout : ∀ a, a ∉ kempeCluster G x s₁ (x s₃) → kempeFlip G x s₁ (x s₃) a = x a :=
    fun a ha => by rw [kempeFlip, if_neg ha]
  have hout' : ∀ a, x a ≠ x s₁ → x a ≠ x s₃ → kempeFlip G x s₁ (x s₃) a = x a :=
    fun a h1 h3 => hout a (fun hm => (kempeCluster_color G x s₁ (x s₃) hm).elim h1 h3)
  have hx's₁ : kempeFlip G x s₁ (x s₃) s₁ = x s₃ := kempeFlip_self ..
  have hx's₃ : kempeFlip G x s₁ (x s₃) s₃ = x s₁ := by
    have hm : s₃ ∈ kempeCluster G x s₁ (x s₃) :=
      (mem_kempeCluster_iff ..).mpr (hR.joined s₁ s₃ h₁ h₃)
    rw [kempeFlip, if_pos hm, if_neg hc31]
  have hx's₂ : kempeFlip G x s₁ (x s₃) s₂ = x s₂ := hout' s₂ (Ne.symm hc12) hc23
  have hx'u : kempeFlip G x s₁ (x s₃) u = x s₂ :=
    (hout' u (hxu ▸ Ne.symm hc12) (hxu ▸ hc23)).trans hxu
  -- The old `12` path from `u` to `s₂` avoids the `13` cluster.
  have hA : (kempeGraph G (kempeFlip G x s₁ (x s₃)) (x s₁) (x s₂)).Reachable u s₂ := by
    refine after_leaf (G := kempeGraph G x (x s₁) (x s₂)) (s := s₁) ?_ hu hj12
      (Ne.symm h12) ?_
    · intro a b ha hb
      have ha' : x a = x s₂ := ha.2.2.resolve_left (fun e => hp s₁ a ha.1 e.symm)
      have hb' : x b = x s₂ := hb.2.2.resolve_left (fun e => hp s₁ b hb.1 e.symm)
      exact hR.leaf s₁ h₁ a b ha.1 hb.1 (ha'.trans hb'.symm)
    · intro a b ha hab has hbs
      have hnot : ∀ c, (kempeGraph G x (x s₁) (x s₂)).Reachable s₁ c → c ≠ s₁ →
          kempeFlip G x s₁ (x s₃) c = x c := fun c hc hcs => hout c (fun hm =>
        hcs (rigid_meet hΔ hx hv hR h₁ h₂ h₃ hc12 hc13 hc23 hc
          ((mem_kempeCluster_iff ..).mp hm)))
      refine ⟨hab.1, ?_, ?_⟩
      · rw [hnot a ha has]
        exact hab.2.1
      · rw [hnot b (ha.trans hab.reachable) hbs]
        exact hab.2.2
  -- `u` is joined to `s₂` through `s₁`, which now has color `x s₃`.
  have hB : (kempeGraph G (kempeFlip G x s₁ (x s₃)) (x s₂) (x s₃)).Reachable s₂ u := by
    have hj := hR'.joined s₂ s₁ h₂ h₁
    rw [hx's₂, hx's₁] at hj
    exact hj.trans (SimpleGraph.Adj.reachable ⟨hu.1, Or.inr hx's₁, Or.inl hx'u⟩)
  refine rigid_meet (s := s₂) (t := s₃) (r := s₁) hΔ hx'Ω hv' hR' h₂ h₃ h₁
    ?_ ?_ ?_ ?_ ?_
  · rw [hx's₂, hx's₃]
    exact Ne.symm hc12
  · rw [hx's₂, hx's₁]
    exact hc23
  · rw [hx's₃, hx's₁]
    exact hc13
  · rw [hx's₂, hx's₃, kempe_comm]
    exact hA.symm
  · rw [hx's₂, hx's₁]
    exact hB

/-- An optional swap followed by a short repair frees a color at the blank. -/
theorem exists_short (hq : 3 ≤ q) (hΔ : ∀ i, G.degree i ≤ q)
    (hcl : G.CliqueFree (q + 1)) (hx : x ∈ Ω G (ordFull q)) (hv : x v = blank q v) :
    ∃ x₁, Swap G q x x₁ ∧ x₁ ∈ Ω G (ordFull q) ∧ blanks q x₁ = blanks q x ∧
      Short G q v x₁ := by
  by_cases hs : Short G q v x
  · exact ⟨x, Or.inl rfl, hx, rfl, hs⟩
  obtain ⟨s, c, -, hsq, hc, hn⟩ :=
    swap_breaks_rigid hq hΔ hcl hx hv (rigid_of_not_short hΔ hx hv hs)
  obtain ⟨h1, h2⟩ := flip_ok hx hsq hc
  refine ⟨_, Or.inr ⟨s, c, hsq, hc, rfl⟩, h1, h2, ?_⟩
  by_contra hn'
  exact hn (rigid_of_not_short hΔ h1 (mem_blanks.mp (h2 ▸ mem_blanks.mpr hv)) hn')

end NoSpare.Brooks
