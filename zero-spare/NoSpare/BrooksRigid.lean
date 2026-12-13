import NoSpare.BrooksDefs
import NoSpare.BrooksDegree
import NoSpare.BrooksOps
import NoSpare.BrooksPath

/-! # Without a short repair the neighborhood of the blank is rigid

Each field of `Rigid` is the failure of one short repair: a free color, a
recolorable terminal, a swap separating two terminals, or a recoloring of
a vertex between two terminals followed by such a swap.
-/

open Finset ColoringFiveQuarters

namespace NoSpare.Brooks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {x : V → ℕ} {v : V}

private theorem not_blank_of_lt {i : V} (h : x i < q) : i ∉ blanks q x := by
  rw [mem_blanks]
  exact ne_of_lt (h.trans_le (blank_ge q i))

theorem rigid_of_not_short (hΔ : ∀ i, G.degree i ≤ q) (hx : x ∈ Ω G (ordFull q))
    (hv : x v = blank q v) (h : ¬ Short G q v x) : Rigid G q v x := by
  have hall : ∀ a < q, ∃ i, G.Adj v i ∧ x i = a := by
    intro a ha
    by_contra hn
    push Not at hn
    exact h ⟨x, x, Or.inl rfl, Or.inl rfl, hx, rfl, a, ha, hn⟩
  obtain ⟨hpub, hinj⟩ := full_neighbors (hΔ v) hall
  have hsat : ∀ s, G.Adj v s → ∀ c < q, c ≠ x s → ∃ u, G.Adj s u ∧ x u = c := by
    intro s hs c hc hcs
    by_contra hn
    push Not at hn
    obtain ⟨hy, hby⟩ := change_ok hx hc hn
    apply h
    refine ⟨Function.update x s c, Function.update x s c,
      Or.inr ⟨s, c, hpub s hs, hc, rfl⟩, Or.inl rfl, hy, ?_, x s, hpub s hs, ?_⟩
    · rw [hby]
      exact Finset.erase_eq_of_notMem (not_blank_of_lt (hpub s hs))
    · intro i hi
      by_cases his : i = s
      · subst his
        rw [Function.update_self]
        exact hcs
      · rw [Function.update_of_ne his]
        exact fun e => his (hinj i s hi hs e)
  have hleaf : ∀ s, G.Adj v s → ∀ i j, G.Adj s i → G.Adj s j → x i = x j → i = j :=
    fun s hs => unique_neighbor (hΔ s) (hpub s hs) (hsat s hs) hs.symm (hv ▸ blank_ge q v)
  have hjoin : ∀ s t, G.Adj v s → G.Adj v t →
      (kempeGraph G x (x s) (x t)).Reachable s t := by
    intro s t hs ht
    by_contra hn
    have hf := no_pair_reach hx (hpub s hs) (hpub t ht) rfl hs ht hinj hn
    obtain ⟨hz, hbz⟩ := flip_ok hx (hpub s hs) (hpub t ht)
    exact h ⟨x, _, Or.inl rfl, Or.inr ⟨s, x t, hpub s hs, hpub t ht, rfl⟩, hz, hbz,
      x s, hpub s hs, hf⟩
  refine ⟨hpub, hinj, hall, hsat, hleaf, hjoin, ?_⟩
  intro s t w hs ht hst hws hwt hwq c hc hcs hct hf
  by_cases hwp : x w = x s ∨ x w = x t
  · have hvw : ¬ G.Adj v w := fun hvw =>
      hwp.elim (fun e => hws (hinj w s hvw hs e)) (fun e => hwt (hinj w t hvw ht e))
    obtain ⟨hy, hby⟩ := change_ok hx hc hf
    have hys : Function.update x w c s = x s := Function.update_of_ne (Ne.symm hws) _ _
    have hyt : Function.update x w c t = x t := Function.update_of_ne (Ne.symm hwt) _ _
    by_cases hr : (kempeGraph G (Function.update x w c) (x s) (x t)).Reachable s t
    · refine ⟨kempeGraph G (Function.update x w c) (x s) (x t), ?_, ?_, hr⟩
      · intro a b hab
        obtain ⟨hab, ha, hb⟩ := hab
        have haw : a ≠ w := by
          rintro rfl
          rw [Function.update_self] at ha
          exact ha.elim hcs hct
        have hbw : b ≠ w := by
          rintro rfl
          rw [Function.update_self] at hb
          exact hb.elim hcs hct
        rw [Function.update_of_ne haw] at ha
        rw [Function.update_of_ne hbw] at hb
        exact ⟨hab, ha, hb⟩
      · rintro u ⟨_, hw', _⟩
        rw [Function.update_self] at hw'
        exact hw'.elim hcs hct
    · have hinjy : ∀ i j, G.Adj v i → G.Adj v j →
          Function.update x w c i = Function.update x w c j → i = j := by
        intro i j hi hj e
        rw [Function.update_of_ne (fun e' => hvw (by rw [← e']; exact hi)),
          Function.update_of_ne (fun e' => hvw (by rw [← e']; exact hj))] at e
        exact hinj i j hi hj e
      have hsq : Function.update x w c s < q := hys ▸ hpub s hs
      rw [← hys] at hr
      have hf' := no_pair_reach hy hsq (hpub t ht) hyt hs ht hinjy hr
      obtain ⟨hz, hbz⟩ := flip_ok hy hsq (hpub t ht)
      exact (h ⟨Function.update x w c, _, Or.inr ⟨w, c, hwq, hc, rfl⟩,
        Or.inr ⟨s, x t, hsq, hpub t ht, rfl⟩, hz,
        hbz.trans (hby.trans (Finset.erase_eq_of_notMem (not_blank_of_lt hwq))),
        _, hsq, hf'⟩).elim
  · refine ⟨kempeGraph G x (x s) (x t), le_rfl, ?_, hjoin s t hs ht⟩
    rintro u ⟨_, hw', _⟩
    exact hwp hw'

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem kempe_symm (σ : V → ℕ) (a b : ℕ) :
    kempeGraph G σ a b = kempeGraph G σ b a := by
  ext u w
  simp only [kempeGraph]
  tauto

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Vertices reachable in a Kempe graph from a vertex in the pair keep a pair color. -/
private theorem kempe_reach_color {σ : V → ℕ} {a b : ℕ} {s w : V}
    (hs : σ s = a ∨ σ s = b) (h : (kempeGraph G σ a b).Reachable s w) :
    σ w = a ∨ σ w = b := by
  obtain ⟨p⟩ := h
  have hwalk : ∀ {u w : V}, (kempeGraph G σ a b).Walk u w →
      (σ u = a ∨ σ u = b) → (σ w = a ∨ σ w = b) := by
    intro u w p
    induction p with
    | nil => exact id
    | cons hxy _ ih => exact fun _ => ih hxy.2.2
  exact hwalk p hs

/-- A rigid terminal is a leaf of each of its Kempe graphs. -/
private theorem kempe_leaf (hx : x ∈ Ω G (ordFull q)) (hR : Rigid G q v x) {s : V}
    (hs : G.Adj v s) (b : ℕ) : ∀ a c, (kempeGraph G x (x s) b).Adj s a →
      (kempeGraph G x (x s) b).Adj s c → a = c := by
  intro a c ha hc
  have hp := ((mem_Ω_iff ..).mp hx).2
  have ha' : x a = b := ha.2.2.resolve_left (fun e => hp s a ha.1 e.symm)
  have hc' : x c = b := hc.2.2.resolve_left (fun e => hp s c hc.1 e.symm)
  exact hR.leaf s hs a c ha.1 hc.1 (ha'.trans hc'.symm)

/-- A vertex saturated by the colors off a pair has at most two neighbors in
the pair's Kempe graph. -/
private theorem kempe_deg {w : V} (hd : G.degree w ≤ q) (hx : x ∈ Ω G (ordFull q))
    {α β : ℕ} (hα : α < q) (hβ : β < q) (hαβ : α ≠ β)
    (h : ∀ c < q, c ≠ α → c ≠ β → ∃ u, G.Adj w u ∧ x u = c) :
    ∀ a b c, (kempeGraph G x α β).Adj w a → (kempeGraph G x α β).Adj w b →
      (kempeGraph G x α β).Adj w c → a ≠ b → c = a ∨ c = b := by
  intro a b c ha hb hc hab
  have hp := ((mem_Ω_iff ..).mp hx).2
  have key : ∀ {γ δ : ℕ}, γ < q → δ < q → γ ≠ δ →
      (∀ c < q, c ≠ γ → c ≠ δ → ∃ u, G.Adj w u ∧ x u = c) →
      x a = δ → x b = δ → x c = δ → c = a ∨ c = b := by
    intro γ δ hγ hδ hγδ h' ha' hb' hc'
    rcases rigid_bound hd hγ hδ hγδ h' ha.1 hb.1 hab ha' hb' c a hc.1 ha.1
        (hc'.trans ha'.symm) with e | ⟨e, _⟩ | ⟨e, _⟩
    · exact .inl e
    · exact .inl e
    · exact .inr e
  rcases ha.2.1 with hw | hw
  · exact key hα hβ hαβ h
      (ha.2.2.resolve_left (fun e => hp w a ha.1 (hw.trans e.symm)))
      (hb.2.2.resolve_left (fun e => hp w b hb.1 (hw.trans e.symm)))
      (hc.2.2.resolve_left (fun e => hp w c hc.1 (hw.trans e.symm)))
  · exact key hβ hα hαβ.symm (fun c hc h1 h2 => h c hc h2 h1)
      (ha.2.2.resolve_right (fun e => hp w a ha.1 (hw.trans e.symm)))
      (hb.2.2.resolve_right (fun e => hp w b hb.1 (hw.trans e.symm)))
      (hc.2.2.resolve_right (fun e => hp w c hc.1 (hw.trans e.symm)))

/-- Interior vertices of a terminal component are saturated by the other
colors and have two neighbors in the component, which is therefore a path. -/
theorem rigid_interior (hΔ : ∀ i, G.degree i ≤ q) (hx : x ∈ Ω G (ordFull q))
    (hv : x v = blank q v) (hR : Rigid G q v x) {s t w : V} (hs : G.Adj v s)
    (ht : G.Adj v t) (hst : s ≠ t) (hw : (kempeGraph G x (x s) (x t)).Reachable s w)
    (hws : w ≠ s) (hwt : w ≠ t) :
    (∀ c < q, c ≠ x s → c ≠ x t → ∃ u, G.Adj w u ∧ x u = c) ∧
      ∃ y z, (kempeGraph G x (x s) (x t)).Adj w y ∧
        (kempeGraph G x (x s) (x t)).Adj w z ∧ y ≠ z := by
  have hsq := hR.publicColor s hs
  have htq := hR.publicColor t ht
  have hxst : x s ≠ x t := fun e => hst (hR.inj s t hs ht e)
  have hreach := hR.joined s t hs ht
  have htl : ∀ a c, (kempeGraph G x (x s) (x t)).Adj t a →
      (kempeGraph G x (x s) (x t)).Adj t c → a = c := by
    rw [kempe_symm]
    exact kempe_leaf hx hR ht (x s)
  refine rigid_component (kempe_leaf hx hR hs (x t)) htl hst hreach
    (fun w => ∀ c < q, c ≠ x s → c ≠ x t → ∃ u, G.Adj w u ∧ x u = c)
    (fun w hw => kempe_deg (hΔ w) hx hsq htq hxst hw) ?_ w hw hws hwt
  intro w hw hws hwt
  obtain ⟨c, hc, hcs, hct, hf⟩ :
      ∃ c < q, c ≠ x s ∧ c ≠ x t ∧ ∀ u, G.Adj w u → x u ≠ c := by
    by_contra hn
    push Not at hn
    exact hw hn
  by_cases hwq : x w < q
  · exact hR.avoid s t w hs ht hst hws hwt hwq c hc hcs hct hf
  · refine ⟨_, le_rfl, ?_, hreach⟩
    rintro u ⟨_, h', _⟩
    rcases h' with e | e <;> omega

/-- Two terminal paths sharing a terminal meet only there. -/
theorem rigid_meet (hΔ : ∀ i, G.degree i ≤ q) (hx : x ∈ Ω G (ordFull q))
    (hv : x v = blank q v) (hR : Rigid G q v x) {s t r w : V} (hs : G.Adj v s)
    (ht : G.Adj v t) (hr : G.Adj v r) (hst : x s ≠ x t) (hsr : x s ≠ x r) (htr : x t ≠ x r)
    (h₁ : (kempeGraph G x (x s) (x t)).Reachable s w)
    (h₂ : (kempeGraph G x (x s) (x r)).Reachable s w) : w = s := by
  by_contra hws
  have hp := ((mem_Ω_iff ..).mp hx).2
  have hxw : x w = x s := by
    rcases kempe_reach_color (Or.inl rfl) h₁ with e | e
    · exact e
    rcases kempe_reach_color (Or.inl rfl) h₂ with e' | e'
    · exact e'
    exact (htr (e.symm.trans e')).elim
  have hwt : w ≠ t := fun e => hst (hxw.symm.trans (congrArg x e))
  have hwr : w ≠ r := fun e => hsr (hxw.symm.trans (congrArg x e))
  have hst' : s ≠ t := fun e => hst (congrArg x e)
  have hsr' : s ≠ r := fun e => hsr (congrArg x e)
  obtain ⟨-, y, z, hy, hz, hyz⟩ := rigid_interior hΔ hx hv hR hs ht hst' h₁ hws hwt
  obtain ⟨hsat, y', z', hy', hz', hyz'⟩ := rigid_interior hΔ hx hv hR hs hr hsr' h₂ hws hwr
  have col : ∀ {b u : V}, (kempeGraph G x (x s) (x b)).Adj w u → x u = x b :=
    fun {_ u} hu => hu.2.2.resolve_left (fun e => hp w u hu.1 (hxw.trans e.symm))
  rcases rigid_bound (hΔ w) (hR.publicColor s hs) (hR.publicColor r hr) hsr hsat hy'.1 hz'.1
      hyz' (col hy') (col hz') y z hy.1 hz.1 ((col hy).trans (col hz).symm)
    with e | ⟨e, _⟩ | ⟨e, _⟩
  · exact hyz e
  · exact htr ((col hy).symm.trans ((congrArg x e).trans (col hy')))
  · exact htr ((col hy).symm.trans ((congrArg x e).trans (col hz')))

end NoSpare.Brooks
