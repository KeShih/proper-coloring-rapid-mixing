import Potts.Counting.RepairStep

/-! # The uniform weighted repair bound (outer 01 §2; COUNT.md §3, second paragraph)

Setting (the remainder after the tiny-edge decomposition): every tiny component
has a loose site (`hloose`), and every non-tiny edge at a tight site has factor
one (`htight`; with the modified factors of `Decompose` this is
`modFactor_neutral`). For a hard edge set `H ⊆ F`,

  `Z_k(H) = Σ_{x : k blanks, proper on H} Π_{non-tiny monochromatic e} β e`.

* `exists_strict`: every `H`-component has a site with `deg_H t < |A t|`
  (a loose site, or an endpoint of an absent tiny boundary edge).
* `exists_strict_path`: a simple `H`-path from any site to such a site; it
  depends only on `H`, the lists and the tight/loose designation.
* `repair_along_path`: shifts along the path at tight sites, then a fill at the
  stopping site; the soft weight loses at most `η²`, and the input is
  determined by the output, the start and the stopping index.
* `Zk_succ_le`: `Z_{k+1}(H) ≤ n (n+1) η⁻² Z_k(H)`, uniformly in `H`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Counting

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Z_k(H)`: soft weight of the states with `k` blanks that are proper on `H`. -/
def Zk (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (η : ℝ) (A : V → Finset ℕ)
    (p : ℕ) (H : Finset (Sym2 V)) (k : ℕ) : ℝ :=
  ∑ x ∈ (states A p).filter (fun x => (blanks p x).card = k ∧ Disjoint (mono G x) H),
    softW G β η x

/-- The repair constant `K_R = n (n+1) η⁻²`. -/
def repairConst (n : ℕ) (η : ℝ) : ℝ := n * (n + 1) / η ^ 2

/-- Shift `i` times along `π` starting from `x`. -/
def shiftAlong (p : ℕ) (π : ℕ → V) (x : V → ℕ) : ℕ → V → ℕ
  | 0 => x
  | i + 1 => Function.update (Function.update (shiftAlong p π x i) (π i) (x (π (i + 1))))
      (π (i + 1)) (blank p (π (i + 1)))

section Repair

variable {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {η : ℝ} {A : V → Finset ℕ}
  {p : ℕ}

/-- Every `H`-component contains a site with strict `H`-spare. -/
theorem exists_strict (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1) (hspare : ∀ i, 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (hloose : ∀ i, ∃ j, (tinyGraph G β η).Reachable i j ∧ Loose G β η A j)
    {H : Finset (Sym2 V)} (hH : H ⊆ tinyEdges G β η) (v : V) :
    ∃ t, (hard H).Reachable v t ∧ (hard H).degree t < (A t).card := by
  classical
  have hdeg := fun i => degree_add_two_le hηΔ hη.le i
  by_contra hcon
  push Not at hcon
  have hHF : ∀ a b, (hard H).Adj a b → (tinyGraph G β η).Adj a b := by
    intro a b hab
    rw [hard_adj] at hab
    exact mem_tinyEdges_mk.1 (hH hab.1)
  have hdegHF : ∀ a, (hard H).degree a ≤ tinyDeg G β η a :=
    fun a => SimpleGraph.degree_le_of_le (fun a b h => hHF a b h)
  have htightU : ∀ t, (hard H).Reachable v t → Tight G β η A t := by
    intro t ht
    rcases tight_or_loose hβ1 (hspare t) hη (hdeg t) with h | h
    · exact h
    · exfalso
      have h1 := hcon t ht
      have h2 := hdegHF t
      unfold Loose at h
      omega
  obtain ⟨j, hj, hjl⟩ := hloose v
  obtain ⟨W⟩ := hj
  have hjU : j ∉ {t | (hard H).Reachable v t} := fun h => not_tight_of_loose hjl (htightU j h)
  obtain ⟨d, -, hd1, hd2⟩ :=
    W.exists_boundary_dart {t | (hard H).Reachable v t} (SimpleGraph.Reachable.refl v) hjU
  have hd1' : (hard H).Reachable v d.fst := hd1
  have hFab : (tinyGraph G β η).Adj d.fst d.snd := d.adj
  have hnab : ¬ (hard H).Adj d.fst d.snd := fun h => hd2 (hd1'.trans h.reachable)
  have hlt : (hard H).degree d.fst < tinyDeg G β η d.fst := by
    rw [tinyDeg, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    apply card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => hnab ?_⟩
    · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hHF _ _ hw
    · have := hsub ((SimpleGraph.mem_neighborFinset _ _ _).2 hFab)
      exact (SimpleGraph.mem_neighborFinset _ _ _).1 this
  have h1 := hcon d.fst hd1'
  have h2 := htightU d.fst hd1'
  unfold Tight at h2
  omega

/-- A simple `H`-path from `v` to a site with strict `H`-spare. -/
theorem exists_strict_path (hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1)
    (hspare : ∀ i, 0 ≤ effSpare G β A i) (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (hloose : ∀ i, ∃ j, (tinyGraph G β η).Reachable i j ∧ Loose G β η A j)
    {H : Finset (Sym2 V)} (hH : H ⊆ tinyEdges G β η) (v : V) :
    ∃ (L : ℕ) (π : ℕ → V), π 0 = v ∧ (∀ i < L, (hard H).Adj (π i) (π (i + 1))) ∧
      Set.InjOn π {i | i ≤ L} ∧ (hard H).degree (π L) < (A (π L)).card ∧
      L < Fintype.card V := by
  classical
  obtain ⟨t, ht, hst⟩ := exists_strict hβ1 hspare hη hηΔ hloose hH v
  obtain ⟨W⟩ := ht
  have hP : W.bypass.IsPath := W.bypass_isPath
  refine ⟨W.bypass.length, W.bypass.getVert, W.bypass.getVert_zero,
    fun i hi => W.bypass.adj_getVert_succ hi, hP.getVert_injOn, ?_, hP.length_lt⟩
  rw [W.bypass.getVert_length]
  exact hst

/-- Closed form of the shifted states. -/
theorem shiftAlong_spec {π : ℕ → V} {L : ℕ} (hinj : Set.InjOn π {i | i ≤ L}) {x : V → ℕ}
    (hx0 : x (π 0) = blank p (π 0)) :
    ∀ i ≤ L, shiftAlong p π x i (π i) = blank p (π i) ∧
      (∀ l < i, shiftAlong p π x i (π l) = x (π (l + 1))) ∧
      (∀ w, (∀ l ≤ i, π l ≠ w) → shiftAlong p π x i w = x w)
  | 0, _ => ⟨hx0, fun l hl => absurd hl (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | i + 1, hi => by
    obtain ⟨_, hb, hc⟩ := shiftAlong_spec hinj hx0 i (by omega)
    have hne : ∀ l ≤ i + 1, ∀ l' ≤ i + 1, π l = π l' → l = l' := fun l hl l' hl' h =>
      hinj (show l ∈ {i | i ≤ L} by simp only [Set.mem_ofPred_eq]; omega)
        (show l' ∈ {i | i ≤ L} by simp only [Set.mem_ofPred_eq]; omega) h
    refine ⟨by simp [shiftAlong], fun l hl => ?_, fun w hw => ?_⟩
    · simp only [shiftAlong]
      rw [Function.update_of_ne (fun h => by have := hne l (by omega) (i + 1) le_rfl h; omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [Function.update_of_ne (fun h => by have := hne l (by omega) i (by omega) h; omega),
          hb l hl]
      · rw [Function.update_self]
    · simp only [shiftAlong]
      rw [Function.update_of_ne (Ne.symm (hw (i + 1) le_rfl)),
        Function.update_of_ne (Ne.symm (hw i (by omega))), hc w (fun l hl => hw l (by omega))]

/-- The repair of a state along a strict path from one of its blanks. -/
theorem repair_along_path (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hspare : ∀ i, 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (htight : ∀ i j, G.Adj i j → Tight G β η A i → η ≤ β s(i, j) → β s(i, j) = 1)
    {H : Finset (Sym2 V)} (hH : H ⊆ tinyEdges G β η) {π : ℕ → V} {L : ℕ}
    (hadj : ∀ i < L, (hard H).Adj (π i) (π (i + 1))) (hinj : Set.InjOn π {i | i ≤ L})
    (hstrict : (hard H).degree (π L) < (A (π L)).card)
    {x : V → ℕ} (hx : x ∈ states A p) (hxH : Disjoint (mono G x) H)
    (hx0 : x (π 0) = blank p (π 0)) :
    ∃ j ≤ L, ∃ y ∈ states A p, Disjoint (mono G y) H ∧
      (blanks p y).card + 1 = (blanks p x).card ∧ η ^ 2 * softW G β η x ≤ softW G β η y ∧
      (∀ l < j, y (π l) = x (π (l + 1))) ∧ (∀ w, (∀ l ≤ j, π l ≠ w) → y w = x w) := by
  classical
  have hdeg := fun i => degree_add_two_le hηΔ hη.le i
  have hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1 := fun e he => (hβ e he).2
  have hHG : H ⊆ G.edgeFinset := hH.trans (filter_subset _ _)
  have hHF : ∀ a b, (hard H).Adj a b → (tinyGraph G β η).Adj a b := by
    intro a b hab
    rw [hard_adj] at hab
    exact mem_tinyEdges_mk.1 (hH hab.1)
  have hdegHF : ∀ a, (hard H).degree a ≤ tinyDeg G β η a :=
    fun a => SimpleGraph.degree_le_of_le (fun a b h => hHF a b h)
  have hne : ∀ l ≤ L, ∀ l' ≤ L, π l = π l' → l = l' := fun l hl l' hl' h =>
    hinj (show l ∈ {i | i ≤ L} from hl) (show l' ∈ {i | i ≤ L} from hl') h
  set z := shiftAlong p π x with hz
  have spec := shiftAlong_spec hinj hx0
  -- the stopping rule
  let Stop : ℕ → Prop := fun i => Loose G β η A (π i) ∨ (legal H A (z i) (π i)).Nonempty
  have hStopL : Stop L := by
    by_cases h : Loose G β η A (π L)
    · exact Or.inl h
    · right
      have := card_legal (H := H) (A := A) (z L) (π L)
      rw [← card_pos]
      omega
  have hex : ∃ i, Stop i := ⟨L, hStopL⟩
  have hjL : Nat.find hex ≤ L := Nat.find_min' hex hStopL
  have hjStop : Stop (Nat.find hex) := Nat.find_spec hex
  have hbefore : ∀ i < Nat.find hex, ¬ Stop i := fun i hi => Nat.find_min hex hi
  set j := Nat.find hex with hj
  -- the shifts keep the invariants
  have inv : ∀ i ≤ j, z i ∈ states A p ∧ Disjoint (mono G (z i)) H ∧
      (blanks p (z i)).card = (blanks p x).card ∧ softW G β η x ≤ softW G β η (z i) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hx, hxH, rfl, le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨hzs, hzH, hzb, hzw⟩ := ih (by omega)
      have hiL : i < L := by omega
      have hns := hbefore i (by omega)
      simp only [Stop, not_or, not_nonempty_iff_eq_empty] at hns
      obtain ⟨hnl, hleg⟩ := hns
      have htv : Tight G β η A (π i) :=
        (tight_or_loose hβ1 (hspare _) hη (hdeg _)).resolve_right hnl
      obtain ⟨ha, -, hc⟩ := spec i (by omega)
      have hzu : z i (π (i + 1)) = x (π (i + 1)) :=
        hc _ (fun l hl h => by have := hne l (by omega) (i + 1) (by omega) h; omega)
      have hadj' := hadj i hiL
      have hdegv : (hard H).degree (π i) ≤ (A (π i)).card := by
        rw [htv]; exact hdegHF _
      obtain ⟨hcA, huniq⟩ := saturated hdegv hleg hadj'
      have hneutral : ∀ w, G.Adj (π i) w → η ≤ β s(π i, w) → β s(π i, w) = 1 :=
        fun w hw hηw => htight _ _ hw htv hηw
      obtain ⟨h1, h2, h3, h4⟩ := shift_step hA hβ hHG hzs hzH ha hadj' hcA huniq hneutral
      have hzeq : z (i + 1) = Function.update (Function.update (z i) (π i) (z i (π (i + 1))))
          (π (i + 1)) (blank p (π (i + 1))) := by
        rw [hzu]; rfl
      rw [hzeq]
      exact ⟨h1, h2, h3.trans hzb, hzw.trans h4⟩
  obtain ⟨hzs, hzH, hzb, hzw⟩ := inv j le_rfl
  obtain ⟨ha, hb, hc⟩ := spec j hjL
  -- the fill at the stopping site
  have hlegne : (legal H A (z j) (π j)).Nonempty := by
    rcases hjStop with hl | hn
    · have h1 := card_legal (H := H) (A := A) (z j) (π j)
      have h2 := hdegHF (π j)
      rw [← card_pos]
      unfold Loose at hl
      omega
    · exact hn
  obtain ⟨c, hc_leg, hc_fill⟩ :
      ∃ c ∈ legal H A (z j) (π j), η ^ 2 ≤ fillF G β η (z j) (π j) c := by
    rcases tight_or_loose hβ1 (hspare (π j)) hη (hdeg _) with ht | hl
    · obtain ⟨c, hc⟩ := hlegne
      refine ⟨c, hc, ?_⟩
      rw [fillF_eq_one (fun w hw hηw => htight _ _ hw ht hηw)]
      have : η ≤ 1 := by nlinarith [(G.maxDegree).cast_nonneg (α := ℝ)]
      nlinarith
    · refine exists_good_fill hβ (hspare _) hη (hdeg _) hl ?_ (z j)
      have h1 := card_legal (H := H) (A := A) (z j) (π j)
      have h2 := hdegHF (π j)
      omega
  obtain ⟨hy1, hy2, hy3, hy4⟩ := fill_step (β := β) (η := η) hA hHG hzs hzH ha hc_leg
  refine ⟨j, hjL, Function.update (z j) (π j) c, hy1, hy2, hy3.trans hzb, ?_, ?_, ?_⟩
  · rw [hy4]
    have h0 := softW_nonneg (G := G) (β := β) hη.le (z j)
    calc η ^ 2 * softW G β η x ≤ η ^ 2 * softW G β η (z j) :=
          mul_le_mul_of_nonneg_left hzw (sq_nonneg η)
      _ ≤ softW G β η (z j) * fillF G β η (z j) (π j) c := by nlinarith
  · intro l hl
    rw [Function.update_of_ne (fun h => by have := hne l (by omega) j hjL h; omega)]
    exact hb l hl
  · intro w hw
    rw [Function.update_of_ne (Ne.symm (hw j le_rfl))]
    exact hc w hw

/-- **Uniform weighted repair bound**: `Z_{k+1}(H) ≤ K_R Z_k(H)` with
`K_R = n (n+1) η⁻²`, for every hard edge set `H ⊆ F`. -/
theorem Zk_succ_le (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hspare : ∀ i, 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (hloose : ∀ i, ∃ j, (tinyGraph G β η).Reachable i j ∧ Loose G β η A j)
    (htight : ∀ i j, G.Adj i j → Tight G β η A i → η ≤ β s(i, j) → β s(i, j) = 1)
    {H : Finset (Sym2 V)} (hH : H ⊆ tinyEdges G β η) (k : ℕ) :
    Zk G β η A p H (k + 1) ≤ repairConst (Fintype.card V) η * Zk G β η A p H k := by
  classical
  have hβ1 : ∀ e ∈ G.edgeFinset, β e ≤ 1 := fun e he => (hβ e he).2
  choose L π hπ0 hadj hinj hstrict hlen using
    fun v => exists_strict_path hβ1 hspare hη hηΔ hloose hH v
  have hcharge := sum_le_of_charging
    ((states A p).filter (fun x => (blanks p x).card = k + 1 ∧ Disjoint (mono G x) H))
    ((states A p).filter (fun x => (blanks p x).card = k ∧ Disjoint (mono G x) H))
    ((univ : Finset V) ×ˢ range (Fintype.card V + 1))
    (softW G β η) (softW G β η) (η ^ 2) (by positivity) (fun y _ => softW_nonneg hη.le y)
    (fun x c y => x (π c.1 0) = blank p (π c.1 0) ∧ (∀ l < c.2, y (π c.1 l) = x (π c.1 (l + 1))) ∧
      (∀ w, (∀ l ≤ c.2, π c.1 l ≠ w) → y w = x w))
    ?hex ?huniq
  · have hcard : (((univ : Finset V) ×ˢ range (Fintype.card V + 1)).card : ℝ) =
        Fintype.card V * (Fintype.card V + 1) := by
      simp
    rw [hcard] at hcharge
    exact hcharge
  · intro x hx
    obtain ⟨hxs, hxb, hxH⟩ := mem_filter.1 hx
    have hne : (blanks p x).Nonempty := by rw [← card_pos, hxb]; omega
    obtain ⟨d, hd⟩ := hne
    have hx0 : x (π d 0) = blank p (π d 0) := by rw [hπ0 d]; exact mem_blanks.1 hd
    obtain ⟨j, hjL, y, hy, hyH, hyb, hyw, hy1, hy2⟩ :=
      repair_along_path hA hβ hspare hη hηΔ htight hH (hadj d) (hinj d) (hstrict d) hxs hxH hx0
    refine ⟨(d, j), mem_product.2 ⟨mem_univ _, mem_range.2 (by have := hlen d; omega)⟩, y,
      mem_filter.2 ⟨hy, by omega, hyH⟩, hyw, hx0, hy1, hy2⟩
  · rintro x - x' - ⟨d, j⟩ y ⟨h0, h1, h2⟩ ⟨h0', h1', h2'⟩
    funext w
    by_cases hw : ∃ l ≤ j, π d l = w
    · obtain ⟨l, hl, rfl⟩ := hw
      cases l with
      | zero => rw [h0, h0']
      | succ l => rw [← h1 l (by omega), ← h1' l (by omega)]
    · push Not at hw
      rw [← h2 w hw, ← h2' w hw]

end Repair

end

end Potts.Counting
