import Endpoint.External.DiscoveryProcess

/-! # Discovery records and the replay of successful stages

A `Record` is the data kept by the paper about one exploration: the total
number of users `W`, the pattern (`List Event`), the discovered blocks in
order with their labelled supports (`nodes`), and the number of pattern
events consumed so far (`steps`; equal to the pattern length for a complete
record). `fullRecord X j` is the record of the exploration of `X`, and
`cut r n` its prefix after `n` events.

The replay facts used in Section 11 (`Summing over discovered blocks`):

* the tested positions of every successful stage, and hence all `V_β^*`,
  are determined by the pattern and the discovered identities with their
  labelled supports (`tested_eq_rec`, `Vstar_eq_rec`), recomputed from the
  record by `testedRec`: the test set of the stage type at the parent's
  support, minus the blocks discovered before the stage;
* a successful stage takes all hits: every block with a user at a position
  tested by a successful stage is one of its children (`hit_child`), and
  every child has such a user (`child_hit`);
* a position that was a hit at a successful stage is never tested again
  (`later_untested`), so later hits lie in new positions;
* an undiscovered block has no user in `V_β^*` (`Vstar_exterior`);
* `R_U` and `I_U` are determined by the record (`RU_eq_rec`, `IU_eq_rec`).
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

/-- A node of the discovery tree: a block index and its labelled support. -/
abbrev Node (N : ℕ) (W : Type*) := (Fin N ⊕ W) × (Finset W × Finset W)

/-- The data of one (partial) exploration record. -/
structure Record (N : ℕ) (W : Type*) where
  total : ℕ
  pattern : List Event
  nodes : List (Node N W)
  steps : ℕ
  deriving DecidableEq

/-- The number of children added by a list of events. -/
def kids : List Event → ℕ
  | [] => 0
  | Event.finish :: l => kids l
  | Event.add _ e :: l => e + 1 + kids l

/-- The position in `nodes` of the current parent after the events `l`. -/
def cur (l : List Event) : ℕ := l.count Event.finish

/-- `add` events (successful stages). -/
def isAdd : Event → Bool
  | Event.finish => false
  | Event.add _ _ => true

private lemma kids_append (l₁ l₂ : List Event) : kids (l₁ ++ l₂) = kids l₁ + kids l₂ := by
  induction l₁ with
  | nil => simp [kids]
  | cons a l ih =>
    cases a with
    | finish => simp [kids, ih]
    | add σ e => simp only [List.cons_append, kids, ih]; omega

private lemma kids_filter (l : List Event) : kids (l.filter isAdd) = kids l := by
  induction l with
  | nil => simp [kids]
  | cons a l ih =>
    cases a with
    | finish => simp [kids, isAdd, ih]
    | add σ e => rw [List.filter_cons_of_pos rfl]; simp [kids, ih]

private lemma flat_filter {B R : Type*} (L : B → List R) (ev : R → Event)
    (hev : ∀ r, isAdd (ev r) = true) (fs : List B) :
    (fs.flatMap fun β => (L β).map ev ++ [Event.finish]).filter isAdd =
      (fs.flatMap L).map ev := by
  induction fs with
  | nil => simp
  | cons β fs ih =>
    have h1 : (L β).filter (isAdd ∘ ev) = L β := List.filter_eq_self.mpr (fun r _ => hev r)
    simp [List.flatMap_cons, List.filter_append, ih, List.map_append, List.filter_map, h1, isAdd]

private lemma flat_count {B R : Type*} (L : B → List R) (ev : R → Event)
    (hev : ∀ r, isAdd (ev r) = true) (fs : List B) :
    (fs.flatMap fun β => (L β).map ev ++ [Event.finish]).count Event.finish = fs.length := by
  induction fs with
  | nil => simp
  | cons β fs ih =>
    simp only [List.flatMap_cons, List.count_append, ih, List.length_cons]
    have : ((L β).map ev).count Event.finish = 0 := by
      rw [List.count_eq_zero]
      simp only [List.mem_map, not_exists, not_and]
      intro r _ h
      have := hev r
      rw [h] at this
      simp [isAdd] at this
    simp [this]; omega

private lemma flat_decomp {B R : Type*} (L : B → List R) (ev : R → Event) :
    ∀ (fs : List B) (k : ℕ), k < (fs.flatMap fun β => (L β).map ev ++ [Event.finish]).length →
      (fs.flatMap fun β => (L β).map ev ++ [Event.finish])[k]? = some Event.finish ∨
      ∃ c i β r, fs[c]? = some β ∧ (L β)[i]? = some r ∧
        (fs.flatMap fun β => (L β).map ev ++ [Event.finish]).take k =
          (fs.take c).flatMap (fun β => (L β).map ev ++ [Event.finish]) ++ ((L β).take i).map ev ∧
        (fs.flatMap fun β => (L β).map ev ++ [Event.finish])[k]? = some (ev r) := by
  intro fs
  induction fs with
  | nil => intro k hk; simp at hk
  | cons β fs ih =>
    intro k hk
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at hk
    rcases lt_trichotomy k (L β).length with h | h | h
    · right
      refine ⟨0, k, β, (L β)[k], by simp, by simp, ?_, ?_⟩
      · simp only [List.flatMap_cons, List.take_zero, List.flatMap_nil, List.nil_append,
          List.append_assoc]
        rw [List.take_append_of_le_length (by simp only [List.length_map] at *; omega), List.map_take]
      · simp only [List.flatMap_cons, List.append_assoc]
        rw [List.getElem?_append_left (by simpa using h)]
        simp [List.getElem?_eq_getElem h]
    · left
      simp only [List.flatMap_cons, List.append_assoc]
      rw [List.getElem?_append_right (by simp [h])]
      simp [h]
    · obtain ⟨k', rfl⟩ : ∃ k', k = (L β).length + 1 + k' := ⟨k - ((L β).length + 1), by omega⟩
      have hk' : k' < (fs.flatMap fun β => (L β).map ev ++ [Event.finish]).length := by omega
      rcases ih k' hk' with h' | ⟨c, i, β', r, h1, h2, h3, h4⟩
      · left
        simp only [List.flatMap_cons]
        rw [List.getElem?_append_right (by
            simp only [List.length_append, List.length_map, List.length_cons,
              List.length_nil] at *
            omega)]
        simpa using h'
      · right
        refine ⟨c + 1, i, β', r, by simpa using h1, h2, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.take_succ_cons]
          rw [List.take_append, List.take_of_length_le (by
            simp only [List.length_append, List.length_map, List.length_cons,
              List.length_nil] at *
            omega)]
          have : (L β).length + 1 + k' - (List.map ev (L β) ++ [Event.finish]).length = k' := by
            simp
          rw [this, h3]
          simp only [List.append_assoc]
        · simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by
            simp only [List.length_append, List.length_map, List.length_cons,
              List.length_nil] at *
            omega)]
          simpa using h4


private lemma bfs_bound (n : ℕ) (K : ℕ → ℕ) (hmono : Monotone K) (hK0 : K 0 = 0)
    (hKn : K n + 1 = n)
    (hstar : ∀ d < n, ∀ t, K d ≤ t → t < K (d + 1) → t + 1 ≠ d) : ∀ c < n, c ≤ K c := by
  have key : ∀ m c, n - c = m → c < n → c ≤ K c := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c hcm hc
      by_contra hbad
      replace hbad := Nat.lt_of_not_le hbad
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; rw [hK0] at hbad; omega
        · exact h
      have hn1 : n - 1 + 1 = n := by omega
      have hex : ∃ d, c - 1 < K (d + 1) := ⟨n - 1, by rw [hn1]; omega⟩
      have hdspec : c - 1 < K (Nat.find hex + 1) := Nat.find_spec hex
      have hdle : K (Nat.find hex) ≤ c - 1 := by
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0, hK0]; omega
        · obtain ⟨d', hd'⟩ : ∃ d', Nat.find hex = d' + 1 := ⟨Nat.find hex - 1, by omega⟩
          have := Nat.find_min hex (show d' < Nat.find hex by omega)
          rw [hd']; omega
      have hdn : Nat.find hex < n := by
        have := Nat.find_min' hex (show c - 1 < K (n - 1 + 1) by rw [hn1]; omega)
        omega
      have hcd : c ≤ Nat.find hex := by
        by_contra h
        replace h := Nat.lt_of_not_le h
        have := hmono (show Nat.find hex + 1 ≤ c by omega)
        omega
      have hne := hstar (Nat.find hex) hdn (c - 1) hdle hdspec
      have := ih (n - Nat.find hex) (by omega) (Nat.find hex) rfl hdn
      omega
  intro c hc
  exact key _ c rfl hc

private lemma flatMap_getElem?_mem {B α : Type*} (h : B → List α) (fs : List B) {d t : ℕ}
    (hd : d < fs.length)
    (h1 : ((fs.take d).flatMap h).length ≤ t) (h2 : t < ((fs.take (d + 1)).flatMap h).length) :
    ∃ x, (fs.flatMap h)[t]? = some x ∧ x ∈ h fs[d] := by
  have hsplit : fs.flatMap h = (fs.take d).flatMap h ++ (h fs[d] ++ (fs.drop (d + 1)).flatMap h) := by
    conv_lhs => rw [← List.take_append_drop d fs]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hd, List.flatMap_cons]
  have htake : fs.take (d + 1) = fs.take d ++ [fs[d]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hd]; simp
  rw [htake, List.flatMap_append] at h2
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at h2
  rw [hsplit, List.getElem?_append_right h1, List.getElem?_append_left (by omega)]
  exact ⟨_, List.getElem?_eq_getElem (by omega), List.getElem_mem _⟩


private lemma kids_map_ev {N : ℕ} {W : Type*} :
    ∀ l : List (StageRec N W), (∀ r ∈ l, r.children ≠ []) →
      kids (l.map fun r => Event.add r.stage (r.children.length - 1)) =
        (l.flatMap (·.children)).length := by
  intro l hl
  induction l with
  | nil => simp [kids]
  | cons r l ih =>
    have h1 := hl r (by simp)
    have h2 := ih (fun r' hr' => hl r' (by simp [hr']))
    have h3 : 0 < r.children.length := List.length_pos_iff.mpr h1
    simp only [List.map_cons, kids, h2, List.flatMap_cons, List.length_append]
    omega

private lemma kids_blocks {N : ℕ} {W : Type*} (L : (Fin N ⊕ W) → List (StageRec N W)) :
    ∀ l : List (Fin N ⊕ W), (∀ β ∈ l, ∀ r ∈ L β, r.children ≠ []) →
      kids (l.flatMap fun β => (L β).map (fun r => Event.add r.stage (r.children.length - 1)) ++
        [Event.finish]) = (l.flatMap fun β => (L β).flatMap (·.children)).length := by
  intro l hl
  induction l with
  | nil => simp [kids]
  | cons β l ih =>
    have h1 := kids_map_ev (L β) (hl β (by simp))
    have h2 := ih (fun β' hβ' => hl β' (by simp [hβ']))
    simp only [List.flatMap_cons, kids_append, h1, h2, List.length_append]
    simp [kids]

private lemma event_log_abs {N : ℕ} {W : Type*} (fs : List (Fin N ⊕ W))
    (lg : List (StageRec N W)) (L : (Fin N ⊕ W) → List (StageRec N W))
    (P : List Event) (root : Fin N ⊕ W)
    (hP : P = fs.flatMap fun β => (L β).map (fun r => Event.add r.stage (r.children.length - 1)) ++
        [Event.finish])
    (hlg : lg = fs.flatMap L)
    (hL : ∀ β, ∀ r ∈ L β, r ∈ lg ∧ r.parent = β)
    (hfs : fs = root :: lg.flatMap (·.children))
    (hne : ∀ r ∈ lg, r.children ≠ [])
    (hpar : ∀ r ∈ lg, r.parent ∉ r.children)
    {k : ℕ} (hk : k < P.length) :
    P[k] = Event.finish ∨
    ∃ hm : (P.take k).countP isAdd < lg.length,
      P[k] = Event.add lg[(P.take k).countP isAdd].stage
          (lg[(P.take k).countP isAdd].children.length - 1) ∧
        lg[(P.take k).countP isAdd].children ≠ [] ∧
        kids (P.take k) = ((lg.take ((P.take k).countP isAdd)).map fun r => r.children.length).sum ∧
        cur (P.take k) < 1 + kids (P.take k) ∧
        fs[cur (P.take k)]? = some lg[(P.take k).countP isAdd].parent := by
  have hevAdd : ∀ r : StageRec N W,
      isAdd (Event.add r.stage (r.children.length - 1)) = true := fun _ => rfl
  have hLne : ∀ (l : List (Fin N ⊕ W)), ∀ β ∈ l, ∀ r ∈ L β, r.children ≠ [] :=
    fun _ β _ r hr => hne r (hL β r hr).1
  subst hP
  rcases flat_decomp L _ fs k hk with hfin | ⟨c, i, β, r, hfc, hLi, htake, hPk⟩
  · left
    exact (List.getElem_eq_iff _).mpr hfin
  · right
    obtain ⟨hc, hβ⟩ := List.getElem?_eq_some_iff.mp hfc
    obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.mp hLi
    have hrL : r ∈ L β := hr ▸ List.getElem_mem hi
    obtain ⟨hrlg, hrpar⟩ := hL β r hrL
    have hcnt : (List.take k (fs.flatMap fun β => (L β).map (fun r =>
        Event.add r.stage (r.children.length - 1)) ++ [Event.finish])).countP isAdd =
        ((fs.take c).flatMap L).length + i := by
      have hf : ∀ l : List (StageRec N W),
          l.filter (isAdd ∘ fun r => Event.add r.stage (r.children.length - 1)) = l :=
        fun l => List.filter_eq_self.mpr (fun r _ => hevAdd r)
      rw [htake, List.countP_append, List.countP_eq_length_filter, flat_filter L _ hevAdd,
        List.length_map, List.countP_eq_length_filter, List.filter_map, hf]
      simp only [List.length_map, List.length_take]
      omega
    have hcur : cur (List.take k (fs.flatMap fun β => (L β).map (fun r =>
        Event.add r.stage (r.children.length - 1)) ++ [Event.finish])) = c := by
      unfold cur
      rw [htake, List.count_append, flat_count L _ hevAdd, List.length_take, min_eq_left hc.le]
      have : ((List.take i (L β)).map fun r =>
          Event.add r.stage (r.children.length - 1)).count Event.finish = 0 := by
        rw [List.count_eq_zero]
        intro h
        obtain ⟨r', _, hr'⟩ := List.mem_map.mp h
        cases hr'
      omega
    have hlgsplit : lg = (fs.take c).flatMap L ++ (L β ++ (fs.drop (c + 1)).flatMap L) := by
      rw [hlg]
      conv_lhs => rw [← List.take_append_drop c fs]
      rw [List.flatMap_append, List.drop_eq_getElem_cons hc, List.flatMap_cons, hβ]
    have hm : ((fs.take c).flatMap L).length + i < lg.length := by
      rw [hlgsplit]; simp only [List.length_append]; omega
    have hlgm : lg[((fs.take c).flatMap L).length + i] = r := by
      have : lg[((fs.take c).flatMap L).length + i]? = some r := by
        rw [hlgsplit, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hi, hLi]
      exact (List.getElem_eq_iff _).mpr this
    -- the BFS bound
    have hC : (fs.flatMap fun β => (L β).flatMap (·.children)) = lg.flatMap (·.children) := by
      rw [hlg, List.flatMap_assoc]
    have hK : c ≤ ((fs.take c).flatMap fun β => (L β).flatMap (·.children)).length := by
      refine bfs_bound fs.length
        (fun d => ((fs.take d).flatMap fun β => (L β).flatMap (·.children)).length) ?_ ?_ ?_ ?_ c hc
      · intro d d' hdd
        have : fs.take d' = fs.take d ++ (fs.take d').drop d := by
          conv_lhs => rw [← List.take_append_drop d (fs.take d')]
          rw [List.take_take, min_eq_left hdd]
        simp only
        rw [this, List.flatMap_append, List.length_append]
        omega
      · simp
      · simp only [List.take_length]
        rw [hC]
        have := congrArg List.length hfs
        simp only [List.length_cons] at this
        omega
      · intro d hd t h1 h2 hdt
        obtain ⟨x, hx, hxh⟩ := flatMap_getElem?_mem _ fs hd h1 h2
        rw [hC] at hx
        obtain ⟨r', hr'L, hxr'⟩ := List.mem_flatMap.mp hxh
        obtain ⟨hr'lg, hr'par⟩ := hL _ r' hr'L
        have hft : fs[t + 1]? = (lg.flatMap (·.children))[t]? := by
          conv_lhs => rw [hfs]
          simp
        rw [hx, hdt, List.getElem?_eq_getElem hd] at hft
        have hxe : fs[d] = x := Option.some.inj hft
        apply hpar r' hr'lg
        rw [hr'par, hxe]
        exact hxr'
    rw [hcnt]
    refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlgm]
      exact (List.getElem_eq_iff _).mpr hPk
    · rw [hlgm]; exact hne r hrlg
    · have hlgt : lg.take (((fs.take c).flatMap L).length + i) =
          (fs.take c).flatMap L ++ (L β).take i := by
        rw [hlgsplit, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
          List.take_append_of_le_length hi.le]
      rw [htake, kids_append, kids_blocks L _ (hLne _),
        kids_map_ev _ (fun r' hr' => hne r' (hL β r' (List.mem_of_mem_take hr')).1),
        hlgt, ← List.length_flatMap, List.flatMap_append, List.length_append, List.flatMap_assoc]
    · rw [hcur, htake, kids_append, kids_blocks L _ (hLne _)]
      omega
    · rw [hcur, hlgm, hrpar, hfc]


namespace Record

variable {N : ℕ} {W : Type*}

/-- The prefix of a record after `n` pattern events. -/
def cut (r : Record N W) (n : ℕ) : Record N W :=
  { r with nodes := r.nodes.take (1 + kids (r.pattern.take n)), steps := min n r.steps }

/-- The stage type and the parent node of event `k`, if it is an `add` event. -/
def eventAt (r : Record N W) (k : ℕ) : Option (Stage × Node N W) :=
  match r.pattern[k]? with
  | some (Event.add σ _) => (r.nodes[cur (r.pattern.take k)]?).map fun nd => (σ, nd)
  | _ => none

/-- The blocks discovered before event `k`. -/
def before [DecidableEq W] (r : Record N W) (k : ℕ) : Finset (Fin N ⊕ W) :=
  ((r.nodes.take (1 + kids (r.pattern.take k))).map Prod.fst).toFinset

/-- The nodes added by event `n` (empty unless `r` has consumed exactly `n + 1` events). -/
def newNodes [DecidableEq W] (r : Record N W) (n : ℕ) : Finset (Node N W) :=
  if r.steps = n + 1 then (r.nodes.drop (1 + kids (r.pattern.take n))).toFinset else ∅

end Record

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- The record of the exploration of `X` from `j`. -/
noncomputable def fullRecord (X : W → ℕ) (j : W) : Record E.F.N W :=
  ⟨E.Wc X j, E.pattern X j, (E.found X j).map fun β => (β, E.label X β), (E.pattern X j).length⟩

/-- The positions tested by event `k`, recomputed from the record alone. -/
noncomputable def testedRec (r : Record E.F.N W) (k : ℕ) : Finset W :=
  match r.eventAt k with
  | some (σ, (β, z)) => (E.testSet β (rows z) σ).filter fun v => E.blk v ∉ r.before k
  | none => ∅

/-- `V_β^*` recomputed from the record. -/
noncomputable def VstarRec (r : Record E.F.N W) (β : Fin E.F.N ⊕ W) : Finset W :=
  (univ.filter fun v => ∃ k < r.pattern.length, v ∈ E.testedRec r k) ∩ E.bset β

/-- `R_U` recomputed from the record. -/
def RURec (r : Record E.F.N W) : Finset W := univ.filter fun v => ∃ nd ∈ r.nodes, v ∈ rows nd.2

/-- `I_U` recomputed from the record. -/
def IURec (r : Record E.F.N W) : Finset W := univ.filter fun v => ∃ nd ∈ r.nodes, v ∈ E.isl nd.1

/-- The rows of the label of a block are its users. -/
theorem rows_label (X : W → ℕ) (β : Fin E.F.N ⊕ W) : rows (E.label X β) = E.usersIn X β := by
  unfold rows label usersIn IsUser
  exact (filter_or _ _ _).symm

private lemma need_pos (β : Fin E.F.N ⊕ W) (σ : Stage) : 1 ≤ E.need β σ := by
  cases σ with
  | bin ℓ =>
    cases β with
    | inl i => exact le_max_left _ _
    | inr v => exact le_rfl
  | direct => exact le_rfl
  | large => exact le_rfl

private lemma mem_bset_blk (v : W) : v ∈ E.bset (E.blk v) := by
  unfold blk
  split_ifs with h
  · exact h.choose_spec
  · simp [bset]

private lemma not_mem_bset_of_testSet {β : Fin E.F.N ⊕ W} {us : Finset W} {σ : Stage} {v : W}
    (hv : v ∈ E.testSet β us σ) : v ∉ E.bset β := by
  cases σ with
  | direct =>
    simp only [testSet, mem_filter] at hv
    exact hv.2.1
  | large =>
    cases β with
    | inl i =>
      simp only [testSet, largeSet, mem_filter] at hv
      exact hv.2.1
    | inr w => simp [testSet] at hv
  | bin ℓ =>
    cases β with
    | inl i =>
      simp only [testSet, binSet, mem_filter] at hv
      exact hv.2.1
    | inr w => simp [testSet] at hv

private lemma log_children_ne (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) :
    r.children ≠ [] := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have h := E.log_spec X j k hk
  dsimp only at h
  obtain ⟨-, -, hch, hneed⟩ := h
  have h1 := E.need_pos (E.log X j)[k].parent (E.log X j)[k].stage
  obtain ⟨v, hv⟩ : (E.log X j)[k].hits.Nonempty := card_pos.mp (by omega)
  intro h
  have : E.blk v ∈ (E.log X j)[k].children := by
    rw [hch, List.mem_filter, decide_eq_true_eq]
    exact ⟨E.complete _, v, hv, rfl⟩
  rw [h] at this
  simp at this

private lemma log_parent_not_mem (X : W → ℕ) (j : W) {r : StageRec E.F.N W}
    (hr : r ∈ E.log X j) : r.parent ∉ r.children := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have h := E.log_spec X j k hk
  dsimp only at h
  obtain ⟨htest, hhits, hch, -⟩ := h
  rw [hch]
  intro hmem
  obtain ⟨-, hex⟩ := List.mem_filter.mp hmem
  obtain ⟨v, hv, hvb⟩ := of_decide_eq_true hex
  rw [hhits, mem_filter, htest, mem_filter] at hv
  apply E.not_mem_bset_of_testSet hv.1.1
  rw [← hvb]
  exact E.mem_bset_blk v

/-- The record has one node per discovered block: `1 + kids(pattern) = |found|`. -/
theorem nodes_length (X : W → ℕ) (j : W) : 1 + kids (E.pattern X j) = (E.found X j).length := by
  rw [← kids_filter, E.events_eq X j, flat_filter _ _ (fun _ => rfl), ← E.log_grouped X j,
    kids_map_ev _ (fun r hr => E.log_children_ne X j hr)]
  conv_rhs => rw [E.found_eq X j]
  simp only [List.length_cons]
  omega

/-- A complete record is its own prefix. -/
theorem cut_full (X : W → ℕ) (j : W) {n : ℕ} (hn : (E.pattern X j).length ≤ n) :
    (E.fullRecord X j).cut n = E.fullRecord X j := by
  have h1 : 1 + kids ((E.pattern X j).take n) = (E.found X j).length := by
    rw [List.take_of_length_le hn, E.nodes_length X j]
  simp only [Record.cut, fullRecord, h1, min_eq_right hn]
  simp

/-- The `add` events of the pattern are the successful stages in order. -/
theorem adds_count (X : W → ℕ) (j : W) : (E.pattern X j).countP isAdd = (E.log X j).length := by
  rw [List.countP_eq_length_filter, E.events_eq X j, flat_filter _ _ (fun _ => rfl),
    ← E.log_grouped X j, List.length_map]

/-- Event `k` of the pattern is either `finish`, or the successful stage number
`m = #(add events before k)`; then its children are nonempty, exactly the children of
the first `m` stages were discovered before it, and its parent is the discovered block
at position `cur` (discovered before the stage). -/
theorem event_log (X : W → ℕ) (j : W) {k : ℕ} (hk : k < (E.pattern X j).length) :
    (E.pattern X j)[k] = Event.finish ∨
    ∃ hm : ((E.pattern X j).take k).countP isAdd < (E.log X j).length,
      (E.pattern X j)[k] = Event.add (E.log X j)[((E.pattern X j).take k).countP isAdd].stage
          ((E.log X j)[((E.pattern X j).take k).countP isAdd].children.length - 1) ∧
        (E.log X j)[((E.pattern X j).take k).countP isAdd].children ≠ [] ∧
        kids ((E.pattern X j).take k) =
          (((E.log X j).take (((E.pattern X j).take k).countP isAdd)).map
            fun r => r.children.length).sum ∧
        cur ((E.pattern X j).take k) < 1 + kids ((E.pattern X j).take k) ∧
        (E.found X j)[cur ((E.pattern X j).take k)]? =
          some (E.log X j)[((E.pattern X j).take k).countP isAdd].parent := by
  exact event_log_abs (E.found X j) (E.log X j)
    (fun β => (E.log X j).filter fun r => r.parent = β) (E.pattern X j) (E.blk j)
    (E.events_eq X j) (E.log_grouped X j) (fun β r hr => by simpa using hr) (E.found_eq X j)
    (fun r hr => E.log_children_ne X j hr) (fun r hr => E.log_parent_not_mem X j hr) hk

private lemma exists_idx_countP {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (m : ℕ), m < l.countP p →
      ∃ k, ∃ hk : k < l.length, p l[k] = true ∧ (l.take k).countP p = m := by
  intro l
  induction l with
  | nil => intro m hm; simp at hm
  | cons a l ih =>
    intro m hm
    by_cases ha : p a = true
    · rcases m with _ | m
      · exact ⟨0, by simp, by simpa using ha, by simp⟩
      · rw [List.countP_cons_of_pos ha] at hm
        obtain ⟨k, hk, hpk, hc⟩ := ih m (by omega)
        exact ⟨k + 1, by simpa using hk, by simpa using hpk,
          by simp [List.countP_cons_of_pos ha, hc]⟩
    · rw [List.countP_cons_of_neg ha] at hm
      obtain ⟨k, hk, hpk, hc⟩ := ih m hm
      exact ⟨k + 1, by simpa using hk, by simpa using hpk,
        by simp [List.countP_cons_of_neg ha, hc]⟩

private lemma take_flatMap_sum {α β : Type*} (f : α → List β) (l : List α) (m : ℕ) :
    (l.flatMap f).take (((l.take m).map fun a => (f a).length).sum) = (l.take m).flatMap f := by
  have e := List.take_append_drop m l
  generalize l.take m = l1 at e ⊢
  generalize l.drop m = l2 at e
  subst e
  rw [List.flatMap_append, List.take_left' List.length_flatMap]

private lemma before_eq (X : W → ℕ) (j : W) {k m : ℕ}
    (hkids : kids ((E.pattern X j).take k) =
          (((E.log X j).take m).map fun r => r.children.length).sum) :
    (E.fullRecord X j).before k =
      (E.blk j :: ((E.log X j).take m).flatMap (·.children)).toFinset := by
  unfold Record.before
  simp only [fullRecord]
  rw [hkids, List.map_take, List.map_map]
  have hid : (Prod.fst ∘ fun β => (β, E.label X β)) = id := rfl
  rw [hid, List.map_id]
  congr 1
  conv_lhs => rw [E.found_eq X j]
  rw [Nat.add_comm, List.take_succ_cons, take_flatMap_sum]

private lemma testedRec_add (X : W → ℕ) (j : W) {k m : ℕ} (hk : k < (E.pattern X j).length)
    (hm : m < (E.log X j).length)
    (hPk : (E.pattern X j)[k] =
      Event.add (E.log X j)[m].stage ((E.log X j)[m].children.length - 1))
    (hkids : kids ((E.pattern X j).take k) =
          (((E.log X j).take m).map fun r => r.children.length).sum)
    (hfound : (E.found X j)[cur ((E.pattern X j).take k)]? = some (E.log X j)[m].parent) :
    E.testedRec (E.fullRecord X j) k = (E.log X j)[m].tested := by
  have hls := E.log_spec X j m hm
  dsimp only at hls
  rw [hls.1]
  have hPk' : (E.pattern X j)[k]? =
      some (Event.add (E.log X j)[m].stage ((E.log X j)[m].children.length - 1)) := by
    rw [List.getElem?_eq_getElem hk, hPk]
  unfold testedRec
  rw [E.before_eq X j hkids]
  unfold Record.eventAt
  simp only [fullRecord]
  rw [hPk']
  simp only [List.getElem?_map, hfound, Option.map_some, E.rows_label]

/-- The tested positions are determined by the record (pattern, identities, supports). -/
theorem tested_eq_rec (X : W → ℕ) (j : W) :
    E.tested X j =
      univ.filter fun v => ∃ k < (E.pattern X j).length, v ∈ E.testedRec (E.fullRecord X j) k := by
  ext v
  simp only [tested, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, hv⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨k, hk, hadd, hcnt⟩ :=
      exists_idx_countP isAdd (E.pattern X j) m (by rw [E.adds_count]; exact hm)
    refine ⟨k, hk, ?_⟩
    rcases E.event_log X j hk with hfin | ⟨hm', hPk, -, hkids, -, hfound⟩
    · rw [hfin] at hadd
      simp [isAdd] at hadd
    · subst hcnt
      rw [E.testedRec_add X j hk hm' hPk hkids hfound]
      exact hv
  · rintro ⟨k, hk, hv⟩
    rcases E.event_log X j hk with hfin | ⟨hm', hPk, -, hkids, -, hfound⟩
    · exfalso
      have h0 : E.testedRec (E.fullRecord X j) k = ∅ := by
        unfold testedRec Record.eventAt
        simp only [fullRecord]
        rw [List.getElem?_eq_getElem hk, hfin]
      rw [h0] at hv
      simp at hv
    · rw [E.testedRec_add X j hk hm' hPk hkids hfound] at hv
      exact ⟨_, List.getElem_mem _, hv⟩

/-- The pattern with the discovered identities and labelled supports determines all `V_β^*`. -/
theorem Vstar_eq_rec (X : W → ℕ) (j : W) (β : Fin E.F.N ⊕ W) :
    E.Vstar X j β = E.VstarRec (E.fullRecord X j) β := by
  unfold Vstar VstarRec
  rw [E.tested_eq_rec X j]
  rfl

theorem RU_eq_rec (X : W → ℕ) {j : W} (hj : j ∈ E.core) :
    E.RU X j = E.RURec (E.fullRecord X j) := by
  ext v
  simp only [RU, U, RURec, fullRecord, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ,
    true_and, List.mem_map]
  constructor
  · rintro ⟨β, hβ, hv⟩
    exact ⟨(β, E.label X β), ⟨β, hβ, rfl⟩, by rw [E.rows_label]; exact hv⟩
  · rintro ⟨nd, ⟨β, hβ, rfl⟩, hv⟩
    rw [E.rows_label] at hv
    exact ⟨β, hβ, hv⟩

theorem IU_eq_rec (X : W → ℕ) (j : W) : E.IU X j = E.IURec (E.fullRecord X j) := by
  ext v
  simp only [IU, U, IURec, fullRecord, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ,
    true_and, List.mem_map]
  constructor
  · rintro ⟨β, hβ, hv⟩
    exact ⟨(β, E.label X β), ⟨β, hβ, rfl⟩, hv⟩
  · rintro ⟨nd, ⟨β, hβ, rfl⟩, hv⟩
    exact ⟨β, hβ, hv⟩

/-- A successful stage takes all hits: a block with a user at a tested position is a child. -/
theorem hit_child (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j) {v : W}
    (hv : v ∈ r.tested) (hvX : E.IsUser X v) : E.blk v ∈ r.children := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have h := E.log_spec X j k hk
  dsimp only at h
  obtain ⟨-, hhits, hch, -⟩ := h
  rw [hch, List.mem_filter, decide_eq_true_eq]
  refine ⟨E.complete _, v, ?_, rfl⟩
  rw [hhits, mem_filter]
  exact ⟨hv, hvX⟩

/-- Every child of a successful stage has a hit. -/
theorem child_hit (X : W → ℕ) (j : W) {r : StageRec E.F.N W} (hr : r ∈ E.log X j)
    {γ : Fin E.F.N ⊕ W} (hγ : γ ∈ r.children) :
    ∃ v ∈ r.hits, E.blk v = γ ∧ v ∈ r.tested ∧ E.IsUser X v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have h := E.log_spec X j k hk
  dsimp only at h
  obtain ⟨-, hhits, hch, -⟩ := h
  rw [hch, List.mem_filter, decide_eq_true_eq] at hγ
  obtain ⟨-, v, hv, hvγ⟩ := hγ
  have hv' := hv
  rw [hhits, mem_filter] at hv'
  exact ⟨v, hv, hvγ, hv'.1, hv'.2⟩

/-- A hit of a successful stage is never tested again. -/
theorem later_untested (X : W → ℕ) (j : W) {k k' : ℕ} (hkk : k < k')
    (hk' : k' < (E.log X j).length) {v : W} (hv : v ∈ ((E.log X j)[k]'(hkk.trans hk')).tested)
    (hvX : E.IsUser X v) : v ∉ ((E.log X j)[k']).tested := by
  have hc := E.hit_child X j (List.getElem_mem _) hv hvX
  have h := E.log_spec X j k' hk'
  dsimp only at h
  rw [h.1, mem_filter]
  rintro ⟨-, hnot⟩
  apply hnot
  rw [List.mem_toFinset]
  apply List.mem_cons_of_mem
  rw [List.mem_flatMap]
  refine ⟨_, ?_, hc⟩
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp only [List.length_take]; omega, by simp⟩

/-- An undiscovered block has no user among its tested positions `V_β^*`. -/
theorem Vstar_exterior (X : W → ℕ) (j : W) {β : Fin E.F.N ⊕ W} (hβc : β ∈ E.coreBlocks)
    (hβ : β ∉ E.U X j) {v : W}
    (hv : v ∈ E.Vstar X j β) : ¬ E.IsUser X v := by
  intro hvX
  simp only [Vstar, tested, mem_inter, mem_filter, mem_univ, true_and] at hv
  obtain ⟨⟨r, hr, hvr⟩, hvβ⟩ := hv
  have hc := E.hit_child X j hr hvr hvX
  rw [E.blk_eq hβc hvβ] at hc
  apply hβ
  simp only [U, List.mem_toFinset]
  rw [E.found_eq X j]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hc⟩)

end Explorer

end Endpoint.External.Discovery
