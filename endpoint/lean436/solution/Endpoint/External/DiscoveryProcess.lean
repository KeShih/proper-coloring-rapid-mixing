import Endpoint.External.DiscoveryBlocks

/-! # The discovery process (Section 10.1)

The exploration of the original colouring `X` from a marked vertex `j` is a
concrete deterministic function `run X j`. Blocks are processed in order of
discovery (the list `found`, a queue). Processing a block runs its stages in
order (`stages`): the direct stage; for a superblock also the large-incidence
stage and the bins `ℓ ∈ bins` in increasing order. A stage tests the
positions of `testSet` lying in blocks still undiscovered at its start; a
hit is a user of the pair at such a position. A stage is successful if it
has at least `need` hits (one, or `max 1 s_{iℓ}` for a bin); then all blocks
with hits are discovered as children, appended in the fixed `order`.
Successful stages are logged (`StageRec`) and recorded in the pattern
(`events`): `add σ (children - 1)` for a successful stage, `finish` after a
block. A fuel of `card (Fin N ⊕ W)` queue positions suffices.

Outputs: `U` (discovered blocks), `m`, `RU` (all users in discovered
blocks, `R_U`), `Wc = |R_U|` (the paper's `W`), `IU` (island rows of
discovered superblocks, `I_U`), `pattern`, `tested` (all positions tested
at successful stages) and `Vstar β = tested ∩ β` (`V_β^*`).

The structural lemmas `found_eq`, `log_spec`, `log_grouped`, `log_stages`,
`events_eq` and `stage_final` describe the run without unfolding the folds.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Discovery

open Endpoint.External.Fine Endpoint.Explore

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- One successful stage: its parent block, its type, the positions tested
(those in blocks undiscovered at its start), the hits, and the new blocks in
increasing order. -/
structure StageRec (N : ℕ) (W : Type*) where
  parent : Fin N ⊕ W
  stage : Stage
  tested : Finset W
  hits : Finset W
  children : List (Fin N ⊕ W)

/-- The state of the exploration: the discovered blocks in order of discovery,
the successful stages, and the pattern so far. -/
structure State (N : ℕ) (W : Type*) where
  found : List (Fin N ⊕ W)
  log : List (StageRec N W)
  events : List Event

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- `v` is a user of the pair `p = {a, b}` in `X`. -/
def IsUser (X : W → ℕ) (v : W) : Prop := X v = E.a ∨ X v = E.b

instance (X : W → ℕ) : DecidablePred (E.IsUser X) := fun v => by
  unfold IsUser; infer_instance

/-- `d_i(v) = |N(v) ∩ Y_i|`. -/
def d (i : Fin E.F.N) (v : W) : ℕ := degIn G (E.F.Y i) v

/-- `ℓ₀ = ⌊log₂ (1/ξ)⌋`. -/
noncomputable def ℓ0 : ℕ := Nat.log 2 ⌊1 / E.ξ⌋₊

/-- The bin indices `ℓ₀ ≤ ℓ ≤ q` in increasing order; bins with `ℓ > q` are empty. -/
noncomputable def bins : List ℕ := (List.range (q + 1)).filter fun ℓ => E.ℓ0 ≤ ℓ

/-- Exterior core positions of large incidence `d_i(v) > ξ q`. -/
noncomputable def largeSet (i : Fin E.F.N) : Finset W :=
  E.core.filter fun v => v ∉ E.sb i ∧ E.ξ * q < E.d i v

/-- The full bin `V_{iℓ} = {v ∈ 𝒞 \ i : 2^{-ℓ-1} q < d_i(v) ≤ min(2^{-ℓ} q, ξ q)}`. -/
noncomputable def binSet (i : Fin E.F.N) (ℓ : ℕ) : Finset W :=
  E.core.filter fun v => v ∉ E.sb i ∧ (q : ℝ) / 2 ^ (ℓ + 1) < E.d i v ∧
    (E.d i v : ℝ) ≤ min ((q : ℝ) / 2 ^ ℓ) (E.ξ * q)

/-- The threshold `s_{iℓ} = ⌈Q (|V_{iℓ}|/q + ℓ + 1)⌉`. -/
noncomputable def thresh (i : Fin E.F.N) (ℓ : ℕ) : ℕ :=
  ⌈E.Q * ((E.binSet i ℓ).card / (q : ℝ) + ℓ + 1)⌉₊

/-- The stages of a block, in order. -/
noncomputable def stages : Fin E.F.N ⊕ W → List Stage
  | Sum.inl _ => Stage.direct :: Stage.large :: E.bins.map Stage.bin
  | Sum.inr _ => [Stage.direct]

/-- The positions tested by stage `σ` of block `β` with users `us`, before
removing the discovered blocks. -/
noncomputable def testSet (β : Fin E.F.N ⊕ W) (us : Finset W) : Stage → Finset W
  | Stage.direct => E.core.filter fun v => v ∉ E.bset β ∧ ∃ u ∈ us, G.Adj u v
  | Stage.large =>
    match β with
    | Sum.inl i => E.largeSet i
    | Sum.inr _ => ∅
  | Stage.bin ℓ =>
    match β with
    | Sum.inl i => E.binSet i ℓ
    | Sum.inr _ => ∅

/-- The number of hits needed for success. -/
noncomputable def need (β : Fin E.F.N ⊕ W) : Stage → ℕ
  | Stage.bin ℓ =>
    match β with
    | Sum.inl i => max 1 (E.thresh i ℓ)
    | Sum.inr _ => 1
  | _ => 1

/-- The users of `X` in the block `β`. -/
noncomputable def usersIn (X : W → ℕ) (β : Fin E.F.N ⊕ W) : Finset W := (E.bset β).filter (E.IsUser X)

/-- The labelled support of `X` on the block `β`. -/
noncomputable def label (X : W → ℕ) (β : Fin E.F.N ⊕ W) : Finset W × Finset W :=
  ((E.bset β).filter fun v => X v = E.a, (E.bset β).filter fun v => X v = E.b)

/-- One stage of the block `β`. -/
noncomputable def runStage (X : W → ℕ) (β : Fin E.F.N ⊕ W) (st : State E.F.N W)
    (σ : Stage) : State E.F.N W :=
  let tested := (E.testSet β (E.usersIn X β) σ).filter fun v => E.blk v ∉ st.found.toFinset
  let hits := tested.filter (E.IsUser X)
  if E.need β σ ≤ hits.card then
    let kids := E.order.filter fun γ => decide (∃ v ∈ hits, E.blk v = γ)
    { found := st.found ++ kids
      log := st.log ++ [⟨β, σ, tested, hits, kids⟩]
      events := st.events ++ [Event.add σ (kids.length - 1)] }
  else st

/-- Process the block `β`: all its stages, then close it in the pattern. -/
noncomputable def runBlock (X : W → ℕ) (st : State E.F.N W) (β : Fin E.F.N ⊕ W) :
    State E.F.N W :=
  let st' := (E.stages β).foldl (E.runStage X β) st
  { st' with events := st'.events ++ [Event.finish] }

/-- Process the `k`-th discovered block, if any. -/
noncomputable def step (X : W → ℕ) (st : State E.F.N W) (k : ℕ) : State E.F.N W :=
  match st.found[k]? with
  | some β => E.runBlock X st β
  | none => st

/-- The exploration of `X` from the marked vertex `j`. -/
noncomputable def run (X : W → ℕ) (j : W) : State E.F.N W :=
  (List.range (Fintype.card (Fin E.F.N ⊕ W))).foldl (E.step X) ⟨[E.blk j], [], []⟩

/-- The discovered blocks in order of discovery. -/
noncomputable def found (X : W → ℕ) (j : W) : List (Fin E.F.N ⊕ W) := (E.run X j).found

/-- The successful stages in order. -/
noncomputable def log (X : W → ℕ) (j : W) : List (StageRec E.F.N W) := (E.run X j).log

/-- The pattern: the ordered tree, the sibling groups and the stage types. -/
noncomputable def pattern (X : W → ℕ) (j : W) : List Event := (E.run X j).events

/-- `U`, the family of discovered blocks. -/
noncomputable def U (X : W → ℕ) (j : W) : Finset (Fin E.F.N ⊕ W) := (E.found X j).toFinset

/-- `m = |U|`. -/
noncomputable def m (X : W → ℕ) (j : W) : ℕ := (E.U X j).card

/-- `R_U`, all users of the discovered blocks. -/
noncomputable def RU (X : W → ℕ) (j : W) : Finset W := (E.U X j).biUnion (E.usersIn X)

/-- `W = |R_U|`. -/
noncomputable def Wc (X : W → ℕ) (j : W) : ℕ := (E.RU X j).card

/-- `I_U`, the island rows of the discovered superblocks. -/
noncomputable def IU (X : W → ℕ) (j : W) : Finset W := (E.U X j).biUnion E.isl

/-- All positions tested at successful stages. -/
noncomputable def tested (X : W → ℕ) (j : W) : Finset W :=
  univ.filter fun v => ∃ r ∈ E.log X j, v ∈ r.tested

/-- `V_β^*`: the positions of `β` tested at successful stages while `β` was undiscovered. -/
noncomputable def Vstar (X : W → ℕ) (j : W) (β : Fin E.F.N ⊕ W) : Finset W :=
  E.tested X j ∩ E.bset β

/-- The proper colourings with the mark `X_j ∈ p`. -/
noncomputable def marked (j : W) : Finset (W → ℕ) :=
  (Ω G (unifList q)).filter fun X => E.IsUser X j

/-! ### Invariants of the run -/

/-- The specification of a successful stage record relative to the earlier records. -/
private def RecSpec (X : W → ℕ) (j : W) (r : StageRec E.F.N W)
    (prev : List (StageRec E.F.N W)) : Prop :=
  r.tested = (E.testSet r.parent (E.usersIn X r.parent) r.stage).filter
      (fun v => E.blk v ∉ (E.blk j :: prev.flatMap (·.children)).toFinset) ∧
    r.hits = r.tested.filter (E.IsUser X) ∧
    r.children = E.order.filter (fun γ => decide (∃ v ∈ r.hits, E.blk v = γ)) ∧
    E.need r.parent r.stage ≤ r.hits.card

/-- After a stage, fewer than `need` users remain outside `F` among its positions. -/
private def Done (X : W → ℕ) (F : List (Fin E.F.N ⊕ W)) (β : Fin E.F.N ⊕ W) (σ : Stage) :
    Prop :=
  ((E.testSet β (E.usersIn X β) σ).filter
    fun v => E.blk v ∉ F.toFinset ∧ E.IsUser X v).card < E.need β σ

private theorem need_pos (β : Fin E.F.N ⊕ W) (σ : Stage) : 1 ≤ E.need β σ := by
  cases σ with
  | direct => simp [need]
  | large => simp [need]
  | bin ℓ => cases β <;> simp [need]

private theorem testSet_core (β : Fin E.F.N ⊕ W) (us : Finset W) (σ : Stage) :
    E.testSet β us σ ⊆ E.core := by
  cases σ with
  | direct => exact filter_subset _ _
  | large =>
    cases β with
    | inl i => exact filter_subset _ _
    | inr _ => exact empty_subset _
  | bin ℓ =>
    cases β with
    | inl i => exact filter_subset _ _
    | inr _ => exact empty_subset _

private theorem done_mono (X : W → ℕ) {F F' : List (Fin E.F.N ⊕ W)} (hF : ∀ x ∈ F, x ∈ F')
    {β : Fin E.F.N ⊕ W} {σ : Stage} (h : E.Done X F β σ) : E.Done X F' β σ := by
  unfold Done at *
  refine lt_of_le_of_lt (card_le_card ?_) h
  intro v hv
  simp only [mem_filter, List.mem_toFinset] at hv ⊢
  exact ⟨hv.1, fun h' => hv.2.1 (hF _ h'), hv.2.2⟩

private theorem mem_kids {X : W → ℕ} {β : Fin E.F.N ⊕ W} {σ : Stage}
    {F : List (Fin E.F.N ⊕ W)} {γ : Fin E.F.N ⊕ W}
    (hγ : γ ∈ E.order.filter fun γ => decide (∃ v ∈ (((E.testSet β (E.usersIn X β) σ).filter
      fun v => E.blk v ∉ F.toFinset).filter (E.IsUser X)), E.blk v = γ)) :
    ∃ v ∈ E.core, E.IsUser X v ∧ E.blk v = γ ∧ γ ∉ F := by
  simp only [List.mem_filter, decide_eq_true_eq, mem_filter, List.mem_toFinset] at hγ
  obtain ⟨_, v, ⟨⟨hv, hF⟩, hu⟩, rfl⟩ := hγ
  exact ⟨v, E.testSet_core β _ σ hv, hu, rfl, hF⟩

private theorem runStage_spec (X : W → ℕ) (β : Fin E.F.N ⊕ W) (st : State E.F.N W)
    (σ : Stage) :
    ∃ recs : List (StageRec E.F.N W), (∀ r ∈ recs, r.parent = β) ∧
      (recs.map (·.stage)).Sublist [σ] ∧
      (E.runStage X β st σ).found = st.found ++ recs.flatMap (·.children) ∧
      (E.runStage X β st σ).log = st.log ++ recs ∧
      (E.runStage X β st σ).events = st.events ++
        recs.map (fun r => Event.add r.stage (r.children.length - 1)) ∧
      E.Done X (E.runStage X β st σ).found β σ := by
  simp only [runStage]
  split_ifs with h
  · refine ⟨[⟨β, σ, _, _, _⟩], by simp, by simp, by simp, rfl, rfl, ?_⟩
    unfold Done
    refine lt_of_lt_of_le ?_ (E.need_pos β σ)
    rw [Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff]
    intro v hv ⟨hF, hu⟩
    simp only [List.mem_toFinset, List.mem_append, not_or] at hF
    apply hF.2
    simp only [List.mem_filter, decide_eq_true_eq, mem_filter, List.mem_toFinset]
    exact ⟨E.complete _, v, ⟨⟨hv, hF.1⟩, hu⟩, rfl⟩
  · refine ⟨[], by simp, by simp, by simp, by simp, by simp, ?_⟩
    unfold Done
    rw [filter_filter] at h
    exact not_le.mp h

private theorem foldl_runStage_spec (X : W → ℕ) (β : Fin E.F.N ⊕ W) (L : List Stage)
    (st : State E.F.N W) :
    ∃ recs : List (StageRec E.F.N W), (∀ r ∈ recs, r.parent = β) ∧
      (recs.map (·.stage)).Sublist L ∧
      (L.foldl (E.runStage X β) st).found = st.found ++ recs.flatMap (·.children) ∧
      (L.foldl (E.runStage X β) st).log = st.log ++ recs ∧
      (L.foldl (E.runStage X β) st).events = st.events ++
        recs.map (fun r => Event.add r.stage (r.children.length - 1)) ∧
      ∀ σ ∈ L, E.Done X (L.foldl (E.runStage X β) st).found β σ := by
  induction L generalizing st with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons σ L ih =>
    obtain ⟨r₀, hp₀, hs₀, hf₀, hl₀, he₀, hd₀⟩ := E.runStage_spec X β st σ
    obtain ⟨r₁, hp₁, hs₁, hf₁, hl₁, he₁, hd₁⟩ := ih (E.runStage X β st σ)
    simp only [List.foldl_cons]
    refine ⟨r₀ ++ r₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      exacts [hp₀ r hr, hp₁ r hr]
    · rw [List.map_append]
      exact hs₀.append hs₁
    · rw [hf₁, hf₀, List.flatMap_append, List.append_assoc]
    · rw [hl₁, hl₀, List.append_assoc]
    · rw [he₁, he₀, List.map_append, List.append_assoc]
    · intro σ' hσ'
      rcases List.mem_cons.mp hσ' with rfl | hσ'
      · refine E.done_mono X ?_ hd₀
        intro x hx
        rw [hf₁]
        exact List.mem_append_left _ hx
      · exact hd₁ σ' hσ'

private theorem foldl_runStage_inv (X : W → ℕ)
    (Q : List (Fin E.F.N ⊕ W) → List (StageRec E.F.N W) → Prop)
    (hQ : ∀ β σ st, Q st.found st.log →
      Q (E.runStage X β st σ).found (E.runStage X β st σ).log)
    (β : Fin E.F.N ⊕ W) (L : List Stage) (st : State E.F.N W) (h : Q st.found st.log) :
    Q (L.foldl (E.runStage X β) st).found (L.foldl (E.runStage X β) st).log := by
  induction L generalizing st with
  | nil => exact h
  | cons σ L ih => exact ih _ (hQ β σ st h)

private theorem run_inv (X : W → ℕ)
    (Q : List (Fin E.F.N ⊕ W) → List (StageRec E.F.N W) → Prop)
    (hQ : ∀ β σ st, Q st.found st.log →
      Q (E.runStage X β st σ).found (E.runStage X β st σ).log)
    (l : List ℕ) (st : State E.F.N W) (h : Q st.found st.log) :
    Q (l.foldl (E.step X) st).found (l.foldl (E.step X) st).log := by
  induction l generalizing st with
  | nil => exact h
  | cons k l ih =>
    apply ih
    unfold step
    split
    · exact E.foldl_runStage_inv X Q hQ _ _ st h
    · exact h

private theorem runStage_found (X : W → ℕ) (β : Fin E.F.N ⊕ W) (σ : Stage)
    (st : State E.F.N W) {γ : Fin E.F.N ⊕ W} (hγ : γ ∈ (E.runStage X β st σ).found) :
    γ ∈ st.found ∨ ∃ v ∈ E.core, E.IsUser X v ∧ E.blk v = γ := by
  revert hγ
  simp only [runStage]
  split_ifs with hn
  · intro hγ
    rcases List.mem_append.mp hγ with h | h
    · exact Or.inl h
    · obtain ⟨v, hv, hu, he, -⟩ := E.mem_kids h
      exact Or.inr ⟨v, hv, hu, he⟩
  · exact Or.inl

private theorem runStage_nodup (X : W → ℕ) (β : Fin E.F.N ⊕ W) (σ : Stage)
    (st : State E.F.N W) (h : st.found.Nodup) : (E.runStage X β st σ).found.Nodup := by
  simp only [runStage]
  split_ifs with hn
  · rw [List.nodup_append]
    refine ⟨h, E.nodup.filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨v, -, -, -, hF⟩ := E.mem_kids hb
    exact hF ha
  · exact h

private theorem runStage_rec (X : W → ℕ) (j : W) (β : Fin E.F.N ⊕ W) (σ : Stage)
    (st : State E.F.N W)
    (h : st.found = E.blk j :: st.log.flatMap (·.children) ∧
      ∀ k (hk : k < st.log.length), E.RecSpec X j st.log[k] (st.log.take k)) :
    (E.runStage X β st σ).found = E.blk j :: (E.runStage X β st σ).log.flatMap (·.children) ∧
      ∀ k (hk : k < (E.runStage X β st σ).log.length),
        E.RecSpec X j (E.runStage X β st σ).log[k] ((E.runStage X β st σ).log.take k) := by
  obtain ⟨hf, hs⟩ := h
  simp only [runStage]
  split_ifs with hn
  · refine ⟨?_, ?_⟩
    · rw [hf]
      simp
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [List.getElem_append_left hk, List.take_append_of_le_length hk.le]
        exact hs k hk
      · rw [List.getElem_concat_length rfl, List.take_left' rfl]
        refine ⟨?_, rfl, rfl, hn⟩
        dsimp only
        rw [← hf]
  · exact ⟨hf, hs⟩

private noncomputable def runN (X : W → ℕ) (j : W) (n : ℕ) : State E.F.N W :=
  (List.range n).foldl (E.step X) ⟨[E.blk j], [], []⟩

private theorem runN_succ (X : W → ℕ) (j : W) (n : ℕ) :
    E.runN X j (n + 1) = E.step X (E.runN X j n) n := by
  simp [runN, List.range_succ, List.foldl_append]

private theorem runN_nodup (X : W → ℕ) (j : W) (n : ℕ) : (E.runN X j n).found.Nodup :=
  E.run_inv X (fun F _ => F.Nodup) (fun β σ st h => E.runStage_nodup X β σ st h) _ _
    (List.nodup_singleton _)

private theorem runN_order (X : W → ℕ) (j : W) (n : ℕ) :
    (E.runN X j n).log = ((E.runN X j n).found.take n).flatMap
        (fun β => (E.runN X j n).log.filter fun r => r.parent = β) ∧
    (E.runN X j n).events = ((E.runN X j n).found.take n).flatMap
        (fun β => (((E.runN X j n).log.filter fun r => r.parent = β).map
          fun r => Event.add r.stage (r.children.length - 1)) ++ [Event.finish]) ∧
    (∀ β ∈ (E.runN X j n).found.take n, ∀ σ ∈ E.stages β,
      E.Done X (E.runN X j n).found β σ) ∧
    (∀ β, (((E.runN X j n).log.filter fun r => r.parent = β).map (·.stage)).Sublist
      (E.stages β)) := by
  induction n with
  | zero => simp [runN]
  | succ n ih =>
    obtain ⟨ha, hb, hc, hd⟩ := ih
    have hnd := E.runN_nodup X j n
    rw [E.runN_succ]
    generalize E.runN X j n = st at ha hb hc hd hnd
    unfold step
    split
    · rename_i β hβ
      have hn : n < st.found.length := by
        by_contra hcon
        rw [List.getElem?_eq_none_iff.mpr (by omega)] at hβ
        cases hβ
      have htk : st.found.take (n + 1) = st.found.take n ++ [β] := by
        rw [List.take_add_one, hβ]
        rfl
      obtain ⟨recs, hp, hs, hf, hl, he, hdn⟩ := E.foldl_runStage_spec X β (E.stages β) st
      have hβn : β ∉ st.found.take n := by
        have h1 : (st.found.take (n + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
        rw [htk, List.nodup_append] at h1
        intro hm
        exact h1.2.2 β hm β (List.mem_singleton_self _) rfl
      have hlogβ : st.log.filter (fun r => r.parent = β) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        rw [ha, List.mem_flatMap] at hr
        obtain ⟨γ, hγ, hr⟩ := hr
        rw [List.mem_filter, decide_eq_true_eq] at hr
        rw [decide_eq_true_eq, hr.2]
        rintro rfl
        exact hβn hγ
      have hrecs : ∀ γ ∈ st.found.take n, recs.filter (fun r => r.parent = γ) = [] := by
        intro γ hγ
        rw [List.filter_eq_nil_iff]
        intro r hr
        rw [decide_eq_true_eq, hp r hr]
        rintro rfl
        exact hβn hγ
      have hrecsβ : recs.filter (fun r => r.parent = β) = recs := by
        rw [List.filter_eq_self]
        intro r hr
        rw [decide_eq_true_eq, hp r hr]
      have hsplit : ∀ γ ∈ st.found.take n, (st.log ++ recs).filter (fun r => r.parent = γ) =
          st.log.filter (fun r => r.parent = γ) := by
        intro γ hγ
        rw [List.filter_append, hrecs γ hγ, List.append_nil]
      unfold runBlock
      dsimp only
      rw [hf, hl, he, List.take_append_of_le_length (by omega), htk]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.flatMap_append, List.flatMap_singleton, List.filter_append, hlogβ, hrecsβ,
          List.flatMap_congr hsplit, ← ha, List.nil_append]
      · rw [List.flatMap_append, List.flatMap_singleton, List.filter_append, hlogβ, hrecsβ,
          List.flatMap_congr (fun γ hγ => by rw [hsplit γ hγ]), ← hb, List.nil_append,
          List.append_assoc]
      · intro γ hγ σ hσ
        rcases List.mem_append.mp hγ with hγ | hγ
        · exact E.done_mono X (fun x hx => List.mem_append_left _ hx) (hc γ hγ σ hσ)
        · rw [List.mem_singleton] at hγ
          subst hγ
          rw [← hf]
          exact hdn σ hσ
      · intro γ
        rw [List.filter_append]
        by_cases hγ : γ = β
        · subst hγ
          rw [hlogβ, hrecsβ, List.nil_append]
          exact hs
        · have : recs.filter (fun r => r.parent = γ) = [] := by
            rw [List.filter_eq_nil_iff]
            intro r hr
            rw [decide_eq_true_eq, hp r hr]
            exact Ne.symm hγ
          rw [this, List.append_nil]
          exact hd γ
    · rename_i hnone
      have hlen : st.found.length ≤ n := List.getElem?_eq_none_iff.mp hnone
      rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le hlen] at ha hb hc
      exact ⟨ha, hb, hc, hd⟩

private theorem run_eq_runN (X : W → ℕ) (j : W) :
    E.run X j = E.runN X j (Fintype.card (Fin E.F.N ⊕ W)) := rfl

private theorem found_take (X : W → ℕ) (j : W) :
    (E.found X j).take (Fintype.card (Fin E.F.N ⊕ W)) = E.found X j :=
  List.take_of_length_le (E.runN_nodup X j _).length_le_card

private theorem run_rec (X : W → ℕ) (j : W) :
    E.found X j = E.blk j :: (E.log X j).flatMap (·.children) ∧
      ∀ k (hk : k < (E.log X j).length), E.RecSpec X j (E.log X j)[k] ((E.log X j).take k) :=
  E.run_inv X (fun F L => F = E.blk j :: L.flatMap (·.children) ∧
      ∀ k (hk : k < L.length), E.RecSpec X j L[k] (L.take k))
    (fun β σ st h => E.runStage_rec X j β σ st h)
    (List.range (Fintype.card (Fin E.F.N ⊕ W))) ⟨[E.blk j], [], []⟩
    ⟨by simp, fun k hk => by simp at hk⟩

private theorem run_order (X : W → ℕ) (j : W) :
    E.log X j = (E.found X j).flatMap (fun β => (E.log X j).filter fun r => r.parent = β) ∧
    E.pattern X j = (E.found X j).flatMap (fun β =>
      (((E.log X j).filter fun r => r.parent = β).map
          fun r => Event.add r.stage (r.children.length - 1)) ++ [Event.finish]) ∧
    (∀ β ∈ E.found X j, ∀ σ ∈ E.stages β, E.Done X (E.found X j) β σ) ∧
    (∀ β, (((E.log X j).filter fun r => r.parent = β).map (·.stage)).Sublist (E.stages β)) := by
  have h := E.runN_order X j (Fintype.card (Fin E.F.N ⊕ W))
  rw [← E.run_eq_runN] at h
  have ht := E.found_take X j
  unfold found at ht
  rw [ht] at h
  exact h

/-- The discovered blocks are the root followed by the children of the
successful stages in order. -/
theorem found_eq (X : W → ℕ) (j : W) :
    E.found X j = E.blk j :: (E.log X j).flatMap (·.children) := by
  exact (E.run_rec X j).1

theorem found_nodup (X : W → ℕ) (j : W) : (E.found X j).Nodup := by
  exact E.runN_nodup X j (Fintype.card (Fin E.F.N ⊕ W))

theorem found_core (X : W → ℕ) {j : W} (hj : j ∈ E.core) :
    ∀ β ∈ E.found X j, β ∈ E.coreBlocks := by
  exact E.run_inv X (fun F _ => ∀ β ∈ F, β ∈ E.coreBlocks)
    (fun β σ st h γ hγ => by
      rcases E.runStage_found X β σ st hγ with h' | ⟨v, hv, -, rfl⟩
      · exact h γ h'
      · exact (E.blk_mem hv).1)
    (List.range (Fintype.card (Fin E.F.N ⊕ W))) ⟨[E.blk j], [], []⟩
    (fun β hβ => by
      simp only [List.mem_singleton] at hβ
      rw [hβ]
      exact (E.blk_mem hj).1)

/-- Each successful stage tests the positions of `testSet` in blocks not
discovered before it, its hits are the users there, its children are the
blocks of the hits in the fixed order, and it has at least `need` hits. -/
theorem log_spec (X : W → ℕ) (j : W) (k : ℕ) (hk : k < (E.log X j).length) :
    let r := (E.log X j)[k]
    r.tested = (E.testSet r.parent (E.usersIn X r.parent) r.stage).filter
        (fun v => E.blk v ∉ (E.blk j :: ((E.log X j).take k).flatMap (·.children)).toFinset) ∧
      r.hits = r.tested.filter (E.IsUser X) ∧
      r.children = E.order.filter (fun γ => decide (∃ v ∈ r.hits, E.blk v = γ)) ∧
      E.need r.parent r.stage ≤ r.hits.card := by
  exact (E.run_rec X j).2 k hk

/-- Blocks are processed in order of discovery: the successful stages are
grouped by parent in the order of `found`. -/
theorem log_grouped (X : W → ℕ) (j : W) :
    E.log X j = (E.found X j).flatMap fun β => (E.log X j).filter fun r => r.parent = β := by
  exact (E.run_order X j).1

/-- The successful stages of a block occur in the order of its stages, each at most once. -/
theorem log_stages (X : W → ℕ) (j : W) (β : Fin E.F.N ⊕ W) :
    (((E.log X j).filter fun r => r.parent = β).map (·.stage)).Sublist (E.stages β) := by
  exact (E.run_order X j).2.2.2 β

/-- The pattern lists, for each discovered block in order, its successful
stages with their numbers of children minus one, then `finish`. -/
theorem events_eq (X : W → ℕ) (j : W) :
    E.pattern X j = (E.found X j).flatMap fun β =>
      (((E.log X j).filter fun r => r.parent = β).map fun r =>
        Event.add r.stage (r.children.length - 1)) ++ [Event.finish] := by
  exact (E.run_order X j).2.1

/-- Every stage of every discovered block has been run: after the exploration
fewer than `need` users remain undiscovered among its test positions (none for
direct and large-incidence stages). -/
theorem stage_final (X : W → ℕ) (j : W) {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.found X j)
    {σ : Stage} (hσ : σ ∈ E.stages β) :
    ((E.testSet β (E.usersIn X β) σ).filter
      fun v => E.blk v ∉ E.U X j ∧ E.IsUser X v).card < E.need β σ := by
  exact (E.run_order X j).2.2.1 β hβ σ hσ

/-- Every discovered block has a user (the root has `j`, children have hits). -/
theorem found_user (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    ∀ β ∈ E.found X j, (E.usersIn X β).Nonempty := by
  exact E.run_inv X (fun F _ => ∀ β ∈ F, (E.usersIn X β).Nonempty)
    (fun β σ st h γ hγ => by
      rcases E.runStage_found X β σ st hγ with h' | ⟨v, hv, hu, rfl⟩
      · exact h γ h'
      · exact ⟨v, mem_filter.mpr ⟨(E.blk_mem hv).2, hu⟩⟩)
    (List.range (Fintype.card (Fin E.F.N ⊕ W))) ⟨[E.blk j], [], []⟩
    (fun β hβ => by
      simp only [List.mem_singleton] at hβ
      rw [hβ]
      exact ⟨j, mem_filter.mpr ⟨(E.blk_mem hj).2, hX⟩⟩)

/-- `m ≤ W`, and `W = Σ_{β ∈ U} |users of β|`. -/
theorem m_le (X : W → ℕ) {j : W} (hj : j ∈ E.core) (hX : E.IsUser X j) :
    E.m X j ≤ E.Wc X j ∧ E.Wc X j = ∑ β ∈ E.U X j, (E.usersIn X β).card := by
  have hcore := E.found_core X hj
  have huser := E.found_user X hj hX
  have hW : E.Wc X j = ∑ β ∈ E.U X j, (E.usersIn X β).card := by
    unfold Wc RU
    apply card_biUnion
    intro β hβ β' hβ' hne
    simp only [U, Finset.mem_coe, List.mem_toFinset] at hβ hβ'
    exact (E.bset_disjoint (hcore β hβ) (hcore β' hβ') hne).mono
      (filter_subset _ _) (filter_subset _ _)
  refine ⟨?_, hW⟩
  rw [hW, m, card_eq_sum_ones]
  apply sum_le_sum
  intro β hβ
  simp only [U, List.mem_toFinset] at hβ
  exact (huser β hβ).card_pos

end Explorer

end Endpoint.External.Discovery
