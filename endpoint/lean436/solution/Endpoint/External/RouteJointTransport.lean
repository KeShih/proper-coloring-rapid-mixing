import Endpoint.External.OppositeHistory

/-! # Natural-number colours and the finite palette

The colourings of `Ω G (unifList q)` take values below `q`. The map
`finColor` sends them to `Fin q`-valued colourings; it is injective on such
values, commutes with recolouring, the pair flip and the opposite lift, and
carries the opposite-lift conditions to the palette `univ : Finset (Fin q)`
(`oppositeInput_fin`). The likelihood ratio `route_ratio`, stated for a finite
colour type, therefore applies to natural-number colourings
(`route_ratio_nat`).
-/

open Finset ColoringFiveQuarters Endpoint.ReportLaw

namespace Endpoint.External.Route

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- The colour `c` in the palette `Fin q` (reduced modulo `q`). -/
def finOf (q : ℕ) [NeZero q] (c : ℕ) : Fin q := Fin.ofNat q c

/-- A natural-number colouring as a `Fin q` colouring. -/
def finColor (q : ℕ) [NeZero q] (x : W → ℕ) : W → Fin q := fun v => finOf q (x v)

variable {q : ℕ} [NeZero q]

theorem finOf_val {c : ℕ} (hc : c < q) : (finOf q c).val = c := by
  simp [finOf, Nat.mod_eq_of_lt hc]

theorem finOf_inj {c d : ℕ} (hc : c < q) (hd : d < q) : finOf q c = finOf q d ↔ c = d := by
  constructor
  · intro h
    have := congrArg Fin.val h
    rwa [finOf_val hc, finOf_val hd] at this
  · rintro rfl
    rfl

theorem finColor_mem_Ω {x : W → ℕ} (hx : x ∈ Ω G (unifList q)) :
    finColor q x ∈ Ω G (fun _ => (univ : Finset (Fin q))) := by
  rw [mem_Ω_iff] at hx ⊢
  have hlt : ∀ v, x v < q := fun v => by simpa [unifList] using hx.1 v
  refine ⟨fun v => mem_univ _, fun u v huv h => hx.2 u v huv ?_⟩
  exact (finOf_inj (hlt u) (hlt v)).mp h

/-- Reduction modulo `q` commutes with the transposition of two names below `q`. -/
private lemma finOf_swap {a b y : ℕ} (ha : a < q) (hb : b < q) (hy : y < q) :
    finOf q (Equiv.swap a b y) = Equiv.swap (finOf q a) (finOf q b) (finOf q y) := by
  by_cases h1 : y = a
  · subst h1; simp
  by_cases h2 : y = b
  · subst h2; simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
    (fun h => h1 ((finOf_inj hy ha).mp h)) (fun h => h2 ((finOf_inj hy hb).mp h))]

theorem finColor_opposite {a b : ℕ} (ha : a < q) (hb : b < q) (T : Finset W) (l : List W)
    {c x : W → ℕ} (hc : ∀ v ∈ l, c v < q) (hx : ∀ v, x v < q) :
    finColor q (opposite a b T l c x) =
      opposite (finOf q a) (finOf q b) T l (finColor q c) (finColor q x) := by
  funext v
  have hy : cleared l c x v < q := by
    by_cases hv : v ∈ l
    · simp only [cleared, overwrite, List.mem_toFinset, hv, if_true]; exact hc v hv
    · simp only [cleared, overwrite, List.mem_toFinset, hv, if_false]; exact hx v
  have hcl : finOf q (cleared l c x v) = cleared l (finColor q c) (finColor q x) v := by
    by_cases hv : v ∈ l <;> simp [cleared, overwrite, hv, finColor]
  by_cases hT : v ∈ T
  · simp only [finColor, opposite, pairFlip_of_mem hT]
    rw [finOf_swap ha hb hy, hcl]
  · simp only [finColor, opposite, pairFlip_of_not_mem hT]
    exact hcl

omit [NeZero q] in
/-- The new boundary colours lie below `q`. -/
private lemma lt_of_mem_l {a b : ℕ} {T : Finset W} {l : List W} {c x : W → ℕ}
    (h : OppositeInput G (unifList q) a b T l c x) : ∀ v ∈ l, c v < q := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  simpa [unifList] using (h.legal k hk).1

omit [NeZero q] in
private lemma lt_of_proper {x : W → ℕ} (hx : x ∈ Ω G (unifList q)) : ∀ v, x v < q := by
  intro v
  rw [mem_Ω_iff] at hx
  simpa [unifList] using hx.1 v

omit [Fintype W] in
/-- Sequential recolouring commutes with the reduction to `Fin q`. -/
private lemma finColor_seqRecolor (l : List W) (c x : W → ℕ) (k : ℕ) :
    seqRecolor l (finColor q c) (finColor q x) k = finColor q (seqRecolor l c x k) := by
  funext v
  by_cases hv : v ∈ (l.take k).toFinset
  · simp only [seqRecolor, finColor, overwrite_of_mem hv]
  · simp only [seqRecolor, finColor, overwrite_of_not_mem hv]

omit [Fintype W] [NeZero q] in
private lemma seqRecolor_lt {l : List W} {c x : W → ℕ} (hc : ∀ v ∈ l, c v < q)
    (hx : ∀ v, x v < q) (k : ℕ) (v : W) : seqRecolor l c x k v < q := by
  by_cases hv : v ∈ (l.take k).toFinset
  · rw [seqRecolor, overwrite_of_mem hv]
    exact hc v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  · rw [seqRecolor, overwrite_of_not_mem hv]
    exact hx v

/-- The transport of the opposite-lift conditions, once both names lie in the
palette `range q` (automatic when the tree is nonempty, by `lists`). -/
private lemma oppositeInput_fin_of_lt {a b : ℕ} {T : Finset W} {l : List W} {c x : W → ℕ}
    (h : OppositeInput G (unifList q) a b T l c x) (ha : a < q) (hb : b < q) :
    OppositeInput G (fun _ => (univ : Finset (Fin q))) (finOf q a) (finOf q b) T l
      (finColor q c) (finColor q x) := by
  have hc := lt_of_mem_l h
  have hx := lt_of_proper h.proper
  refine ⟨finColor_mem_Ω h.proper, fun e => h.ne ((finOf_inj ha hb).mp e), fun v hv => ?_,
    fun v _ => ⟨mem_univ _, mem_univ _⟩, h.nodup, ?_, fun s hs => ?_, fun k hk => ?_⟩
  · rcases h.uses v hv with e | e
    · exact Or.inl (by simp [finColor, e])
    · exact Or.inr (by simp [finColor, e])
  · ext w
    rw [h.boundary, mem_pairBoundary, mem_pairBoundary]
    simp only [finColor, finOf_inj (hx w) ha, finOf_inj (hx w) hb]
  · obtain ⟨h1, h2⟩ := h.off s hs
    exact ⟨fun e => h1 ((finOf_inj (hc s hs) ha).mp e),
      fun e => h2 ((finOf_inj (hc s hs) hb).mp e)⟩
  · obtain ⟨-, h2⟩ := h.legal k hk
    refine ⟨mem_univ _, fun w hw e => h2 w hw ?_⟩
    rw [finColor_seqRecolor] at e
    exact (finOf_inj (seqRecolor_lt hc hx k w) (hc _ (List.getElem_mem hk))).mp e

/-- The opposite-lift conditions in the finite palette. -/
theorem oppositeInput_fin {a b : ℕ} {T : Finset W} {l : List W} {c x : W → ℕ}
    (h : OppositeInput G (unifList q) a b T l c x) (ha : a < q) (hb : b < q) :
    OppositeInput G (fun _ => (univ : Finset (Fin q))) (finOf q a) (finOf q b) T l
      (finColor q c) (finColor q x) :=
  oppositeInput_fin_of_lt h ha hb

omit [NeZero q] in
private lemma likelihood_nonneg' (S : Finset W) (past : W → Finset W)
    (virtual : W → W → Option (Fin q)) (report : W → Index W (Fin q)) (y : W → Fin q) :
    0 ≤ Routing.likelihood G S past virtual report y := by
  unfold Routing.likelihood
  refine prod_nonneg fun i _ => div_nonneg ?_ (Nat.cast_nonneg _)
  unfold mass
  split
  · exact weight_nonneg _ _
  · exact le_rfl

/-- `route:ratio` for natural-number colourings, read in the palette `Fin q`. -/
theorem route_ratio_nat {a b : ℕ} {T : Finset W} {l : List W} {c x : W → ℕ}
    (h : OppositeInput G (unifList q) a b T l c x) (S : Finset W) (past : W → Finset W)
    (virtual : W → W → Option (Fin q)) (report : W → Index W (Fin q))
    {q₀ a₀ M : ℝ} (ha : 0 < a₀) (hq : 0 < q₀) (hdeg : ∀ i, (G.degree i : ℝ) ≤ q₀)
    (hspare : ∀ i ∈ S, G.degree i < Fintype.card (Fin q))
    (hfloor : ∀ i ∈ S, 2 * (a₀ * q₀) ≤
      ((Reports.legal (G.neighborFinset i) (fun v => some (finColor q x v))).card : ℝ))
    (hcap : ∀ i ∈ S, ((G.neighborFinset i ∩ past i).card : ℝ) ≤ a₀ * q₀)
    (hpos : ∀ i ∈ S, ∀ v ∈ T ∪ l.toFinset, v ∉ past i → ∀ e, tests (report i) v ≠ .require e)
    (hnegT : ∀ i ∈ S, ∀ v ∈ T, v ∉ past i →
      tests (report i) v ≠ .forbid (Equiv.swap (finOf q a) (finOf q b) (finColor q x v)))
    (hnegB : ∀ i ∈ S, ∀ v ∈ l.toFinset, v ∉ past i →
      tests (report i) v ≠ .forbid (finColor q c v))
    (hM : (T.card : ℝ) + l.length ≤ M) :
    Routing.likelihood G S past virtual report (finColor q x) ≤
      Routing.likelihood G S past virtual report (finColor q (opposite a b T l c x)) *
        Real.exp (M / a₀) := by
  rcases T.eq_empty_or_nonempty with hT | ⟨v, hv⟩
  · -- Empty tree: no boundary, the opposite lift is `x` itself.
    subst hT
    have hl : l = [] := by
      have hb := h.boundary
      have he : pairBoundary G a b (∅ : Finset W) x = ∅ := by
        ext w; simp [mem_pairBoundary]
      rw [he] at hb
      exact List.toFinset_eq_empty_iff l |>.mp hb
    subst hl
    have hop : opposite a b (∅ : Finset W) [] c x = x := by
      funext w; simp [opposite, cleared, pairFlip, overwrite]
    rw [hop]
    have hM0 : 0 ≤ M := by simpa using hM
    exact le_mul_of_one_le_right (likelihood_nonneg' S past virtual report _)
      (Real.one_le_exp (div_nonneg hM0 ha.le))
  · -- Nonempty tree: both names lie below `q`, so the input transports to `Fin q`.
    have hab := h.lists v hv
    have hqa : a < q := by simpa [unifList] using hab.1
    have hqb : b < q := by simpa [unifList] using hab.2
    have h' := oppositeInput_fin_of_lt h hqa hqb
    have key := route_ratio_le h' S past virtual report ha hq hdeg hspare hfloor hcap hpos
      hnegT hnegB hM
    rwa [finColor_opposite hqa hqb T l (lt_of_mem_l h) (lt_of_proper h.proper)]

end Endpoint.External.Route
