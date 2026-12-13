import Potts.Hardness.Levels
import Potts.Hardness.Assembly

/-!
# The logical multigraph of a MaxCut instance and its optimal score

CUT.md, "Histogram and Boolean labels", last paragraph, and "Amplification and a
rational threshold", first paragraph; 01 §5–6.

For an input graph `D` on a linearly ordered finite type `W`, the logical vertices are an
ordered pair of slots `(w, false), (w, true)` per input vertex and `z'` shared slots per
input edge. Each input edge `e = (w, w')` (with `w < w'`) carries, `k` times each:
`w₁` copies of the two looped doubled cliques on `(w, ·), shared(e)` and
`(w', ·), shared(e)`; `w₂` copies of the pair edges `(w,false)(w,true)` and
`(w',false)(w',true)`; `w₃` copies of loops at the four endpoint slots; and the two
positional edges `(w,b)(w',b)`. The score of a phase assignment is `k` times the sum of
the per-edge scores, hence at most `k (L m + γ |C(φ)|)`, where `C(φ)` is the cut given by
the labels of the endpoint pairs, and the maximum is `k (L m + γ MaxCut(D))`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

variable {W : Type*} [Fintype W] [LinearOrder W] (D : SimpleGraph W)

/-- Input edges, oriented increasingly. -/
abbrev InEdge : Type _ := {p : W × W // p.1 < p.2 ∧ D.Adj p.1 p.2}

/-- Logical vertices: endpoint-pair slots and shared slots. -/
abbrev LVert (z' : ℕ) : Type _ := (W × Bool) ⊕ (InEdge D × Fin z')

/-- Kinds of logical edges in the gadget of one input edge: clique edges (side, two clique
slots, copy), pair edges (side, copy), loops (side, slot, copy), positional edges. -/
abbrev Kind (z' w₁ w₂ w₃ : ℕ) : Type :=
  (Bool × (Bool ⊕ Fin z') × (Bool ⊕ Fin z') × Fin w₁) ⊕ (Bool × Fin w₂) ⊕
    (Bool × Bool × Fin w₃) ⊕ Bool

/-- Logical edges: an input edge, a kind and one of `k` amplification copies. -/
abbrev LEdge (z' k w₁ w₂ w₃ : ℕ) : Type _ := InEdge D × Kind z' w₁ w₂ w₃ × Fin k

variable {D}

/-- The endpoint of an input edge on side `j`. -/
def endpoint (e : InEdge D) (j : Bool) : W := if j then e.1.2 else e.1.1

/-- The clique slots of the input edge `e` on side `j`. -/
def slot {z' : ℕ} (e : InEdge D) (j : Bool) : Bool ⊕ Fin z' → LVert D z'
  | .inl b => .inl (endpoint e j, b)
  | .inr i => .inr (e, i)

/-- Ends of a logical edge of a given kind in the gadget of the input edge `e`. -/
def kindEnds {z' w₁ w₂ w₃ : ℕ} (e : InEdge D) : Kind z' w₁ w₂ w₃ → LVert D z' × LVert D z'
  | .inl (j, α, β, _) => (slot e j α, slot e j β)
  | .inr (.inl (j, _)) => (.inl (endpoint e j, false), .inl (endpoint e j, true))
  | .inr (.inr (.inl (j, b, _))) => (.inl (endpoint e j, b), .inl (endpoint e j, b))
  | .inr (.inr (.inr b)) => (.inl (e.1.1, b), .inl (e.1.2, b))

variable (D)

/-- The logical multigraph of the reduction. -/
def lends (z' k w₁ w₂ w₃ : ℕ) : LEdge D z' k w₁ w₂ w₃ → LVert D z' × LVert D z' :=
  fun ℓ => kindEnds ℓ.1 ℓ.2.1

/-- The cut read off a phase assignment: the label of each endpoint pair. -/
def cutOf {n z' : ℕ} (φ : LVert D z' → Fin n) (w : W) : Bool :=
  label (φ (.inl (w, false))) (φ (.inl (w, true)))

theorem card_InEdge : Fintype.card (InEdge D) = #D.edgeFinset := by
  rw [SimpleGraph.edgeFinset_card]
  refine Fintype.card_of_bijective
    (f := fun p : InEdge D => (⟨s(p.1.1, p.1.2), p.2.2⟩ : D.edgeSet)) ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, hab, hadj⟩ ⟨⟨c, d⟩, hcd, hcd'⟩ h
    have h' : s(a, b) = s(c, d) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    dsimp only at hab hcd
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · rw [h1, h2] at hab
      exact absurd (hab.trans hcd) (lt_irrefl _)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact ⟨⟨(a, b), hab, he⟩, rfl⟩
      · exact absurd rfl (D.ne_of_adj he)
      · refine ⟨⟨(b, a), hab, he.symm⟩, ?_⟩
        simp [Sym2.eq_swap]

theorem card_LVert (z' : ℕ) :
    Fintype.card (LVert D z') = 2 * Fintype.card W + z' * #D.edgeFinset := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    card_InEdge]
  ring

omit [LinearOrder W] in
/-- Without isolated vertices, `|W| ≤ 2 m`. -/
theorem card_le_two_mul_edges (hiso : ∀ w, 0 < D.degree w) :
    Fintype.card W ≤ 2 * #D.edgeFinset := by
  calc Fintype.card W = ∑ _w : W, 1 := by simp
    _ ≤ ∑ w, D.degree w := Finset.sum_le_sum fun w _ => hiso w
    _ = 2 * #D.edgeFinset := D.sum_degrees_eq_twice_card_edges

/-- The input edges whose gadget can touch the logical vertex `v`. -/
def touchSet {z' : ℕ} : LVert D z' → Finset (InEdge D)
  | .inl (w, _) => univ.filter fun e => e.1.1 = w ∨ e.1.2 = w
  | .inr (e, _) => {e}

theorem card_touchSet_le {d₀ : ℕ} (hdeg : ∀ w, D.degree w ≤ d₀) {z' : ℕ} (v : LVert D z') :
    #(touchSet D v) ≤ d₀ + 1 := by
  rcases v with ⟨w, b⟩ | ⟨e, i⟩
  · simp only [touchSet]
    have : #(univ.filter fun e : InEdge D => e.1.1 = w ∨ e.1.2 = w) ≤ D.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun e => if e.1.1 = w then e.1.2 else e.1.1) ?_ ?_
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        by_cases h1 : e.1.1 = w
        · simp only [h1, if_true]; rw [← h1]; exact e.2.2
        · simp only [h1, if_false]
          have h2 : e.1.2 = w := he.resolve_left h1
          rw [← h2]; exact e.2.2.symm
      · intro e he e' he' heq
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
        have lt1 := e.2.1
        have lt2 := e'.2.1
        apply Subtype.ext
        apply Prod.ext
        · by_cases h1 : e.1.1 = w <;> by_cases h2 : e'.1.1 = w <;>
            simp only [h1, h2, if_true, if_false] at heq
          · rw [h1, h2]
          · have := he'.resolve_left h2; rw [heq] at lt1; rw [h1] at lt1
            rw [this] at lt2; exact absurd (lt1.trans lt2) (lt_irrefl _)
          · have := he.resolve_left h1; rw [← heq] at lt2; rw [h2] at lt2
            rw [this] at lt1; exact absurd (lt1.trans lt2) (lt_irrefl _)
          · exact heq
        · by_cases h1 : e.1.1 = w <;> by_cases h2 : e'.1.1 = w <;>
            simp only [h1, h2, if_true, if_false] at heq
          · exact heq
          · have := he'.resolve_left h2; rw [heq] at lt1; rw [h1] at lt1
            rw [this] at lt2; exact absurd (lt1.trans lt2) (lt_irrefl _)
          · have := he.resolve_left h1; rw [← heq] at lt2; rw [h2] at lt2
            rw [this] at lt1; exact absurd (lt1.trans lt2) (lt_irrefl _)
          · rw [he.resolve_left h1, he'.resolve_left h2]
    exact this.trans ((hdeg w).trans (Nat.le_succ d₀))
  · simp [touchSet]

theorem mem_touchSet_endpoint {z' : ℕ} (e : InEdge D) (j b : Bool) :
    e ∈ touchSet D (z' := z') (.inl (endpoint e j, b)) := by
  cases j <;> simp [touchSet, endpoint]

theorem mem_touchSet_slot {z' : ℕ} (e : InEdge D) (j : Bool) (α : Bool ⊕ Fin z') :
    e ∈ touchSet D (slot e j α) := by
  rcases α with b | i
  · exact mem_touchSet_endpoint D e j b
  · simp [slot, touchSet]

theorem mem_touchSet_kindEnds {z' w₁ w₂ w₃ : ℕ} (e : InEdge D) (κ : Kind z' w₁ w₂ w₃) :
    e ∈ touchSet D (kindEnds e κ).1 ∧ e ∈ touchSet D (kindEnds e κ).2 := by
  rcases κ with ⟨j, α, β, _⟩ | ⟨j, _⟩ | ⟨j, b, _⟩ | b
  · exact ⟨mem_touchSet_slot D e j α, mem_touchSet_slot D e j β⟩
  · exact ⟨mem_touchSet_endpoint D e j false, mem_touchSet_endpoint D e j true⟩
  · exact ⟨mem_touchSet_endpoint D e j b, mem_touchSet_endpoint D e j b⟩
  · exact ⟨mem_touchSet_endpoint D e false b, mem_touchSet_endpoint D e true b⟩

/-- Logical degrees are bounded by a constant depending only on `d₀`, the kinds and `k`. -/
theorem ldeg_lends_le {d₀ : ℕ} (hdeg : ∀ w, D.degree w ≤ d₀) (z' k w₁ w₂ w₃ : ℕ)
    (v : LVert D z') :
    ldeg (lends D z' k w₁ w₂ w₃) v ≤ 2 * (d₀ + 1) * Fintype.card (Kind z' w₁ w₂ w₃) * k := by
  unfold ldeg
  rw [Fintype.card_subtype]
  have hsub : (univ.filter fun i : LEdge D z' k w₁ w₂ w₃ × Bool =>
      owner (lends D z' k w₁ w₂ w₃) i = v) ⊆
      (touchSet D v ×ˢ (univ : Finset (Kind z' w₁ w₂ w₃ × Fin k))) ×ˢ (univ : Finset Bool) := by
    rintro ⟨⟨e, κ, c⟩, b⟩ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    have := mem_touchSet_kindEnds D e κ
    unfold owner lends at hi
    cases b
    · simp only [Bool.false_eq_true, if_false] at hi; rw [← hi]; exact this.1
    · simp only [if_true] at hi; rw [← hi]; exact this.2
  refine (Finset.card_le_card hsub).trans ?_
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  have := card_touchSet_le D hdeg v
  calc #(touchSet D v) * (Fintype.card (Kind z' w₁ w₂ w₃) * k) * 2
      ≤ (d₀ + 1) * (Fintype.card (Kind z' w₁ w₂ w₃) * k) * 2 := by gcongr
    _ = 2 * (d₀ + 1) * Fintype.card (Kind z' w₁ w₂ w₃) * k := by ring

/-- Cut sizes counted over the oriented input edges. -/
theorem cutSize_eq (S : W → Bool) :
    cutSize D S = #{e : InEdge D | S e.1.1 ≠ S e.1.2} := by
  unfold cutSize
  symm
  refine Finset.card_bij (fun e _ => s(e.1.1, e.1.2)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨e.2.2, ?_⟩
    simp [monoB, he]
  · rintro ⟨⟨a, b⟩, hab, _⟩ _ ⟨⟨c, d⟩, hcd, _⟩ _ h
    simp only [Sym2.eq_iff] at h
    dsimp only at hab hcd
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · rw [h1, h2] at hab
      exact absurd (hab.trans hcd) (lt_irrefl _)
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨he, hm⟩ := he
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeSet] at he
      simp only [monoB, Sym2.lift_mk, decide_eq_false_iff_not] at hm
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact ⟨⟨(a, b), hab, he⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩
      · exact absurd rfl (D.ne_of_adj he)
      · refine ⟨⟨(b, a), hab, he.symm⟩, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm hm⟩
        · simp [Sym2.eq_swap]

omit [Fintype W] in
theorem slot_eq_slotVec {n z' : ℕ} (φ : LVert D z' → Fin n) (e : InEdge D) (j : Bool)
    (α : Bool ⊕ Fin z') :
    φ (slot e j α) = slotVec (φ (.inl (endpoint e j, false))) (φ (.inl (endpoint e j, true)))
      (fun i => φ (.inr (e, i))) α := by
  rcases α with b | i
  · cases b <;> rfl
  · rfl

omit [LinearOrder W] in
theorem cutSize_le_maxCut (S : W → Bool) : cutSize D S ≤ maxCut D := by
  unfold maxCut
  exact Finset.le_sup (f := cutSize D) (by simp)

theorem exists_cutSize_eq_maxCut : ∃ S, cutSize D S = maxCut D := by
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (W → Bool))
    Finset.univ_nonempty (cutSize D)
  refine ⟨S, ?_⟩
  unfold maxCut
  convert hS.symm

omit [Fintype W] in
/-- The score of the gadget of one input edge. -/
theorem sum_kindEnds {n z' w₁ w₂ w₃ : ℕ} (A : Fin n → Fin n → ℝ) (φ : LVert D z' → Fin n)
    (e : InEdge D) :
    ∑ κ : Kind z' w₁ w₂ w₃, A (φ (kindEnds e κ).1) (φ (kindEnds e κ).2) =
      edgeScore A w₁ w₂ w₃ (φ (.inl (e.1.1, false))) (φ (.inl (e.1.1, true)))
        (φ (.inl (e.1.2, false))) (φ (.inl (e.1.2, true))) (fun i => φ (.inr (e, i))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, kindEnds, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool, slot_eq_slotVec]
  try simp only [endpoint, if_true, Bool.false_eq_true, if_false]
  unfold edgeScore cliqueScore
  simp only [mul_add, Finset.mul_sum]
  ring

/-- The score of the logical multigraph is `k` times the sum of the per-edge scores. -/
theorem lscore_lends {n : ℕ} (A : Fin n → Fin n → ℝ) (z' k w₁ w₂ w₃ : ℕ)
    (φ : LVert D z' → Fin n) :
    lscore A (lends D z' k w₁ w₂ w₃) φ =
      k * ∑ e : InEdge D, edgeScore A w₁ w₂ w₃
        (φ (.inl (e.1.1, false))) (φ (.inl (e.1.1, true)))
        (φ (.inl (e.1.2, false))) (φ (.inl (e.1.2, true))) (fun i => φ (.inr (e, i))) := by
  unfold lscore lends
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_kindEnds D A φ e

/-- (10) amplified: the score is at most `k (L m + γ |C(φ)|)` and the maximum is
`k (L m + γ MaxCut(D))`. -/
theorem lscore_lends_bounds {n : ℕ} (A : Fin n → Fin n → ℝ) {z' k w₁ w₂ w₃ : ℕ} {L γ : ℝ}
    {s₀ t₀ : Fin n} {c₀ : Fin z' → Fin n} (hγ : 0 < γ)
    (hup : ∀ (s t u v : Fin n) (c : Fin z' → Fin n),
      edgeScore A w₁ w₂ w₃ s t u v c ≤ L + if label s t = label u v then 0 else γ)
    (h₁ : edgeScore A w₁ w₂ w₃ s₀ t₀ s₀ t₀ c₀ = L)
    (h₂ : edgeScore A w₁ w₂ w₃ t₀ s₀ t₀ s₀ c₀ = L)
    (h₃ : edgeScore A w₁ w₂ w₃ s₀ t₀ t₀ s₀ c₀ = L + γ)
    (h₄ : edgeScore A w₁ w₂ w₃ t₀ s₀ s₀ t₀ c₀ = L + γ) :
    (∀ φ, lscore A (lends D z' k w₁ w₂ w₃) φ ≤
        k * (L * #D.edgeFinset + γ * cutSize D (cutOf D φ))) ∧
      (∀ φ, lscore A (lends D z' k w₁ w₂ w₃) φ ≤ k * (L * #D.edgeFinset + γ * maxCut D)) ∧
      ∃ φ, lscore A (lends D z' k w₁ w₂ w₃) φ = k * (L * #D.edgeFinset + γ * maxCut D) := by
  have hsum : ∀ P : InEdge D → Prop, ∀ [DecidablePred P],
      ∑ e : InEdge D, (L + if P e then γ else 0) =
        L * #D.edgeFinset + γ * #{e : InEdge D | P e} := by
    intro P _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_InEdge,
      nsmul_eq_mul, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul]
    ring
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcut : ∀ φ : LVert D z' → Fin n, lscore A (lends D z' k w₁ w₂ w₃) φ ≤
      k * (L * #D.edgeFinset + γ * cutSize D (cutOf D φ)) := by
    intro φ
    rw [lscore_lends, cutSize_eq]
    apply mul_le_mul_of_nonneg_left _ hk
    rw [← hsum (fun e => cutOf D φ e.1.1 ≠ cutOf D φ e.1.2)]
    refine Finset.sum_le_sum fun e _ => ?_
    refine (hup _ _ _ _ _).trans (le_of_eq ?_)
    simp only [cutOf]
    by_cases h : label (φ (.inl (e.1.1, false))) (φ (.inl (e.1.1, true))) =
        label (φ (.inl (e.1.2, false))) (φ (.inl (e.1.2, true)))
    · simp [h]
    · simp [h]
  refine ⟨hcut, fun φ => (hcut φ).trans ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hk
    have : (cutSize D (cutOf D φ) : ℝ) ≤ maxCut D := by
      exact_mod_cast cutSize_le_maxCut D (cutOf D φ)
    nlinarith
  · obtain ⟨S, hS⟩ := exists_cutSize_eq_maxCut D
    let φ : LVert D z' → Fin n := fun v => match v with
      | .inl (w, b) => if S w then (if b then s₀ else t₀) else (if b then t₀ else s₀)
      | .inr (_, i) => c₀ i
    refine ⟨φ, ?_⟩
    rw [lscore_lends, ← hS, cutSize_eq,
      ← hsum (fun e => S e.1.1 ≠ S e.1.2)]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have hc : (fun i => φ (.inr (e, i))) = c₀ := rfl
    rw [hc]
    simp only [φ]
    cases h1 : S e.1.1 <;> cases h2 : S e.1.2 <;> simp [h₁, h₂, h₃, h₄]

end

end Potts.Hardness
