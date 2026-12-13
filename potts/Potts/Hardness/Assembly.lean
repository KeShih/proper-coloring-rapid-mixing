import Potts.Hardness.Defs

/-!
# Gadget assembly: the physical graph of a logical multigraph

CUT.md, "Physical graph and score", first paragraph; 01 §5, first paragraph; PORTS.md §5,
last paragraph.

A logical multigraph is a map `ends : E → Λ × Λ` (loops and parallel edges allowed).
Its incidences are `E × Bool`; the incidence `(ℓ, b)` belongs to the logical vertex
`owner ends (ℓ, b)` and its partner is `(ℓ, !b)`. Every logical vertex `v` receives a copy
of the deficient gadget `H_{deg v}`, and its incidences are numbered by `incEquiv`. The
incidence numbered `j` at `v` owns the port pair `(L j, R j)` of that copy. For every
logical edge we join the two left ports and the two right ports of its two incidences.

Facts proved here, under `deg v ≤ M` for all `v`: ports are injective (so the new edges
form a matching, also on loops); the physical graph is triangle-free (a triangle cannot
use two matching edges, nor one matching edge and two gadget edges because marked
vertices are at distance at least three, nor three gadget edges because `G_*` is
bipartite) and `Δ`-regular (every marked vertex lost exactly one edge and gains exactly
one). Simplicity is built into `SimpleGraph`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

variable {Λ E : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]

/-- The logical vertex owning the incidence `i`. -/
def owner (ends : E → Λ × Λ) (i : E × Bool) : Λ :=
  if i.2 then (ends i.1).2 else (ends i.1).1

/-- The other incidence of the same logical edge. -/
def partner (i : E × Bool) : E × Bool := (i.1, !i.2)

/-- Logical degree (loops count twice). -/
def ldeg (ends : E → Λ × Λ) (v : Λ) : ℕ :=
  Fintype.card {i : E × Bool // owner ends i = v}

/-- A fixed numbering of the incidences at every logical vertex. -/
def incEquiv (ends : E → Λ × Λ) : E × Bool ≃ Σ v : Λ, Fin (ldeg ends v) :=
  (Equiv.sigmaFiberEquiv (owner ends)).symm.trans
    (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

omit [Fintype Λ] [DecidableEq E] in
theorem incEquiv_fst (ends : E → Λ × Λ) (i : E × Bool) :
    (incEquiv ends i).1 = owner ends i := rfl

/-- The logical score `Σ_ℓ A(φ(ends ℓ).1, φ(ends ℓ).2)` of a phase assignment. -/
def lscore {n : ℕ} (A : Fin n → Fin n → ℝ) (ends : E → Λ × Λ) (φ : Λ → Fin n) : ℝ :=
  ∑ ℓ, A (φ (ends ℓ).1) (φ (ends ℓ).2)

namespace Gadgets

variable {Δ M : ℕ} (Γ : Gadgets Δ M)

/-- The physical vertex of the port numbered `p.2` at the logical vertex `p.1`, on the
side `σ` (`false` = left, `true` = right). -/
def sitePort (ends : E → Λ × Λ) (p : Σ v : Λ, Fin (ldeg ends v)) (σ : Bool) :
    Λ × Fin Γ.g :=
  (p.1, mark (Γ.L (ldeg ends p.1)) (Γ.R (ldeg ends p.1)) (p.2, σ))

/-- The physical port of the incidence `i` on the side `σ`. -/
def port (ends : E → Λ × Λ) (i : E × Bool) (σ : Bool) : Λ × Fin Γ.g :=
  Γ.sitePort ends (incEquiv ends i) σ

/-- Gadget edges inside each copy, and the new edges joining partner ports. -/
def physRel (ends : E → Λ × Λ) (p p' : Λ × Fin Γ.g) : Prop :=
  (p.1 = p'.1 ∧ (Γ.gadget (ldeg ends p.1)).Adj p.2 p'.2) ∨
    ∃ i σ, p = Γ.port ends i σ ∧ p' = Γ.port ends (partner i) σ

/-- The physical graph `H(D)` assembled from gadgets along the logical multigraph. -/
def phys (ends : E → Λ × Λ) : SimpleGraph (Λ × Fin Γ.g) :=
  SimpleGraph.fromRel (Γ.physRel ends)

theorem gadget_le (m : ℕ) : Γ.gadget m ≤ Γ.G := by
  unfold Gadgets.gadget cut
  exact SimpleGraph.deleteEdges_le _

theorem gadget_cliqueFree (m : ℕ) : (Γ.gadget m).CliqueFree 3 :=
  SimpleGraph.CliqueFree.anti (Γ.gadget_le m) (Γ.bipartite.cliqueFree (by norm_num))

/-- The two marks of one tuple edge are adjacent in `G_*`. -/
theorem G_adj_mark {m : ℕ} (hm : m ≤ M) (u : Fin m) (σ : Bool) :
    Γ.G.Adj (mark (Γ.L m) (Γ.R m) (u, σ)) (mark (Γ.L m) (Γ.R m) (u, !σ)) := by
  cases σ
  · exact Γ.adj m hm u
  · exact (Γ.adj m hm u).symm

/-- Neighbourhood of a marked vertex in the deficient copy. -/
theorem gadget_neighborFinset_mark {m : ℕ} (hm : m ≤ M) (u : Fin m) (σ : Bool) :
    (Γ.gadget m).neighborFinset (mark (Γ.L m) (Γ.R m) (u, σ)) =
      (Γ.G.neighborFinset (mark (Γ.L m) (Γ.R m) (u, σ))).erase
        (mark (Γ.L m) (Γ.R m) (u, !σ)) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
  simp only [Gadgets.gadget, cut, SimpleGraph.deleteEdges_adj, Set.mem_range, not_exists]
  constructor
  · rintro ⟨hadj, hnot⟩
    refine ⟨?_, hadj⟩
    rintro rfl
    apply hnot u
    cases σ
    · rfl
    · exact Sym2.eq_swap
  · rintro ⟨hne, hadj⟩
    refine ⟨hadj, fun u' hu' => hne ?_⟩
    rw [Sym2.eq_iff] at hu'
    rcases hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h := Γ.mark_injective m hm
        (show mark (Γ.L m) (Γ.R m) (u', false) = mark (Γ.L m) (Γ.R m) (u, σ) from h1)
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact h2.symm
    · have h := Γ.mark_injective m hm
        (show mark (Γ.L m) (Γ.R m) (u', true) = mark (Γ.L m) (Γ.R m) (u, σ) from h2)
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact h1.symm

/-- Neighbourhood of an unmarked vertex in the deficient copy. -/
theorem gadget_neighborFinset_of_not_mark {m : ℕ} (a : Fin Γ.g)
    (ha : a ∉ Set.range (mark (Γ.L m) (Γ.R m))) :
    (Γ.gadget m).neighborFinset a = Γ.G.neighborFinset a := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset]
  simp only [Gadgets.gadget, cut, SimpleGraph.deleteEdges_adj, Set.mem_range, not_exists,
    and_iff_left_iff_imp]
  intro _ u hu
  rw [Sym2.eq_iff] at hu
  rcases hu with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact ha ⟨(u, false), h1⟩
  · exact ha ⟨(u, true), h2⟩

/-- Every marked vertex lost exactly one edge. -/
theorem degree_gadget {m : ℕ} (hm : m ≤ M) (a : Fin Γ.g) :
    (Γ.gadget m).degree a + (if a ∈ Set.range (mark (Γ.L m) (Γ.R m)) then 1 else 0) = Δ := by
  have hG : Γ.G.degree a = Δ := Γ.regular a
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hG ⊢
  split_ifs with ha
  · obtain ⟨⟨u, σ⟩, rfl⟩ := ha
    rw [Γ.gadget_neighborFinset_mark hm u σ, Finset.card_erase_add_one, hG]
    rw [SimpleGraph.mem_neighborFinset]
    exact Γ.G_adj_mark hm u σ
  · rw [Γ.gadget_neighborFinset_of_not_mark a ha, add_zero, hG]

variable {ends : E → Λ × Λ}

omit [Fintype Λ] [DecidableEq E] in
theorem sitePort_injective (hdeg : ∀ v, ldeg ends v ≤ M) :
    Function.Injective (fun p : (Σ v : Λ, Fin (ldeg ends v)) × Bool => Γ.sitePort ends p.1 p.2) := by
  rintro ⟨⟨v, j⟩, σ⟩ ⟨⟨v', j'⟩, σ'⟩ h
  simp only [sitePort, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have h' := Γ.mark_injective _ (hdeg v) h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rfl

omit [Fintype Λ] [DecidableEq E] in
/-- Ports are injective: the new edges form a matching. -/
theorem port_injective (hdeg : ∀ v, ldeg ends v ≤ M) :
    Function.Injective (fun p : (E × Bool) × Bool => Γ.port ends p.1 p.2) := by
  rintro ⟨i, σ⟩ ⟨i', σ'⟩ h
  have h' := Γ.sitePort_injective hdeg (a₁ := (incEquiv ends i, σ))
    (a₂ := (incEquiv ends i', σ')) h
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
  rw [h'.1, h'.2]

omit [Fintype Λ] [DecidableEq E] in
theorem phys_adj_iff (p p' : Λ × Fin Γ.g) :
    (Γ.phys ends).Adj p p' ↔ p ≠ p' ∧ (Γ.physRel ends p p' ∨ Γ.physRel ends p' p) :=
  SimpleGraph.fromRel_adj _ _ _

omit [Fintype E] [DecidableEq E] in
theorem partner_partner (i : E × Bool) : partner (partner i) = i := by
  simp [partner]

omit [Fintype E] [DecidableEq E] in
theorem partner_ne (i : E × Bool) : partner i ≠ i := by
  obtain ⟨ℓ, b⟩ := i
  cases b <;> simp [partner]

omit [Fintype Λ] [DecidableEq E] in
/-- A marked vertex of a copy is the `.2` of a site port of that copy. -/
theorem sitePort_mem_range (x : Σ v : Λ, Fin (ldeg ends v)) (σ : Bool) :
    (Γ.sitePort ends x σ).2 ∈ Set.range (mark (Γ.L (ldeg ends (Γ.sitePort ends x σ).1))
      (Γ.R (ldeg ends (Γ.sitePort ends x σ).1))) :=
  ⟨(x.2, σ), rfl⟩

omit [Fintype Λ] [DecidableEq E] in
/-- Two distinct site ports of the same copy are non-adjacent and have no common
neighbour in the copy. -/
theorem sitePort_far (hdeg : ∀ v, ldeg ends v ≤ M) (x y : Σ v : Λ, Fin (ldeg ends v))
    (σ τ : Bool) (hne : (x, σ) ≠ (y, τ)) (hv : x.1 = y.1) :
    ¬ (Γ.gadget (ldeg ends x.1)).Adj (Γ.sitePort ends x σ).2 (Γ.sitePort ends y τ).2 ∧
      ∀ w, ¬ ((Γ.gadget (ldeg ends x.1)).Adj (Γ.sitePort ends x σ).2 w ∧
        (Γ.gadget (ldeg ends x.1)).Adj w (Γ.sitePort ends y τ).2) := by
  obtain ⟨v, j⟩ := x
  obtain ⟨v', j'⟩ := y
  simp only at hv
  subst hv
  have hne' : (j, σ) ≠ (j', τ) := by
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hne rfl
  exact Γ.far _ (hdeg v) _ _ hne'

omit [Fintype Λ] [DecidableEq E] in
/-- The two ends of a new edge, if in the same copy, are non-adjacent there and have no
common neighbour there. -/
theorem port_far (hdeg : ∀ v, ldeg ends v ≤ M) (i : E × Bool) (σ : Bool)
    (hv : (Γ.port ends i σ).1 = (Γ.port ends (partner i) σ).1) :
    ¬ (Γ.gadget (ldeg ends (Γ.port ends i σ).1)).Adj (Γ.port ends i σ).2
        (Γ.port ends (partner i) σ).2 ∧
      ∀ w, ¬ ((Γ.gadget (ldeg ends (Γ.port ends i σ).1)).Adj (Γ.port ends i σ).2 w ∧
        (Γ.gadget (ldeg ends (Γ.port ends i σ).1)).Adj w (Γ.port ends (partner i) σ).2) := by
  refine Γ.sitePort_far hdeg (incEquiv ends i) (incEquiv ends (partner i)) σ σ ?_ hv
  intro h
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, and_true] at h
  exact partner_ne i h.symm

omit [Fintype Λ] [DecidableEq E] in
/-- The new-edge relation: `p` and `p'` are partner ports on the same side. -/
theorem newRel_symm {p p' : Λ × Fin Γ.g}
    (h : ∃ i σ, p = Γ.port ends i σ ∧ p' = Γ.port ends (partner i) σ) :
    ∃ i σ, p' = Γ.port ends i σ ∧ p = Γ.port ends (partner i) σ := by
  obtain ⟨i, σ, h1, h2⟩ := h
  exact ⟨partner i, σ, h2, by rw [partner_partner]; exact h1⟩

omit [Fintype Λ] [DecidableEq E] in
/-- Every vertex has at most one new neighbour. -/
theorem newRel_unique (hdeg : ∀ v, ldeg ends v ≤ M) {p q q' : Λ × Fin Γ.g}
    (h : ∃ i σ, p = Γ.port ends i σ ∧ q = Γ.port ends (partner i) σ)
    (h' : ∃ i σ, p = Γ.port ends i σ ∧ q' = Γ.port ends (partner i) σ) : q = q' := by
  obtain ⟨i, σ, rfl, rfl⟩ := h
  obtain ⟨i', σ', h1, rfl⟩ := h'
  have h2 := Γ.port_injective hdeg (a₁ := (i, σ)) (a₂ := (i', σ')) h1
  simp only [Prod.mk.injEq] at h2
  rw [h2.1, h2.2]

omit [Fintype Λ] [DecidableEq E] in
/-- The ends of a new edge, if in the same copy, are non-adjacent there and have no
common neighbour there. -/
theorem newRel_far (hdeg : ∀ v, ldeg ends v ≤ M) {p p' : Λ × Fin Γ.g}
    (h : ∃ i σ, p = Γ.port ends i σ ∧ p' = Γ.port ends (partner i) σ) (hv : p.1 = p'.1) :
    ¬ (Γ.gadget (ldeg ends p.1)).Adj p.2 p'.2 ∧
      ∀ w, ¬ ((Γ.gadget (ldeg ends p.1)).Adj p.2 w ∧ (Γ.gadget (ldeg ends p.1)).Adj w p'.2) := by
  obtain ⟨i, σ, rfl, rfl⟩ := h
  exact Γ.port_far hdeg i σ hv

omit [Fintype Λ] [DecidableEq E] in
/-- The ends of a new edge are distinct. -/
theorem newRel_ne (hdeg : ∀ v, ldeg ends v ≤ M) {p p' : Λ × Fin Γ.g}
    (h : ∃ i σ, p = Γ.port ends i σ ∧ p' = Γ.port ends (partner i) σ) : p ≠ p' := by
  obtain ⟨i, σ, rfl, rfl⟩ := h
  intro h
  have h2 := Γ.port_injective hdeg (a₁ := (i, σ)) (a₂ := (partner i, σ)) h
  simp only [Prod.mk.injEq, and_true] at h2
  exact partner_ne i h2.symm

omit [Fintype Λ] [DecidableEq E] in
/-- Every physical edge is a gadget edge inside one copy or a new edge. -/
theorem phys_adj_cases {p p' : Λ × Fin Γ.g} (h : (Γ.phys ends).Adj p p') :
    (p.1 = p'.1 ∧ (Γ.gadget (ldeg ends p.1)).Adj p.2 p'.2) ∨
      ∃ i σ, p = Γ.port ends i σ ∧ p' = Γ.port ends (partner i) σ := by
  rw [phys_adj_iff] at h
  unfold physRel at h
  rcases h.2 with (h | h) | h
  · exact Or.inl h
  · exact Or.inr h
  · rcases h with ⟨h1, h2⟩ | h
    · left
      refine ⟨h1.symm, ?_⟩
      rw [← h1]
      exact h2.symm
    · exact Or.inr (Γ.newRel_symm h)

omit [Fintype Λ] [DecidableEq E] in
theorem phys_adj_of_gadget {v : Λ} {a b : Fin Γ.g} (h : (Γ.gadget (ldeg ends v)).Adj a b) :
    (Γ.phys ends).Adj (v, a) (v, b) := by
  rw [phys_adj_iff]
  refine ⟨fun h' => h.ne (congrArg Prod.snd h'), Or.inl (Or.inl ⟨rfl, h⟩)⟩

omit [Fintype Λ] [DecidableEq E] in
theorem phys_adj_of_new (hdeg : ∀ v, ldeg ends v ≤ M) {p p' : Λ × Fin Γ.g}
    (h : ∃ i σ, p = Γ.port ends i σ ∧ p' = Γ.port ends (partner i) σ) :
    (Γ.phys ends).Adj p p' := by
  rw [phys_adj_iff]
  exact ⟨Γ.newRel_ne hdeg h, Or.inl (Or.inr h)⟩

omit [Fintype Λ] [DecidableEq E] in
/-- No triangle consists of one new edge and two gadget edges. -/
theorem not_new_gadget_gadget (hdeg : ∀ v, ldeg ends v ≤ M) {p p' w : Λ × Fin Γ.g}
    (h : ∃ i σ, p = Γ.port ends i σ ∧ p' = Γ.port ends (partner i) σ)
    (hpw : p.1 = w.1 ∧ (Γ.gadget (ldeg ends p.1)).Adj p.2 w.2)
    (hp'w : p'.1 = w.1 ∧ (Γ.gadget (ldeg ends p'.1)).Adj p'.2 w.2) : False := by
  have hv : p.1 = p'.1 := hpw.1.trans hp'w.1.symm
  have h2 := hp'w.2
  rw [← hv] at h2
  exact (Γ.newRel_far hdeg h hv).2 w.2 ⟨hpw.2, h2.symm⟩

omit [Fintype Λ] [DecidableEq E] in
theorem gadgetRel_symm {p p' : Λ × Fin Γ.g}
    (h : p.1 = p'.1 ∧ (Γ.gadget (ldeg ends p.1)).Adj p.2 p'.2) :
    p'.1 = p.1 ∧ (Γ.gadget (ldeg ends p'.1)).Adj p'.2 p.2 := by
  refine ⟨h.1.symm, ?_⟩
  rw [← h.1]
  exact h.2.symm

omit [Fintype Λ] [DecidableEq E] in
/-- The physical graph is triangle-free. -/
theorem phys_cliqueFree (hdeg : ∀ v, ldeg ends v ≤ M) : (Γ.phys ends).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  rcases Γ.phys_adj_cases hab with gab | nab <;>
    rcases Γ.phys_adj_cases hac with gac | nac <;>
    rcases Γ.phys_adj_cases hbc with gbc | nbc
  · -- three gadget edges: a triangle inside one copy
    have hb : b.1 = a.1 := gab.1.symm
    have h3 := gbc.2
    rw [hb] at h3
    exact Γ.gadget_cliqueFree (ldeg ends a.1) {a.2, b.2, c.2}
      (SimpleGraph.is3Clique_triple_iff.2 ⟨gab.2, gac.2, h3⟩)
  · exact Γ.not_new_gadget_gadget hdeg nbc (Γ.gadgetRel_symm gab) (Γ.gadgetRel_symm gac)
  · exact Γ.not_new_gadget_gadget hdeg nac gab (Γ.gadgetRel_symm gbc)
  · exact hab.ne (Γ.newRel_unique hdeg (Γ.newRel_symm nac) (Γ.newRel_symm nbc))
  · exact Γ.not_new_gadget_gadget hdeg nab gac gbc
  · exact hac.ne (Γ.newRel_unique hdeg (Γ.newRel_symm nab) nbc)
  · exact hbc.ne (Γ.newRel_unique hdeg nab nac)
  · exact hbc.ne (Γ.newRel_unique hdeg nab nac)

omit [DecidableEq E] in
/-- The neighbourhood of a physical vertex: its copy-neighbours and its new neighbours. -/
theorem phys_neighborFinset (hdeg : ∀ v, ldeg ends v ≤ M) (v : Λ) (a : Fin Γ.g) :
    (Γ.phys ends).neighborFinset (v, a) =
      ((Γ.gadget (ldeg ends v)).neighborFinset a).image (Prod.mk v) ∪
        univ.filter (fun q => ∃ i σ, (v, a) = Γ.port ends i σ ∧ q = Γ.port ends (partner i) σ) := by
  ext q
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases Γ.phys_adj_cases h with ⟨h1, h2⟩ | h
    · left
      obtain ⟨w, b⟩ := q
      simp only at h1 h2
      subst h1
      exact ⟨b, h2, rfl⟩
    · exact Or.inr h
  · rintro (⟨b, hb, rfl⟩ | h)
    · exact Γ.phys_adj_of_gadget hb
    · exact Γ.phys_adj_of_new hdeg h

omit [DecidableEq E] in
/-- The number of new neighbours of a physical vertex. -/
theorem card_newNeighbors (hdeg : ∀ v, ldeg ends v ≤ M) (v : Λ) (a : Fin Γ.g) :
    #(univ.filter (fun q => ∃ i σ, (v, a) = Γ.port ends i σ ∧ q = Γ.port ends (partner i) σ)) =
      if a ∈ Set.range (mark (Γ.L (ldeg ends v)) (Γ.R (ldeg ends v))) then 1 else 0 := by
  split_ifs with ha
  · obtain ⟨⟨j, σ⟩, rfl⟩ := ha
    rw [Finset.card_eq_one]
    refine ⟨Γ.port ends (partner ((incEquiv ends).symm ⟨v, j⟩)) σ, ?_⟩
    have hp : (v, mark (Γ.L (ldeg ends v)) (Γ.R (ldeg ends v)) (j, σ)) =
        Γ.port ends ((incEquiv ends).symm ⟨v, j⟩) σ := by
      simp only [port, Equiv.apply_symm_apply]
      rfl
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, τ, h1, rfl⟩
      have h2 := Γ.port_injective hdeg (a₁ := (i, τ))
        (a₂ := ((incEquiv ends).symm ⟨v, j⟩, σ)) (h1.symm.trans hp)
      simp only [Prod.mk.injEq] at h2
      rw [h2.1, h2.2]
    · rintro rfl
      exact ⟨_, σ, hp, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro q - ⟨i, σ, h, -⟩
    apply ha
    have hr := Γ.sitePort_mem_range (incEquiv ends i) σ
    rw [show Γ.sitePort ends (incEquiv ends i) σ = (v, a) from h.symm] at hr
    exact hr

omit [DecidableEq E] in
/-- The physical graph is `Δ`-regular. -/
theorem phys_regular (hdeg : ∀ v, ldeg ends v ≤ M) : (Γ.phys ends).IsRegularOfDegree Δ := by
  rintro ⟨v, a⟩
  have hdisj : Disjoint (((Γ.gadget (ldeg ends v)).neighborFinset a).image (Prod.mk v))
      (univ.filter (fun q => ∃ i σ, (v, a) = Γ.port ends i σ ∧
        q = Γ.port ends (partner i) σ)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hq1 hq2
    obtain ⟨b, hb, rfl⟩ := hq1
    exact (Γ.newRel_far hdeg hq2 rfl).1 hb
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Γ.phys_neighborFinset hdeg v a,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Prod.mk_right_injective v),
    SimpleGraph.card_neighborFinset_eq_degree, Γ.card_newNeighbors hdeg v a]
  exact Γ.degree_gadget (hdeg v) a

end Gadgets

end

end Potts.Hardness
