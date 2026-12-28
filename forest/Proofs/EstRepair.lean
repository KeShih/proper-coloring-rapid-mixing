import Proofs.EstReach
import Proofs.EstRank

/-!
# Est: Lemma 10.1 (`count:repair`), counting form

`exists_walk_family`: for a connected-or-not vertex set `C` closed under a symmetric,
irreflexive neighbourhood map `nb`, with `d_v ≤ ℓ_v` on `C` and a proper list coloring of `C`,
there is a family of at most `|C|` walks from `r` inside `C`, depending only on the graph, the
lists and `r`, such that every assignment has a successful walk in the family.

Proof as in the manuscript ("Choosing the walks"), with the existence-only simplification that
the greedy selection runs over *all* walks from `r` with at most `|C|` steps
(`EstRank.exists_graded_spanning_rowSpace`): the retained rows of length `≤ ℓ` span every row
of length `≤ ℓ`, and there are at most `|C|` of them because every row lies in `rowSpace C r`.
The prepending argument of the manuscript is only needed for a polynomial-time construction.
Some test fails by the target-color argument (`EstReach.exists_success`), so a retained test
fails; a shortest failing retained walk succeeds, since a failing proper prefix would force a
shorter retained test to fail.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est

variable {n : ℕ}

theorem rowOf_mem_rowSpace {nb : Fin n → Finset (Fin n)} (Lst : Fin n → Finset ℕ)
    {C : Finset (Fin n)} (hirr : ∀ i, i ∉ nb i) (hclos : ∀ v ∈ C, nb v ⊆ C) {r : Fin n}
    (hr : r ∈ C) {l : List (Fin n)} (hl : IsWalk nb C r l) :
    rowOf nb Lst r l ∈ rowSpace C r :=
  mem_rowSpace.mpr ⟨rowOf_fst_start nb Lst hirr r l,
    fun _ hi => rowOf_fst_notMem nb Lst hclos hr hl.1 hi⟩

/-- A linear functional vanishing on a spanning set vanishes on its span. -/
theorem eval_eq_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : V →ₗ[ℚ] ℚ)
    {s : Set V} (hs : ∀ v ∈ s, φ v = 0) {v : V} (hv : v ∈ Submodule.span ℚ s) : φ v = 0 := by
  have hle : Submodule.span ℚ s ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr (fun x hx => LinearMap.mem_ker.mpr (hs x hx))
  exact LinearMap.mem_ker.mp (hle hv)

/-- **Lemma 10.1, counting form.** -/
theorem exists_walk_family {nb : Fin n → Finset (Fin n)} {Lst : Fin n → Finset ℕ}
    {C : Finset (Fin n)} (hirr : ∀ i, i ∉ nb i)
    (hcard : ∀ v ∈ C, (nb v).card ≤ (Lst v).card) (hclos : ∀ v ∈ C, nb v ⊆ C)
    {r : Fin n} (hr : r ∈ C)
    (hcol : ∃ y : Fin n → ℕ, (∀ v ∈ C, y v ∈ Lst v) ∧ ∀ v ∈ C, ∀ j ∈ nb v, y v ≠ y j) :
    ∃ F : Finset (List (Fin n)), F.card ≤ C.card ∧ (∀ l ∈ F, IsWalk nb C r l) ∧
      ∀ X : Fin n → ℕ, ∃ l ∈ F, success nb Lst X r l := by
  obtain ⟨y, hyL, hyP⟩ := hcol
  set S := walksFrom nb C r C.card with hS
  have hSmem : ∀ l ∈ S, rowOf nb Lst r l ∈ rowSpace C r := fun l hl =>
    rowOf_mem_rowSpace Lst hirr hclos hr (mem_walksFrom.mp hl).2
  obtain ⟨T, hTS, hTcard, hspan⟩ :=
    exists_graded_spanning_rowSpace S List.length (rowOf nb Lst r) hr hSmem
  refine ⟨T, hTcard, fun l hl => (mem_walksFrom.mp (hTS hl)).2, fun X => ?_⟩
  -- the parity test of a walk in `C` is `evalX X (rowOf …) = 0`
  have htest : ∀ l, IsWalk nb C r l →
      (evalX X (rowOf nb Lst r l) = 0 ↔ blockedAt nb Lst (cfg X r l) (wend r l)) :=
    fun l hl => evalX_rowOf_eq_zero_iff nb Lst X r l (hcard _ (wend_mem hr hl.1))
  -- if a walk of `S` fails, a retained walk no longer than it fails
  have hret : ∀ p ∈ S, evalX X (rowOf nb Lst r p) ≠ 0 →
      ∃ t ∈ T, t.length ≤ p.length ∧ evalX X (rowOf nb Lst r t) ≠ 0 := by
    intro p hp hpf
    by_contra hcon
    push Not at hcon
    apply hpf
    refine eval_eq_zero_of_mem_span (evalX X) ?_ (hspan p.length p hp le_rfl)
    rintro v ⟨t, ht, rfl⟩
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at ht
    exact hcon t ht.1 ht.2
  -- a successful walk exists, hence a failing retained walk
  obtain ⟨lstar, hlen, hwstar, hsucc⟩ := exists_success hirr hclos hr hyL hyP X
  have hstarS : lstar ∈ S := mem_walksFrom.mpr ⟨le_of_lt hlen, hwstar⟩
  have hstarf : evalX X (rowOf nb Lst r lstar) ≠ 0 := fun h =>
    hsucc.2 ((htest lstar hwstar).mp h)
  obtain ⟨t0, ht0T, -, ht0f⟩ := hret lstar hstarS hstarf
  set G := T.filter (fun t => evalX X (rowOf nb Lst r t) ≠ 0) with hG
  have hGne : G.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨ht0T, ht0f⟩⟩
  obtain ⟨l0, hl0G, hmin⟩ := Finset.exists_min_image G List.length hGne
  have hl0T : l0 ∈ T := (Finset.mem_filter.mp hl0G).1
  have hl0f : evalX X (rowOf nb Lst r l0) ≠ 0 := (Finset.mem_filter.mp hl0G).2
  have hl0S : l0 ∈ S := hTS hl0T
  have hw0 : IsWalk nb C r l0 := (mem_walksFrom.mp hl0S).2
  refine ⟨l0, hl0T, ?_, fun h => hl0f ((htest l0 hw0).mpr h)⟩
  intro k hk
  have hwp : IsWalk nb C r (l0.take k) := isWalk_take hw0 k
  have hplen : (l0.take k).length = k := by
    rw [List.length_take]
    exact min_eq_left (le_of_lt hk)
  have hpS : l0.take k ∈ S := by
    refine mem_walksFrom.mpr ⟨?_, hwp⟩
    have := (mem_walksFrom.mp hl0S).1
    omega
  apply (htest _ hwp).mp
  by_contra hpf
  obtain ⟨t, htT, htlen, htf⟩ := hret _ hpS hpf
  have htG : t ∈ G := Finset.mem_filter.mpr ⟨htT, htf⟩
  have := hmin t htG
  omega

end Forest.Est
