import Endpoint.External.FineGeometry
import Endpoint.ExploreTreeCode

/-! # Core blocks of the exploration (Section 10.1)

The parameters of the exploration of Section 10 are bundled in `Explorer`:
the fine geometry `F` of Section 8 (islands `Y i`, singletons `S`), the
singleton threshold `ζ` of `B_low`, the satellite threshold `γ_*`, the
large-incidence cutoff `ξ`, the bin multiplier `Q`, the pair `p = {a, b}`,
a possible set `J_exc ⊆ S \ B_low` of exceptional singletons, and a fixed
total order of the block indices used to break ties (`order`).

* `sat i`: the satellites of `Y i`, i.e. `s ∈ B_low` with `γ_s ≤ γ_*` whose
  primary island (the island with `(1 - γ_s) q` of its neighbours) is `Y i`.
* `sb i = Y i ∪ sat i`: the superblock of `i`.
* `O = {s ∈ B_low : γ_s > γ_*}`, `H = S \ (B_low ∪ J_exc)`, `core = V \ H`.
* Block indices are `Fin N ⊕ W`: `inl i` is the superblock `i`, `inr v` the
  singleton block `{v}` (a core block iff `v ∈ O ∪ J_exc`). `blk v` is the core
  block `β(v)` of a core vertex `v`; `bset β` is the vertex set of `β`.
* `lam = (3 + 2/η) χ` is the common boundary coefficient `λ_∂` of
  `eq:partition` at the fine scale.
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The rows `A ∪ B` of a labelled support `z = (A, B)` (users of `a` and of `b`). -/
def rows (z : Finset W × Finset W) : Finset W := z.1 ∪ z.2

/-- The data fixed before the exploration of Section 10. -/
structure Explorer (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) where
  /-- The fine geometry of Section 8. -/
  F : Setting G q
  /-- The threshold of `B_low = {s ∈ S : d_S(s) < ζ q}`. -/
  ζ : ℝ
  /-- The satellite threshold `γ_*`. -/
  γstar : ℝ
  /-- The large-incidence cutoff `ξ`. -/
  ξ : ℝ
  /-- The bin multiplier `Q`. -/
  Q : ℝ
  /-- The pair `p = {a, b}` in a fixed order. -/
  a : ℕ
  b : ℕ
  /-- The exceptional surviving singletons. -/
  Jexc : Finset W
  /-- The fixed total order of block indices. -/
  order : List (Fin F.N ⊕ W)
  ne : a ≠ b
  ζpos : 0 < ζ
  ζle : ζ ≤ 1 / 10
  γpos : 0 < γstar
  γlt : γstar < 1 / 2
  ξpos : 0 < ξ
  ξlt : ξ < 1
  Qge : 1 ≤ Q
  Jsub : Jexc ⊆ F.S \ F.low ζ
  nodup : order.Nodup
  complete : ∀ β, β ∈ order

namespace Explorer

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)

/-- `λ_∂`: every fine island has at most `λ_∂ q²` boundary edges (`eq:partition`). -/
noncomputable def lam : ℝ := (3 + 2 / E.F.η) * E.F.χ

/-- `B_low`. -/
noncomputable def low : Finset W := E.F.low E.ζ

/-- `max_i d_{Y_i}(s) = (1 - γ_s) q`. -/
def maxDeg (s : W) : ℕ := (univ : Finset (Fin E.F.N)).sup fun i => degIn G (E.F.Y i) s

/-- The satellites of `Y i`: members of `B_low` with `γ_s ≤ γ_*` whose primary island is `Y i`. -/
noncomputable def sat (i : Fin E.F.N) : Finset W :=
  E.low.filter fun s => E.F.gamma s ≤ E.γstar ∧ degIn G (E.F.Y i) s = E.maxDeg s

/-- The superblock `i`: the island `Y i` with its satellites. -/
noncomputable def sb (i : Fin E.F.N) : Finset W := E.F.Y i ∪ E.sat i

/-- `O`: the members of `B_low` that are not satellites. -/
noncomputable def O : Finset W := E.low.filter fun s => E.γstar < E.F.gamma s

/-- `H = S \ (B_low ∪ J_exc)`. -/
noncomputable def H : Finset W := E.F.S \ (E.low ∪ E.Jexc)

/-- The core `𝒞 = V \ H`. -/
noncomputable def core : Finset W := univ \ E.H

/-- The core block `β(v)` of `v`. For `v ∈ H` the value `inr v` is not a core block. -/
noncomputable def blk (v : W) : Fin E.F.N ⊕ W :=
  if h : ∃ i, v ∈ E.sb i then Sum.inl h.choose else Sum.inr v

/-- The vertex set of a block index. -/
noncomputable def bset : Fin E.F.N ⊕ W → Finset W
  | Sum.inl i => E.sb i
  | Sum.inr v => {v}

/-- The island rows of a block index (empty for singleton blocks). -/
def isl : Fin E.F.N ⊕ W → Finset W
  | Sum.inl i => E.F.Y i
  | Sum.inr _ => ∅

/-- The core blocks: all superblocks, and the singletons of `O ∪ J_exc`. -/
noncomputable def coreBlocks : Finset (Fin E.F.N ⊕ W) :=
  (univ : Finset (Fin E.F.N)).disjSum (E.O ∪ E.Jexc)

include E in
/-- The degree bound forces `q ≥ 2`. -/
theorem q_two [Nonempty W] : 2 ≤ q := by
  obtain ⟨v⟩ := ‹Nonempty W›
  have := E.F.degree v
  omega

private lemma low_sub : E.low ⊆ E.F.S := filter_subset _ _

private lemma sat_facts {s : W} {i : Fin E.F.N} (hs : s ∈ E.sat i) :
    s ∈ E.low ∧ E.F.gamma s ≤ E.γstar ∧ degIn G (E.F.Y i) s = E.maxDeg s ∧
      q < 2 * E.maxDeg s := by
  simp only [sat, mem_filter] at hs
  obtain ⟨hl, hγ, hd⟩ := hs
  refine ⟨hl, hγ, hd, ?_⟩
  have hg : E.F.gamma s = 1 - (E.maxDeg s : ℝ) / q := rfl
  have hlt := E.γlt
  rcases Nat.eq_zero_or_pos q with hq | hq
  · exfalso
    have hq' : (q : ℝ) = 0 := by exact_mod_cast hq
    rw [hg, hq', div_zero, sub_zero] at hγ
    linarith
  · have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : (1 : ℝ) / 2 < E.maxDeg s / q := by rw [hg] at hγ; linarith
    rw [lt_div_iff₀ hqr] at h1
    have : (q : ℝ) < 2 * E.maxDeg s := by linarith
    exact_mod_cast this

private lemma sat_sub_S {i : Fin E.F.N} : E.sat i ⊆ E.F.S := fun _ hs =>
  E.low_sub (E.sat_facts hs).1

/-- The primary island of a satellite is unique (`γ_* < 1/2` and the degree bound). -/
theorem sat_unique {s : W} {i i' : Fin E.F.N} (hs : s ∈ E.sat i) (hs' : s ∈ E.sat i') :
    i = i' := by
  by_contra hne
  obtain ⟨-, -, hd, hq⟩ := E.sat_facts hs
  obtain ⟨-, -, hd', -⟩ := E.sat_facts hs'
  have hdisj : Disjoint (G.neighborFinset s ∩ E.F.Y i) (G.neighborFinset s ∩ E.F.Y i') :=
    (E.F.disjoint i i' hne).mono inter_subset_right inter_subset_right
  have hle : (G.neighborFinset s ∩ E.F.Y i).card + (G.neighborFinset s ∩ E.F.Y i').card ≤
      G.degree s := by
    rw [← card_union_of_disjoint hdisj, ← G.card_neighborFinset_eq_degree]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  have hdeg := E.F.degree s
  unfold degIn at hd hd'
  omega

/-- Every member of `B_low` with `γ_s ≤ γ_*` is a satellite of some island. -/
theorem exists_sat {s : W} (hs : s ∈ E.low) (hγ : E.F.gamma s ≤ E.γstar) :
    ∃ i, s ∈ E.sat i := by
  by_cases hne : (univ : Finset (Fin E.F.N)).Nonempty
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup _ hne (fun i => degIn G (E.F.Y i) s)
    refine ⟨i, ?_⟩
    simp only [sat, mem_filter]
    exact ⟨hs, hγ, hi.symm⟩
  · exfalso
    rw [not_nonempty_iff_eq_empty] at hne
    have hg : E.F.gamma s = 1 := by
      unfold Setting.gamma
      rw [hne]
      simp
    have := E.γlt
    linarith

/-- Distinct superblocks are disjoint. -/
theorem sb_disjoint {i i' : Fin E.F.N} (h : i ≠ i') : Disjoint (E.sb i) (E.sb i') := by
  unfold sb
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨E.F.disjoint i i' h, (E.F.singles i).mono_right E.sat_sub_S⟩,
    (E.F.singles i').symm.mono_left E.sat_sub_S, ?_⟩
  exact disjoint_left.mpr fun s hs hs' => h (E.sat_unique hs hs')

/-- The core consists of the island rows, `B_low` and `J_exc`. -/
theorem mem_core {v : W} : v ∈ E.core ↔ v ∉ E.F.S ∨ v ∈ E.low ∨ v ∈ E.Jexc := by
  unfold core H
  simp only [mem_sdiff, mem_univ, true_and, mem_union, not_and, not_not]
  tauto

private lemma not_mem_sb_of {v : W} (hv : v ∈ E.O ∪ E.Jexc) : ¬ ∃ i, v ∈ E.sb i := by
  rintro ⟨i, hi⟩
  have hJ := E.Jsub
  rw [mem_union] at hv
  have hS : v ∈ E.F.S := by
    rcases hv with hv | hv
    · exact E.low_sub (filter_subset _ _ hv)
    · exact (mem_sdiff.mp (hJ hv)).1
  unfold sb at hi
  rcases mem_union.mp hi with hi | hi
  · exact disjoint_left.mp (E.F.singles i) hi hS
  · obtain ⟨hl, hγ, -, -⟩ := E.sat_facts hi
    rcases hv with hv | hv
    · have := (mem_filter.mp hv).2
      linarith
    · exact (mem_sdiff.mp (hJ hv)).2 hl

/-- A core vertex lies in its block, which is a core block. -/
theorem blk_mem {v : W} (hv : v ∈ E.core) : E.blk v ∈ E.coreBlocks ∧ v ∈ E.bset (E.blk v) := by
  unfold blk
  split_ifs with h
  · refine ⟨?_, h.choose_spec⟩
    simp [coreBlocks]
  · refine ⟨?_, by simp [bset]⟩
    simp only [coreBlocks, inr_mem_disjSum, mem_union]
    rcases E.mem_core.mp hv with hS | hl | hJ
    · exfalso
      rcases E.F.cover v with h' | ⟨i, hi⟩
      · exact hS h'
      · exact h ⟨i, mem_union_left _ hi⟩
    · by_cases hγ : E.F.gamma v ≤ E.γstar
      · exfalso
        obtain ⟨i, hi⟩ := E.exists_sat hl hγ
        exact h ⟨i, mem_union_right _ hi⟩
      · left
        exact mem_filter.mpr ⟨hl, lt_of_not_ge hγ⟩
    · exact Or.inr hJ

/-- The block of a member of a core block is that block. -/
theorem blk_eq {β : Fin E.F.N ⊕ W} {v : W} (hβ : β ∈ E.coreBlocks) (hv : v ∈ E.bset β) :
    E.blk v = β := by
  rcases β with i | w
  · have h : ∃ i, v ∈ E.sb i := ⟨i, hv⟩
    unfold blk
    rw [dif_pos h]
    congr 1
    by_contra hne
    exact disjoint_left.mp (E.sb_disjoint hne) h.choose_spec hv
  · have hvw : v = w := by simpa [bset] using hv
    subst hvw
    have hw : v ∈ E.O ∪ E.Jexc := by simpa [coreBlocks] using hβ
    unfold blk
    rw [dif_neg (E.not_mem_sb_of hw)]

/-- Core blocks lie in the core and are pairwise disjoint. -/
theorem bset_core {β : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks) : E.bset β ⊆ E.core := by
  intro v hv
  rw [mem_core]
  rcases β with i | w
  · simp only [bset, sb, mem_union] at hv
    rcases hv with hv | hv
    · exact Or.inl fun hS => disjoint_left.mp (E.F.singles i) hv hS
    · exact Or.inr (Or.inl (E.sat_facts hv).1)
  · have hvw : v = w := by simpa [bset] using hv
    subst hvw
    have hw : v ∈ E.O ∪ E.Jexc := by simpa [coreBlocks] using hβ
    rcases mem_union.mp hw with hw | hw
    · exact Or.inr (Or.inl (filter_subset _ _ hw))
    · exact Or.inr (Or.inr hw)

theorem bset_disjoint {β β' : Fin E.F.N ⊕ W} (hβ : β ∈ E.coreBlocks) (hβ' : β' ∈ E.coreBlocks)
    (h : β ≠ β') : Disjoint (E.bset β) (E.bset β') := by
  exact disjoint_left.mpr fun _ h1 h2 => h ((E.blk_eq hβ h1).symm.trans (E.blk_eq hβ' h2))

private lemma degIn_sum_comm (A B : Finset W) :
    ∑ v ∈ A, degIn G B v = ∑ v ∈ B, degIn G A v := by
  have h1 : ∀ v, degIn G B v = (B.bipartiteAbove G.Adj v).card := fun v => by
    unfold degIn bipartiteAbove
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ v, degIn G A v = (A.bipartiteBelow G.Adj v).card := fun v => by
    unfold degIn bipartiteBelow
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset, and_comm, G.adj_comm]
  simp_rw [h1, h2]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _

/-- Each superblock has at most `2 λ_∂ q` satellites (boundary bound). -/
theorem sat_card (i : Fin E.F.N) : ((E.sat i).card : ℝ) ≤ 2 * E.lam * q := by
  have hηp := E.F.ηpos
  have hχp := E.F.χpos
  have hlam : 0 ≤ E.lam := by
    unfold lam
    have : 0 ≤ 2 / E.F.η := by positivity
    positivity
  rcases (E.sat i).eq_empty_or_nonempty with he | ⟨s0, hs0⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hq2 : 2 ≤ q := by have := E.F.degree s0; omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  -- each satellite has more than `q/2` neighbours in `Y i`
  have hterm : ∀ s ∈ E.sat i, q ≤ 2 * degIn G (E.F.Y i) s := by
    intro s hs
    obtain ⟨-, -, hd, hq⟩ := E.sat_facts hs
    omega
  have hsum1 : (E.sat i).card * q ≤ ∑ s ∈ E.sat i, 2 * degIn G (E.F.Y i) s := by
    rw [card_eq_sum_ones, sum_mul]
    exact sum_le_sum fun s hs => by simpa using hterm s hs
  have hsub : E.sat i ⊆ (E.F.Y i)ᶜ := fun s hs =>
    mem_compl.mpr fun hy => disjoint_left.mp (E.F.singles i) hy (E.sat_sub_S hs)
  have hsum2 : ∑ s ∈ E.sat i, degIn G (E.F.Y i) s ≤ edgesTo G (E.F.Y i) (E.F.Y i)ᶜ := by
    rw [degIn_sum_comm]
    unfold edgesTo
    exact sum_le_sum fun y _ => card_le_card (inter_subset_inter_left hsub)
  have hsum : (E.sat i).card * q ≤ 2 * edgesTo G (E.F.Y i) (E.F.Y i)ᶜ := by
    rw [← mul_sum] at hsum1
    omega
  have hsumR : ((E.sat i).card : ℝ) * q ≤ 2 * (edgesTo G (E.F.Y i) (E.F.Y i)ᶜ : ℝ) := by
    exact_mod_cast hsum
  have hb : (edgesTo G (E.F.Y i) (E.F.Y i)ᶜ : ℝ) ≤ E.lam * q ^ 2 := E.F.boundary i
  have h3 : ((E.sat i).card : ℝ) * q ≤ (2 * E.lam * q) * q := by nlinarith
  exact le_of_mul_le_mul_right h3 hqr

/-- Every singleton has `γ_s > η/2` (`geometry:rows`). -/
theorem gamma_gt {s : W} (hs : s ∈ E.F.S) : E.F.η / 2 < E.F.gamma s := by
  have hη := E.F.ηsmall
  have hηp := E.F.ηpos
  unfold Setting.gamma
  by_cases hne : (univ : Finset (Fin E.F.N)).Nonempty
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup _ hne (fun i => degIn G (E.F.Y i) s)
    rw [hi]
    have ha := E.F.attach i s hs
    rcases Nat.eq_zero_or_pos q with hq | hq
    · have hq' : (q : ℝ) = 0 := by exact_mod_cast hq
      rw [hq', div_zero, sub_zero]
      linarith
    · have hqr : (0 : ℝ) < q := by exact_mod_cast hq
      have : (degIn G (E.F.Y i) s : ℝ) / q < 1 - E.F.η / 2 := by
        rw [div_lt_iff₀ hqr]
        linarith
      linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp
    linarith

/-- The boundary of a fine island has at most `λ_∂ q²` edges. -/
theorem boundary_lam (i : Fin E.F.N) :
    (edgesTo G (E.F.Y i) (E.F.Y i)ᶜ : ℝ) ≤ E.lam * q ^ 2 := by
  exact E.F.boundary i

end Explorer

end Endpoint.External.Discovery
