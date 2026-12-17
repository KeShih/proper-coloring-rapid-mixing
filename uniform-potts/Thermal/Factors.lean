import Thermal.Model
/-! Factoring a Gibbs weight over free sites, pinned sites, and their cut. -/
open Finset Potts
open Endpoint.Pinning (liveDeg)
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {x σ : V → ℕ} {i : V} {B : ℝ}

def edgeAt (B : ℝ) (a c : ℕ) := if a = c then B else 1
def score (B : ℝ) (u : Finset V) (x : V → ℕ) (a : ℕ) := ∏ j ∈ u, edgeAt B a (x j)

def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ) (s : Finset V)
    (σ : V → ℕ) (i : V) (a : ℕ) :=
  if i ∈ s then score B (G.neighborFinset i \ s) σ a else 1

lemma edgeAt_bound (hB : 0 < B) (h1 : B ≤ 1) (a c : ℕ) :
    0 < edgeAt B a c ∧ edgeAt B a c ≤ 1 := by
  unfold edgeAt
  split <;> simp [hB,h1]

omit [Fintype V] [DecidableEq V] in
lemma score_pos (hB : 0 < B) (u : Finset V) (x : V → ℕ) (a : ℕ) :
    0 < score B u x a := by
  apply prod_pos
  intro j _
  unfold edgeAt
  split <;> simp [hB]

omit [Fintype V] [DecidableEq V] in
lemma score_le (hB : 0 < B) (h1 : B ≤ 1) (u : Finset V) (x : V → ℕ) (a : ℕ) :
    score B u x a ≤ 1 :=
  prod_le_one (fun j _ => (edgeAt_bound hB h1 a (x j)).1.le)
    (fun j _ => (edgeAt_bound hB h1 a (x j)).2)

omit [Fintype V] [DecidableEq V] in
lemma score_sum (hB : 0 < B) (h1 : B ≤ 1) (u : Finset V) (x : V → ℕ) (q : ℕ) :
    (q : ℝ) - (1-B) * u.card ≤ ∑ a ∈ range q, score B u x a := by
  refine le_trans ?_ (sum_le_sum fun a (_ : a ∈ range q) =>
    Counting.one_sub_sum_le_prod u (fun j => edgeAt B a (x j))
      fun j _ => ⟨(edgeAt_bound hB h1 _ _).1.le,(edgeAt_bound hB h1 _ _).2⟩)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,mul_one,sum_comm]
  apply sub_le_sub_left
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j _
  simp only [edgeAt, apply_ite (fun x : ℝ => 1 - x), sub_self, ← sum_filter]
  have h : (range q).filter (fun a => a = x j) ⊆ {x j} :=
    fun a ha => mem_singleton.mpr (mem_filter.mp ha).2
  simpa using sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sub_nonneg.mpr h1)

lemma external_card (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (i : V) :
    (G.neighborFinset i \ s).card + liveDeg G s i = G.degree i := by
  have hn : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by ext; simp [and_comm]
  simpa only [hn, SimpleGraph.card_neighborFinset_eq_degree, liveDeg] using
    card_sdiff_add_card_inter (G.neighborFinset i) s

lemma boundary_sum (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B) (h1 : B ≤ 1)
    (q : ℕ) (σ : V → ℕ) (hi : i ∈ s) :
    (q : ℝ) - (1-B)*G.maxDegree + (1-B)*liveDeg G s i ≤
      ∑ a ∈ range q, boundary G B s σ i a := by
  simp only [boundary, if_pos hi]
  apply le_trans _ (score_sum hB h1 _ _ _)
  have h : ((G.neighborFinset i \ s).card : ℝ) + liveDeg G s i ≤ G.maxDegree := by
    exact_mod_cast (external_card G s i).le.trans (G.degree_le_maxDegree i)
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1)]

lemma boundary_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B) (h1 : B ≤ 1)
    (s : Finset V) (σ : V → ℕ) (i : V) (a : ℕ) :
    0 < boundary G B s σ i a ∧ boundary G B s σ i a ≤ 1 := by
  unfold boundary
  split
  · exact ⟨score_pos hB _ _ _,score_le hB h1 _ _ _⟩
  · exact ⟨one_pos,le_rfl⟩

lemma score_split (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ) (a : ℕ)
    (hi : i ∈ s) (hx : x ∈ pin q s σ) :
    score B (G.neighborFinset i) x a =
      boundary G B s σ i a * score B (s.filter (G.Adj i)) x a := by
  have h : G.neighborFinset i ∩ s = s.filter (G.Adj i) := by ext; simp [and_comm]
  unfold boundary score
  rw [if_pos hi, ← h, ← prod_sdiff (inter_subset_left (s₁ := G.neighborFinset i) (s₂ := s)), show G.neighborFinset i \ (G.neighborFinset i ∩ s) = G.neighborFinset i \ s by ext; simp]
  congr 1
  exact prod_congr rfl fun j hj => by rw [(mem_filter.mp hx).2 j (mem_sdiff.mp hj).2]

omit [Fintype V] [DecidableEq V] in
lemma score_pow (B : ℝ) (u : Finset V) (x : V → ℕ) (a : ℕ) :
    score B u x a = B ^ (u.filter fun j => a = x j).card := by
  simp only [score,edgeAt,← prod_filter,prod_const]

def crosses (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (x : V → ℕ) (i : V) := (G.neighborFinset i \ s).filter fun j => x i = x j

lemma mono_count (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (x : V → ℕ) :
    (mono G x).card = (mono (inside G s) x).card + (mono (inside G sᶜ) x).card +
      ∑ i ∈ s, (crosses G s x i).card := by
  let M := mono (inside G s) x
  let N := mono (inside G sᶜ) x
  let E := mono G x
  have hM : M ⊆ E := by
    intro e he
    induction e using Sym2.ind with
    | h i j =>
      obtain ⟨h,g⟩ := Counting.mem_mono_mk.mp he
      exact Counting.mem_mono_mk.mpr ⟨h.1,g⟩
  have hN : N ⊆ E := by
    intro e he
    induction e using Sym2.ind with
    | h i j =>
      obtain ⟨h,g⟩ := Counting.mem_mono_mk.mp he
      exact Counting.mem_mono_mk.mpr ⟨h.1,g⟩
  have hd : Disjoint M N := by
    refine disjoint_left.mpr fun e he hf => ?_
    induction e using Sym2.ind with
    | h i j => exact mem_compl.mp (Counting.mem_mono_mk.mp hf).1.2.1 (Counting.mem_mono_mk.mp he).1.2.1
  have hc : (s.sigma (crosses G s x)).card = (E \ (M ∪ N)).card := by
    refine card_bij (fun z _ => s(z.1,z.2)) ?_ ?_ ?_
    · rintro ⟨i,j⟩ hz
      obtain ⟨hi,hj⟩ := mem_sigma.mp hz
      obtain ⟨hkj,hcol⟩ := mem_filter.mp hj
      obtain ⟨hadj,hout⟩ := mem_sdiff.mp hkj
      refine mem_sdiff.mpr ⟨Counting.mem_mono_mk.mpr
        ⟨(G.mem_neighborFinset _ _).mp hadj,hcol⟩, ?_⟩
      intro he
      rcases mem_union.mp he with h|h
      · exact hout (Counting.mem_mono_mk.mp h).1.2.2
      · exact mem_compl.mp (Counting.mem_mono_mk.mp h).1.2.1 hi
    · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
      change s(i,j) = s(k,l) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact False.elim ((mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hij).2).1).2
          (mem_sigma.mp hkl).1)
    · intro e he
      induction e using Sym2.ind with
      | h i j =>
        obtain ⟨hh,hn⟩ := mem_sdiff.mp he
        obtain ⟨hadj,hcol⟩ := Counting.mem_mono_mk.mp hh
        by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
        · exact False.elim (hn (mem_union_left _ (Counting.mem_mono_mk.mpr ⟨⟨hadj,hi,hj⟩,hcol⟩)))
        · exact ⟨⟨i,j⟩,mem_sigma.mpr ⟨hi,mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj,hj⟩,hcol⟩⟩,rfl⟩
        · exact ⟨⟨j,i⟩,mem_sigma.mpr ⟨hj,mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,hi⟩,hcol.symm⟩⟩,Sym2.eq_swap⟩
        · exact False.elim (hn (mem_union_right _ (Counting.mem_mono_mk.mpr
            ⟨⟨hadj,mem_compl.mpr hi,mem_compl.mpr hj⟩,hcol⟩)))
  rw [card_sigma] at hc
  have he := card_sdiff_add_card_eq_card (union_subset hM hN)
  rw [card_union_of_disjoint hd, ← hc, add_comm] at he
  exact he.symm

lemma external_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ pin q s σ) :
    mono (inside G sᶜ) x = mono (inside G sᶜ) σ := by
  ext e
  induction e using Sym2.ind with
  | h i j =>
    rw [Counting.mem_mono_mk, Counting.mem_mono_mk]
    exact and_congr_right fun h => by
      rw [(mem_filter.mp hx).2 i (mem_compl.mp h.2.1),
        (mem_filter.mp hx).2 j (mem_compl.mp h.2.2)]

lemma factor (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B) (hx : x ∈ pin q s σ) :
    (law G hB).w x = B ^ (mono (inside G sᶜ) σ).card *
      (B ^ (mono (inside G s) x).card * ∏ i ∈ s, boundary G B s σ i (x i)) := by
  change B ^ (mono G x).card = _
  rw [mono_count G s, external_eq G hx,pow_add,pow_add,Finset.prod_congr rfl
    (show ∀ i ∈ s, boundary G B s σ i (x i) = B ^ (crosses G s x i).card from by
      intro i hi
      rw [boundary,if_pos hi,score_pow,crosses]
      congr 2
      refine filter_congr fun j hj => ?_
      rw [(mem_filter.mp hx).2 j (mem_sdiff.mp hj).2]), prod_pow_eq_pow_sum]
  ring

end Thermal
