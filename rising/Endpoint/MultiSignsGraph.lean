import Endpoint.MultiSignsGraphSplit

/-! # Active components under identification of two equally colored sites -/

open Finset ColoringFiveQuarters

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
    {L : V → Finset ℕ} {x y : V} (h : x ≠ y) (hxy : ¬ M.support.Adj x y)

local notation "Z" => {i : V // i ≠ y}
local notation "z₀" => (Subtype.mk x h : Z)

private def Eligible (M : Multi V) (L : V → Finset ℕ) (f : V → ℕ) (a b : ℕ)
    (A : Finset V) : Prop :=
  (∀ i ∈ A, (f i = a ∨ f i = b) ∧ a ∈ L i ∧ b ∈ L i) ∧
    ∀ i ∈ A, ∀ j, M.support.Adj i j → (f j = a ∨ f j = b) → j ∈ A

private lemma eligible_expand (z : Z → ℕ) (a b : ℕ) (d : Finset Z) :
    (M.contract h hxy).Eligible (contractList h L) z a b d ↔
    M.Eligible L (z ∘ merge h) a b (expand h d) := by
  constructor
  · rintro ⟨hc,hcl⟩
    constructor
    · intro i hi
      obtain ⟨hf,ha,hb⟩ := hc _ ((mem_expand ..).mp hi)
      exact ⟨hf,(mem_contractList ..).mp ha i (by simp),(mem_contractList ..).mp hb i (by simp)⟩
    · intro i hi j hij hj
      exact (mem_expand ..).mpr (hcl _ ((mem_expand ..).mp hi) _
        ((M.adj_contract h hxy _ _).mpr ⟨i, by simp, j, by simp, hij⟩) hj)
  · rintro ⟨hc,hcl⟩
    have hmem (u : Z) (hu : u ∈ d) (i : V) (hi : i ∈ mergeFiber h u) : i ∈ expand h d := by
      rw [mem_expand, (mem_mergeFiber ..).mp hi]
      exact hu
    constructor
    · intro u hu
      refine ⟨?_,(mem_contractList ..).mpr (fun i hi => (hc _ (hmem u hu i hi)).2.1),
        (mem_contractList ..).mpr (fun i hi => (hc _ (hmem u hu i hi)).2.2)⟩
      simpa using (hc u.val (by simp [hu])).1
    · intro u hu w huw hw
      obtain ⟨i,hi,j,hj,hij⟩ := (M.adj_contract h hxy _ _).mp huw
      rw [← (mem_mergeFiber ..).mp hj] at hw ⊢
      exact (mem_expand ..).mp (hcl _ (hmem u hu i hi) j hij hw)

variable {A B : Finset V}

omit [Fintype V] in
private lemma twiceEdges_union (hd : Disjoint A B)
    (he : ∀ i ∈ A, ∀ j ∈ B, ¬ M.support.Adj i j) :
    M.twiceEdges (A ∪ B) = M.twiceEdges A + M.twiceEdges B := by
  unfold twiceEdges deg
  rw [sum_union hd]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i hi
    rw [sum_union hd, sum_eq_zero (s := B) (fun j hj => Nat.eq_zero_of_not_pos (he i hi j hj)),
      add_zero]
  · intro j hj
    rw [sum_union hd, sum_eq_zero (s := A)
      (fun i hi => by rw [M.symm]; exact Nat.eq_zero_of_not_pos (he i hi j hj)), zero_add]

omit [Fintype V] [DecidableEq V] in
private lemma edges_connected (hc : (M.support.induce (↑A : Set V)).Connected) :
    2 * A.card ≤ M.twiceEdges A + 2 := by
  have hk := hc.card_vert_le_card_edgeSet_add_one
  rw [show Nat.card (↑A : Set V) = A.card by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe A] at hk
  rw [twiceEdges_eq]
  omega

private lemma tree_away (d : Finset Z) (hz : z₀ ∉ d) :
    (M.contract h hxy).Tree d ↔ M.Tree (expand h d) := by
  have hf (i : Z) (hi : i ∈ d) (j : V) (hj : j ∈ mergeFiber h i) : j = i.val := by
    have hn : i.val ≠ x := fun he => hz ((show i = z₀ from Subtype.ext he) ▸ hi)
    simpa [mergeFiber_eq,hn] using hj
  have he : expand h d = d.image Subtype.val := by
    ext i
    simp only [mem_expand,mem_image]
    refine ⟨fun hi => ⟨_,hi,(hf _ hi i (by simp)).symm⟩,?_⟩
    rintro ⟨j,hj,rfl⟩
    simpa using hj
  have hc : ((M.contract h hxy).support.induce (↑d : Set Z)).Connected ↔
      (M.support.induce (↑(expand h d) : Set V)).Connected := by
    rw [connected_iff_closed, connected_iff_closed,he]
    constructor
    · rintro ⟨hn,hc⟩
      refine ⟨hn.image _,?_⟩
      intro P hp i hi j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      apply hc (fun i => P i.val) _ u hu w hw
      intro k hk l hl hkl
      obtain ⟨r,hr,s,hs,hrs⟩ := (M.adj_contract h hxy _ _).mp hkl
      rw [hf k hk r hr,hf l hl s hs] at hrs
      exact hp _ (mem_image_of_mem _ hk) _ (mem_image_of_mem _ hl) hrs
    · rintro ⟨hn,hc⟩
      refine ⟨image_nonempty.mp hn,?_⟩
      intro P hp i hi j hj hh
      have hh' : P (merge h i.val) := by simpa
      have hres := hc (fun i => P (merge h i)) (by
        intro k hk l hl hkl
        rw [← he,mem_expand] at hk hl
        exact hp _ hk _ hl ((M.adj_contract h hxy _ _).mpr ⟨k,by simp,l,by simp,hkl⟩))
        _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) hh'
      simpa using hres
  rw [Tree, Tree, hc, twiceEdges_contract, card_expand, if_neg hz]
  rfl

private lemma tree_pieces (d : Finset Z) (hz : z₀ ∈ d)
    (ha : x ∈ A) (hb : y ∈ B) (hu : expand h d = A ∪ B)
    (hd : Disjoint A B)
    (ca : (M.support.induce (↑A : Set V)).Connected)
    (cb : (M.support.induce (↑B : Set V)).Connected)
    (he : ∀ i ∈ A, ∀ j ∈ B, ¬ M.support.Adj i j) :
    (M.contract h hxy).Tree d ↔ M.Tree A ∧ M.Tree B := by
  have hn := card_expand h d
  rw [if_pos hz, hu, card_union_of_disjoint hd] at hn
  rw [Tree, twiceEdges_contract, hu, twiceEdges_union hd he]
  constructor
  · rintro ⟨_,hs⟩
    have h₁ := edges_connected (M := M) ca
    have h₂ := edges_connected (M := M) cb
    exact ⟨⟨ca,by omega⟩,⟨cb,by omega⟩⟩
  · rintro ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩
    refine ⟨?_,by omega⟩
    rw [connected_iff_closed]
    refine ⟨⟨_,hz⟩,?_⟩
    intro P hp
    have key (R : Finset V) (hr : R ⊆ expand h d)
        (hc : (M.support.induce (↑R : Set V)).Connected) (i : V) (hi : i ∈ R) (hei : merge h i = z₀)
        (j : V) (hj : j ∈ R) : P (merge h j) ↔ P z₀ := by
      have ht := ((connected_iff_closed _ _).mp hc).2 (fun i => P (merge h i)) (by
        intro r hr' s hs hrs
        exact hp _ ((mem_expand ..).mp (hr hr')) _ ((mem_expand ..).mp (hr hs))
          ((M.adj_contract h hxy _ _).mpr ⟨r,by simp,s,by simp,hrs⟩))
      rw [← hei]
      exact ⟨ht _ hj _ hi, ht _ hi _ hj⟩
    have here (i : Z) (hi : i ∈ d) : P i ↔ P z₀ := by
      have hm : i.val ∈ expand h d := by simpa
      rw [hu,mem_union] at hm
      rcases hm with hi'|hi'
      · simpa using key A (by rw [hu]; exact subset_union_left) ca x ha (merge_x h) _ hi'
      · simpa using key B (by rw [hu]; exact subset_union_right) cb y hb (merge_y h) _ hi'
    exact fun i hi j hj => (here j hj).mpr ∘ (here i hi).mp

theorem active_away (z : Z → ℕ) (a b : ℕ) (d : Finset Z) (hz : z₀ ∉ d) :
    (M.contract h hxy).Active (contractList h L) z a b d ↔
    M.Active L (z ∘ merge h) a b (expand h d) :=
  and_congr (tree_away h hxy d hz) (eligible_expand h hxy z a b d)

omit [Fintype V] in
private lemma eligible_piece {f : V → ℕ} {a b : ℕ}
    (he : Eligible M L f a b (A ∪ B))
    (hn : ∀ i ∈ A, ∀ j ∈ B, ¬ M.support.Adj i j) :
    Eligible M L f a b A := by
  refine ⟨fun i hi => he.1 i (mem_union_left _ hi),?_⟩
  intro i hi j hij hj
  exact (mem_union.mp (he.2 i (mem_union_left _ hi) j hij hj)).resolve_right
    (fun h => hn i hi j h hij)

omit [Fintype V] [DecidableEq V] in
private lemma active_disjoint {f : V → ℕ} {a b : ℕ} (ha : M.Active L f a b A)
    (hb : M.Active L f a b B) (hne : A ≠ B) : Disjoint A B := by
  have ht {U W : Finset V} (hu : M.Active L f a b U) (hw : M.Active L f a b W)
      {i : V} (hi : i ∈ U) (hi' : i ∈ W) : U ⊆ W := by
    intro j hj
    exact ((connected_iff_closed _ _).mp hu.1.1).2 (· ∈ W)
      (fun k _ l hl hkl hk => hw.2.2 k hk l hkl (hu.2.1 l hl).1) i hi j hj hi'
  exact disjoint_left.mpr fun _ hi hi' => hne (Subset.antisymm (ht ha hb hi hi') (ht hb ha hi' hi))

/-- Away from the merged vertex, the corresponding active component is
unchanged. At the merged vertex the entire preimage consists of two
distinct active components, one at each endpoint. -/
theorem active_expand_iff_all (z : Z → ℕ) (a b : ℕ) (d : Finset Z) :
    (M.contract h hxy).Active (contractList h L) z a b d ↔
      (M.Active L (z ∘ merge h) a b (expand h d) ∧ x ∉ expand h d ∧ y ∉ expand h d) ∨
      ∃ A B : Finset V, M.Active L (z ∘ merge h) a b A ∧ M.Active L (z ∘ merge h) a b B ∧
        x ∈ A ∧ y ∈ B ∧ A ≠ B ∧ expand h d = A ∪ B := by
  change (M.contract h hxy).Tree d ∧
    (M.contract h hxy).Eligible (contractList h L) z a b d ↔ _
  rw [eligible_expand]
  constructor
  · rintro ⟨ht,he⟩
    by_cases hz : z₀ ∈ d
    · obtain ⟨A,B,hx,hy,hu,hd,ca,cb,hn⟩ := split_connected h hxy d hz ht
      have hs := (tree_pieces h hxy d hz hx hy hu hd ca cb hn).mp ht
      rw [hu] at he
      have ha := eligible_piece he hn
      rw [union_comm] at he
      have hb := eligible_piece he (fun i hi j hj hij => hn j hj i hi hij.symm)
      exact Or.inr ⟨A,B,⟨hs.1,ha⟩,⟨hs.2,hb⟩,hx,hy,
        fun heq => disjoint_left.mp hd hx (heq ▸ hx),hu⟩
    · exact Or.inl ⟨⟨(tree_away h hxy d hz).mp ht,he⟩,by simpa,by simpa⟩
  · rintro (⟨ha,hx,_⟩|⟨A,B,ha,hb,hx,hy,hne,hu⟩)
    · exact ⟨(tree_away h hxy d (by simpa using hx)).mpr ha.1,ha.2⟩
    have hz : z₀ ∈ d := by
      have hm : x ∈ expand h d := hu.symm ▸ mem_union_left _ hx
      simpa using hm
    have hd := active_disjoint ha hb hne
    have hn : ∀ i ∈ A, ∀ j ∈ B, ¬ M.support.Adj i j :=
      fun i hi j hj hij => disjoint_left.mp hd (ha.2.2 i hi j hij (hb.2.1 j hj).1) hj
    refine ⟨(tree_pieces h hxy d hz hx hy hu hd ha.1.1 hb.1.1 hn).mpr ⟨ha.1,hb.1⟩,?_⟩
    rw [hu]
    constructor
    · intro i hi
      exact (mem_union.mp hi).elim (ha.2.1 i) (hb.2.1 i)
    · intro i hi j hij hj
      exact mem_union.mpr ((mem_union.mp hi).imp
        (fun hi' => ha.2.2 i hi' j hij hj) (fun hi' => hb.2.2 i hi' j hij hj))

theorem active_expand_iff (z : ↥(Ω (M.contract h hxy).support (contractList h L)))
    {a b : ℕ} (_hab : a ≠ b) (_hz : z.val z₀ ∈ ({a,b} : Finset ℕ)) (d : Finset Z) :
    (M.contract h hxy).Active (contractList h L) z.val a b d ↔
      (M.Active L (z.val ∘ merge h) a b (expand h d) ∧ x ∉ expand h d ∧ y ∉ expand h d) ∨
      ∃ A B : Finset V, M.Active L (z.val ∘ merge h) a b A ∧ M.Active L (z.val ∘ merge h) a b B ∧
        x ∈ A ∧ y ∈ B ∧ A ≠ B ∧ expand h d = A ∪ B :=
  active_expand_iff_all h hxy z.val a b d

end Endpoint.Multi
