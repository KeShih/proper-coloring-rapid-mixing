import Thermal.Ports
/-! Conditioning on the exceptional colors commutes with the exact weighted sum. -/
open Finset Potts
noncomputable section
namespace Thermal.Exceptions
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (L : V → Finset ℕ) (β : Sym2 V → ℚ)

def assignments := Fintype.piFinset (fun i => if i ∈ S then L i else {0})

abbrev Branch := ↥(assignments S L)

def label (x : V → ℕ) (i : V) := if i ∈ S then x i else 0

def expand (x : V → ℕ) (u : Copy V) :=
  if u.1 ∈ S ∨ u.2 = none then x u.1 else 0

def restrict (z : Copy V → ℕ) (i : V) := z (i,none)

def Z (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (β : Sym2 V → ℚ) :=
  ∑ x ∈ Fintype.piFinset L, ∏ e ∈ mono G x, (β e : ℝ)

lemma count_branches : Fintype.card (Branch S L) = ∏ i ∈ S, (L i).card := by
  rw [Fintype.card_coe (assignments S L)]
  simp only [assignments,Fintype.card_piFinset,apply_ite Finset.card,
    card_singleton,← prod_filter]
  simp

lemma label_mem {x : V → ℕ} (hx : x ∈ Fintype.piFinset L) :
    label S x ∈ assignments S L := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : i ∈ S
  · simpa [hi,label] using Fintype.mem_piFinset.mp hx i
  · simp [hi,label]

lemma expand_mem {x d : V → ℕ} (hx : x ∈ Fintype.piFinset L) (hd : label S x = d) :
    expand S x ∈ Fintype.piFinset (splitList S L d) := by
  subst d
  apply Fintype.mem_piFinset.mpr
  intro u
  by_cases hi : u.1 ∈ S
  · simp [splitList,expand,hi,label]
  by_cases hj : u.2 = none
  · simpa [splitList,expand,hi,hj] using Fintype.mem_piFinset.mp hx u.1
  · simp [splitList,expand,hi,hj]

lemma restrict_mem {d : V → ℕ} (hd : d ∈ assignments S L) {z : Copy V → ℕ}
    (hz : z ∈ Fintype.piFinset (splitList S L d)) :
    restrict z ∈ Fintype.piFinset L ∧ label S (restrict z) = d ∧ expand S (restrict z) = z := by
  have hd' := Fintype.mem_piFinset.mp hd
  have hz' := Fintype.mem_piFinset.mp hz
  have he (i : V) (hi : i ∈ S) : restrict z i = d i := by
    simpa [restrict,splitList,hi] using hz' (i,none)
  refine ⟨Fintype.mem_piFinset.mpr fun i => ?_,funext fun i => ?_,funext fun u => ?_⟩
  · by_cases hi : i ∈ S
    · rw [he i hi]
      simpa [hi] using hd' i
    · simpa [restrict,splitList,hi] using hz' (i,none)
  · by_cases hi : i ∈ S
    · simp [label,hi,he i hi]
    · simpa [hi,label] using (show d i = 0 by simpa [hi] using hd' i).symm
  · by_cases hi : u.1 ∈ S
    · simpa [expand,hi,he u.1 hi] using
        (show z u = d u.1 by simpa [splitList,hi] using hz' u).symm
    by_cases hj : u.2 = none
    · rw [expand,if_pos (Or.inr hj),restrict,← hj,Prod.mk.eta]
    · simpa [expand,hi,hj] using (show z u = 0 by simpa [splitList,hi,hj] using hz' u).symm

omit [Fintype V] in
lemma port_color (x : V → ℕ) (i j : V) : expand S x (port S i j) = x i := by
  by_cases hi : i ∈ S <;> simp [port,expand,hi]

lemma mono_equiv (x : V → ℕ) (e : Sym2 V) :
    liftEdge S e ∈ mono (splitGraph G S) (expand S x) ↔ e ∈ mono G x := by
  induction e using Sym2.ind with
  | h i j =>
    change s(port S i j,port S j i) ∈ _ ↔ _
    rw [Counting.mem_mono_mk,Counting.mem_mono_mk,port_color,port_color]
    exact and_congr ⟨fun h => h.1,fun h => ⟨h,rfl,rfl⟩⟩ Iff.rfl

lemma prod_equiv (x : V → ℕ) :
    (∏ e ∈ mono G x, (β e : ℝ)) =
      ∏ e ∈ mono (splitGraph G S) (expand S x), (splitFactor β e : ℝ) := by
  refine prod_bij (fun e _ => liftEdge S e)
    (fun e he => (mono_equiv G S x e).mpr he) ?_ ?_ ?_
  · intro e _ f _ h
    have hm := congrArg (Sym2.map Prod.fst) h
    simpa only [project_lift] using hm
  · intro e he
    have h := lift_project G S (mem_filter.mp he).1
    exact ⟨e.map Prod.fst,(mono_equiv G S x _).mp (h.symm ▸ he),h⟩
  · intro e _
    rw [splitFactor,project_lift]

lemma branch_Z {d : V → ℕ} (hd : d ∈ assignments S L) :
    (∑ x ∈ (Fintype.piFinset L).filter (fun x => label S x = d), ∏ e ∈ mono G x, (β e : ℝ)) =
      Z (splitGraph G S) (splitList S L d) (splitFactor β) := by
  unfold Z
  refine sum_bij (fun x _ => expand S x) ?_ ?_ ?_ (fun x _ => prod_equiv G S β x)
  · exact fun _ hx => expand_mem S L (mem_filter.mp hx).1 (mem_filter.mp hx).2
  · intro x _ y _ h
    exact funext fun i => by simpa [expand] using congrFun h (i,none)
  · intro z hz
    obtain ⟨h1,h2,h3⟩ := restrict_mem S L hd hz
    exact ⟨restrict z,mem_filter.mpr ⟨h1,h2⟩,h3⟩

theorem sum_Z :
    (∑ d : Branch S L, Z (splitGraph G S) (splitList S L d.val) (splitFactor β)) = Z G L β := by
  symm
  rw [Z,← sum_fiberwise_of_maps_to (s := Fintype.piFinset L) (t := assignments S L)
    (g := label S) (fun _ hx => label_mem S L hx)]
  exact (sum_congr rfl fun _ hd => branch_Z G S L β hd).trans (sum_attach _ _).symm

end Thermal.Exceptions
