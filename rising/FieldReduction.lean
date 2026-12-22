import FieldSuppression

/-!
# Two fields obtained from one fixed bias

The internal bias is chosen before the accuracy at the original vertices.
The second pair of tree sizes is independent of the size of the input graph.
The theorem gives the quantitative simulation and the degree inequalities.
It does not formalize computational hardness or the subdivision of a graph.
-/

open Finset
noncomputable section
namespace Rising.Amplifier

variable {r : ℕ} {p η : ℝ}

def realizable (r : ℕ) (p η u : ℝ) : Prop :=
  0 < u ∧ ∃ (t s : ℕ) (c : ℝ), 0 < c ∧
    ∀ i : Color r, root p η t s i = c * field u i

theorem ratio_bound (W : Color r → Color r → ℝ) (hw : ∀ i j, 0 < W i j) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ i j k l, W i j ≤ W k l * R := by
  let f : (Color r × Color r) × Color r × Color r → ℝ :=
    fun z => W z.1.1 z.1.2 / W z.2.1 z.2.2
  obtain ⟨z,_,hm⟩ := exists_max_image univ f univ_nonempty
  refine ⟨max 1 (f z),le_max_left _ _,?_⟩
  intro i j k l
  rw [mul_comm, ← div_le_iff₀ (hw k l)]
  exact (hm ((i,j),k,l) (mem_univ _)).trans (le_max_right _ _)

def accurate (W : Color r → Color r → ℝ) (d : ℕ) (u ε : ℝ) : Prop :=
  ∀ (E V : Type) [Fintype E] [Fintype V] [DecidableEq V]
    (a b : E → V), (∀ v, (incidence a b v).card ≤ d) →
    let Z := ∑ y : V → Bool, factorWeight a b W (liftBool ∘ y)
    Z ≤ (∑ x, endpointWeight a b W u x) ∧
    (∑ x, endpointWeight a b W u x) ≤ Z*(1+ε)^Fintype.card V

theorem endpoints (hr : 1 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) (hne : η ≠ 1)
    (W : Color r → Color r → ℝ) (hw : ∀ i j, 0 < W i j)
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, realizable r p η u ∧ accurate W d u ε := by
  obtain ⟨R,hR,hW⟩ := ratio_bound W hw
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hR' : 0 < R := by linarith
  obtain ⟨t,s,c,u,hc,hu,he,h⟩ := tree_amplifies hr hp hp1 hη hne
    (div_pos hε (show 0 < (r:ℝ)*R^d by positivity))
  refine ⟨u,⟨hu,t,s,c,hc,h⟩,?_⟩
  intro E V _ _ _ a b hd
  obtain ⟨hl,hg⟩ := suppression a b W (fun i j => (hw i j).le) hW hR hu hd
  refine ⟨hl,hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ?_)⟩
  · linarith only [(lt_div_iff₀ (show 0 < (r:ℝ)*R^d by positivity)).mp he]
  · exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => (hw _ _).le

/-- The integer d is the forward degree, so the graph has degree d+1.
This includes the hard edge at p=1. -/
theorem two_fields (hr : 1 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    (hη : 0 < η) (hne : η ≠ 1) {D : ℝ} (hs : 1 < D * (p/(2-p))) :
    ∃ (n d : ℕ) (u : ℝ),
      2 ≤ n ∧ Odd (n+1) ∧ 2 ≤ d ∧ (d:ℝ) ≤ D^(n+1) ∧
      realizable r p η u ∧ 0 < contrast r n p d u ∧
      (∀ i j : Color r, 0 < transfer p u n i j) ∧
      ∀ ε : ℝ, 0 < ε → ∃ v, realizable r p η v ∧
        accurate (r := r) (transfer p u n) (d+1) v ε := by
  have hb : 0 < 2-p := by linarith
  obtain ⟨n,d,hn,ho,hd,hd',hf⟩ :=
    subdivision (div_pos hp hb) ((div_le_one hb).mpr (by linarith)) hs
  obtain ⟨t,s,c,u,hc,hu,ht,huv⟩ := attainable hr hp hp1 hη hne ho hf
  have hw (i j : Color r) : 0 < transfer p u n i j := by
    cases n with
    | zero => omega
    | succ n => exact transfer_pos hr hp1 hu n i j
  refine ⟨n,d,u,hn,ho,hd,hd',⟨hu,t,s,c,hc,huv⟩,ht,hw,?_⟩
  exact fun ε he => endpoints hr hp hp1 hη hne (transfer p u n) hw (d+1) he

end Rising.Amplifier
end
