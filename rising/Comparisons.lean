import Rising

/-!
Consequences for the three heat-bath mixing regimes in Section 1.7.

These are the parameter regimes of Theorems 1.1, 1.3, and 1.4 of
Boban et al., arXiv 2612.26738v1, using the notation of the accompanying manuscript.
Here ε is the relative surplus and δ is the error. All constants
are chosen before the graph. The list result uses the original single-site
heat-bath kernel on proper list colorings, including nonuniform lists.
-/
noncomputable section
open Finset ColoringFiveQuarters
namespace Rising.Comparison
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L : V → Finset ℕ} {x y : V → ℕ} {r s ε β : ℝ} {q : ℕ}

/-- The hard model assigns unit mass to each proper list coloring. -/
lemma hard_mass (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ Soft.space L) :
    Soft.mass G 0 x = if x ∈ Ω G L then 1 else 0 := by
  rw [Soft.mass]
  split
  · rename_i h
    have he : Potts.mono G x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      induction e using Sym2.ind with
      | h i j =>
        obtain ⟨ha,hc⟩ := Potts.Counting.mem_mono_mk.mp he
        exact (mem_filter.mp h).2 i j ha hc
    rw [he,prod_empty]
  · rename_i h
    have hn : ¬ ∀ i j, G.Adj i j → x i ≠ x j :=
      fun hp => h (mem_filter.mpr ⟨hx,hp⟩)
    push Not at hn
    obtain ⟨i,j,ha,hc⟩ := hn
    exact prod_eq_zero (Potts.Counting.mem_mono_mk.mpr ⟨ha,hc⟩) (by rfl)

lemma hard_states (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) :
    Soft.support G L 0 = Ω G L := by
  ext z
  rw [Soft.support,mem_filter]
  constructor
  · rintro ⟨hz,hp⟩
    rw [hard_mass G hz] at hp
    split at hp
    · assumption
    · exact (lt_irrefl _ hp).elim
  · intro hz
    have hu : z ∈ Soft.space L := (mem_filter.mp hz).1
    exact ⟨hu,by rw [hard_mass G hu,if_pos hz]; exact zero_lt_one⟩

lemma hard_prob (hx : x ∈ Ω G L) : Soft.prob G L 0 x = 1 / ((Ω G L).card:ℝ) := by
  have hset : (Soft.space L).filter (· ∈ Ω G L) = Ω G L := by
    ext z
    exact mem_filter.trans ⟨And.right,fun hy => ⟨(mem_filter.mp hy).1,hy⟩⟩
  have hx' : x ∈ Soft.space L := (mem_filter.mp hx).1
  rw [Soft.prob,hard_mass G hx',if_pos hx,
    sum_congr rfl (fun _ hu => hard_mass G hu),← sum_filter,hset,sum_const,nsmul_eq_mul,mul_one]

lemma hard_site (hx : x ∈ Ω G L) (i : V) (hy : y ∈ Ω G L) :
    Soft.conditional G L 0 {i} x y = siteHeatBathKernel G L i x y := by
  have hx' : x ∈ Soft.space L := (mem_filter.mp hx).1
  have hy' : y ∈ Soft.space L := (mem_filter.mp hy).1
  have hw (a : ℕ) (ha : a ∈ L i) :
      Soft.mass G 0 (Function.update x i a) =
        if ∀ j, G.Adj i j → x j ≠ a then 1 else 0 := by
    have hu := Soft.change_mem (mem_singleton_self i) (Soft.own hx' {i}) ha
    rw [hard_mass G (show Function.update x i a ∈ Soft.space L from (mem_filter.mp hu).1)]
    by_cases h : ∀ j, G.Adj i j → x j ≠ a
    · rw [if_pos h, if_pos (show Function.update x i a ∈ Ω G L from
        recolor_mem_Ω hx (show a ∈ avail G L x i from mem_filter.mpr ⟨ha,h⟩))]
    · rw [if_neg h, if_neg]
      intro hm
      apply h
      intro j hij
      simpa only [Function.update_self,Function.update_of_ne hij.ne.symm] using
        ((mem_filter.mp hm).2 i j hij).symm
  have hsum : ∑ z ∈ Soft.pin L {i} x, Soft.mass G 0 z = (availCard G L x i:ℝ) := by
    rw [Soft.change_sum hx' i, sum_congr rfl hw,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hm : y ∈ Soft.pin L {i} x ↔ y i ∈ avail G L x i ∧ recolor x i (y i) = y := by
    constructor
    · intro h
      refine ⟨mem_filter.mpr ⟨Soft.in_space.mp hy' i, fun j hij => ?_⟩,Soft.on_pin h⟩
      rw [← (mem_filter.mp h).2 j (by simpa using hij.ne.symm)]
      exact ((mem_filter.mp hy).2 i j hij).symm
    · rintro ⟨_,he⟩
      refine mem_filter.mpr ⟨hy',fun j hj => ?_⟩
      have hji : j ≠ i := by simpa using hj
      simpa only [recolor,Function.update_of_ne hji] using (congrFun he j).symm
  simp only [Soft.conditional,hard_mass G hy',if_pos hy,hsum,hm,siteHeatBathKernel,pInv]

lemma hard_kernel (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (b : ℝ) :
    Soft.pairKernel G L 0 b 0 x y = heatBathKernel G L x y := by
  rw [Soft.pairKernel,Soft.kernel,Low.draw_rows,heatBathKernel]
  refine congrArg (· / (Fintype.card V:ℝ)) (sum_congr rfl fun i _ => ?_)
  simp only [Low.chance,sub_zero,zero_div,ite_self,add_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq',if_pos (mem_univ _),Soft.heat,sub_self,zero_add,Low.block,insert_eq_of_mem
      (mem_singleton_self _),hard_site hx i hy]

lemma hard_distance (hx : x ∈ Ω G L) (b : ℝ) (t : ℕ) :
    Soft.distance G L 0 (Soft.pairKernel G L 0 b 0) t x =
    tvDist (Ω G L) (markovPow (Ω G L) (heatBathKernel G L) t x) := by
  simp only [Soft.distance, hard_states, tvDist]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [hard_prob hy]
  have hpow : markovPow (Ω G L) (Soft.pairKernel G L 0 b 0) t x y =
      markovPow (Ω G L) (heatBathKernel G L) t x y := by
    induction t generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [markovPow,markovPow]
      exact sum_congr rfl fun z hz => by rw [hard_kernel hx hz,ih hz]
  rw [hpow]

omit [DecidableEq V] in
/-- Passing from the global palette to a bound on each residual degree. -/
lemma fits_zero (hr : 1 ≤ r) (hs : 2 ≤ s) (hqs : (q:ℝ)/r ≤ s)
    (hl : ∀ v, L v ⊆ range q)
    (hd : ∀ v, (G.degree v:ℝ) + s ≤ (L v).card) : Soft.Fits G L 0 s r := by
  have hs' : (0:ℝ) < s := by linarith
  have hd' (v : V) : Soft.totalDeg G 0 v = (G.degree v:ℝ) := by
    simp [Soft.totalDeg, SimpleGraph.card_neighborFinset_eq_degree]
  refine ⟨hs',fun _ => le_rfl,fun _ => zero_le_one,?_,hr,?_⟩
  · intro v
    rw [hd']
    linarith only [hd v]
  · intro v
    have hv : ((L v).card:ℝ) ≤ q :=
      Nat.cast_le.mpr ((card_le_card (hl v)).trans (card_range q).le)
    rw [hd']
    have hq := (div_le_iff₀ (zero_lt_one.trans_le hr)).mp hqs
    linarith only [hv,hq,hd v]

/-- All errors in (0,1), in terms of the least time giving the prescribed TV bound. -/
def Mix {X : Type} (T : Finset X) (d : ℕ → X → ℝ) (n : ℕ) (C : ℝ) :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ t : ℕ, IsLeast {k : ℕ | ∀ x ∈ T, d k x ≤ δ} t ∧
      (t:ℝ) ≤ C*n*Real.log (2*n/δ)

lemma all_errors {X : Type} {T : Finset X} {d : ℕ → X → ℝ} {n : ℕ} {C : ℝ}
    (hn : 0 < n) (hc : 0 < C)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ t : ℕ,
      C*n*Real.log (n/δ) ≤ t → ∀ x ∈ T, d t x ≤ δ) :
    Mix T d n (C+2) := by
  classical
  intro δ hd hd'
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have he : 0 < δ/2 := by positivity
  have heu : δ/2 ≤ 1/2 := by linarith
  let a := Real.log ((n:ℝ)/(δ/2))
  let A := C*n*a
  have hlog : 1/2 ≤ a := Thermal.log_lower hn' he heu
  have ha : 0 < a := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hk : ∀ x ∈ T, d ⌈A⌉₊ x ≤ δ :=
    fun x hx => (h (δ/2) he heu _ (Nat.le_ceil A) x hx).trans (by linarith)
  have hmin : ∃ t, ∀ x ∈ T, d t x ≤ δ := ⟨_,hk⟩
  refine ⟨Nat.find hmin,⟨Nat.find_spec hmin,fun _ ht => Nat.find_min' hmin ht⟩,?_⟩
  refine (Nat.cast_le.mpr (Nat.find_min' hmin hk)).trans ((Nat.ceil_lt_add_one hA).le.trans ?_)
  rw [show 2*(n:ℝ)/δ = (n:ℝ)/(δ/2) by ring]
  change C*n*a+1 ≤ (C+2)*n*a
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)]

/-- Single-site list heat bath with slack s ≥ q/r and s ≥ 2.
The mixing constant is independent of q, s, and the number of sites. -/
theorem list_heat_bath (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (q : ℕ) (s : ℝ),
      2 ≤ s → (q:ℝ)/r ≤ s → (∀ v, L v ⊆ range q) →
      (∀ v, (G.degree v:ℝ) + s ≤ (L v).card) →
      (Ω G L).Nonempty ∧ Mix (Ω G L)
        (fun t x => tvDist (Ω G L) (markovPow (Ω G L) (heatBathKernel G L) t x))
        (Fintype.card V) C := by
  let b := Soft.coldLevel r
  have hc := Soft.pairTime_pos hr b
  refine ⟨Soft.pairTime hr b+2, by positivity, ?_⟩
  intro V _ _ _ G _ L q s hs hqs hl hd
  have hf := fits_zero hr hs hqs hl hd
  have h0 := Soft.edgeMinimum_empty 0 (Soft.no_tight hf hs)
  have hu := Soft.default_pair hf (le_refl (0:ℝ)) zero_le_one (by rw [h0]; norm_num)
  rw [h0,add_zero,div_one] at hu
  refine ⟨Ω_nonempty (fun i => ?_),all_errors Fintype.card_pos hc ?_⟩
  · exact_mod_cast (show (G.degree i:ℝ)+2 ≤ (L i).card by linarith only [hd i,hs])
  · intro δ hδ hδ' k hk z hz
    rw [← hard_distance hz b]
    exact hu δ hδ hδ' k hk z (by rwa [hard_states])

omit [DecidableEq V] in
/-- At maximum degree Δ > 1/ε the only
temperature exceptions in Theorem G disappear. -/
lemma tall (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hq : 2 ≤ q)
    (hd : 1 < ε * G.maxDegree)
    (h : (1+ε)*(1-β)*G.maxDegree ≤ q) :
    Thermal.Allowed ε G.maxDegree q β :=
  ⟨hq,hβ,hβ',h,fun he => hd.not_ge he.2⟩

private lemma single_color [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : ℝ} (hc : 0 < C) (hb : 0 < β) :
    (Thermal.states G 1 β).Nonempty ∧
      Mix (Thermal.states G 1 β) (Thermal.distance G 1 β) (Fintype.card V) C := by
  let z : V → ℕ := fun _ => 0
  have hu : Thermal.states G 1 β = {z} := by
    rw [Thermal.states,if_neg hb.ne']
    ext x
    rw [Thermal.in_space,mem_singleton]
    constructor
    · intro hx
      funext v
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (mem_range.mp (hx v)))
    · rintro rfl v
      exact mem_range.mpr (Nat.zero_lt_one)
  refine ⟨by rw [hu]; exact singleton_nonempty _,?_⟩
  intro δ hd hd'
  refine ⟨0,⟨?_,fun _ _ => Nat.zero_le _⟩,?_⟩
  · intro x hx
    rw [hu,mem_singleton] at hx
    have hw : 0 < Thermal.weight G β z := pow_pos hb _
    simp only [Thermal.distance,Thermal.gibbs,hx,hu,sum_singleton,markovPow,if_true,
      div_self hw.ne',sub_self,abs_zero,mul_zero]
    exact hd.le
  · have hn : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
    have hp : 0 ≤ Real.log (2*Fintype.card V/δ) :=
      Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
    rw [Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg _)) hp

/-- Potts heat bath for all positive integral q, with threshold independent of β. -/
theorem potts (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (β : ℝ), 1 ≤ q → 0 ≤ β → β ≤ 1 →
      1 < ε*G.maxDegree → (1+ε)*(1-β)*G.maxDegree ≤ q →
      (Thermal.states G q β).Nonempty ∧
      Mix (Thermal.states G q β) (Thermal.distance G q β) (Fintype.card V) C := by
  obtain ⟨C,hc,h⟩ := Thermal.theoremG ε he
  have hp := zero_lt_one.trans_le hc
  refine ⟨C+2, by positivity,?_⟩
  intro V _ _ _ G _ q β hq hb hu hd hl
  rcases hq.eq_or_lt with hq|hq
  · subst q
    have hb' : 0 < β := by
      rcases hb.eq_or_lt with h0|h0
      · subst β
        rw [sub_zero,mul_one,Nat.cast_one] at hl
        nlinarith [Nat.cast_nonneg (α := ℝ) G.maxDegree]
      · exact h0
    exact single_color G (by positivity) hb'
  · obtain ⟨hs,_,hm⟩ := h V G q β (tall hb hu hq hd hl)
    refine ⟨hs,all_errors Fintype.card_pos hp ?_⟩
    intro δ hδ hδ' t ht
    obtain ⟨_,_,_,hh⟩ := hm (by infer_instance) δ hδ hδ'
    exact hh t ht

/-- Proper colorings with the standard uniform-available-color kernel. -/
theorem colorings (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
      1 < ε*G.maxDegree → (1+ε)*G.maxDegree ≤ q →
      (Ω G (unifList q)).Nonempty ∧ Mix (Ω G (unifList q))
        (fun t x => tvDist (Ω G (unifList q))
          (markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) t x))
        (Fintype.card V) C := by
  obtain ⟨C,hc,h⟩ := potts ε he
  refine ⟨C,hc,?_⟩
  intro V _ _ _ G _ q hd hq
  have hq' : 1 ≤ q := by
    exact_mod_cast (show (1:ℝ) ≤ q by nlinarith [Nat.cast_nonneg (α := ℝ) G.maxDegree])
  obtain ⟨hn,hm⟩ := h V G q 0 hq' le_rfl zero_le_one hd (by simpa using hq)
  rw [Thermal.states_zero] at hn hm
  refine ⟨hn,?_⟩
  intro δ hδ hδ'
  have hs : {k : ℕ | ∀ x ∈ Ω G (unifList q), Thermal.distance G q 0 k x ≤ δ} =
      {k : ℕ | ∀ x ∈ Ω G (unifList q), tvDist (Ω G (unifList q))
        (markovPow (Ω G (unifList q)) (heatBathKernel G (unifList q)) k x) ≤ δ} := by
    ext k
    exact ⟨fun h x hx => by rw [← Thermal.distance_zero hx]; exact h x hx,
      fun h x hx => by rw [Thermal.distance_zero hx]; exact h x hx⟩
  obtain ⟨t,hmin,ht⟩ := hm δ hδ hδ'
  rw [hs] at hmin
  exact ⟨t,hmin,ht⟩

/-- With unit site activities and a common monochromatic edge factor, the
hypotheses of Theorem G imply the surplus and penalty bounds in the
weighted list Potts criterion of Halldórsson and Trehan. This lemma checks
the parameter implication only. No results of that paper are imported. -/
theorem weighted_parameters (ε : ℝ) (he : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∀ (d q : ℕ) (β : ℝ), Thermal.Allowed ε d q β →
      let D := (1-β)*(d:ℝ)
      let S := (q:ℝ)-D
      0 < S ∧ D+S ≤ q ∧ ε*D ≤ S ∧ 1-β ≤ (1-ξ)*max 1 S := by
  obtain ⟨b,hb,hu,hm⟩ := Thermal.margin he
  refine ⟨b/2, by positivity, by linarith, ?_⟩
  intro d q β h D S
  have hβ := h.2.1
  have hq : 2 ≤ (q:ℝ) := by exact_mod_cast h.1
  have hs : 0 < S := lt_of_lt_of_le
    (by positivity : 0 < ε/(1+ε)*(q:ℝ)) (Thermal.surplus he h)
  have hc : 1/2 ≤ 1 - b/2 := by linarith
  refine ⟨hs,by unfold S; linarith,Thermal.slope h,?_⟩
  rcases hm d q β h with hq'|hβ'
  · have hq'' : (d:ℝ)+2 ≤ q := by exact_mod_cast hq'
    have hs' : 2 ≤ max 1 S := by
      refine le_trans ?_ (le_max_right _ _)
      unfold S D
      nlinarith [mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) d)]
    linarith [mul_le_mul hc hs' (by norm_num) (by linarith)]
  · have hmin := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) S)
      (by linarith : 0 ≤ 1-b/2)
    linarith

end Rising.Comparison
end

#print axioms Rising.Comparison.colorings
#print axioms Rising.Comparison.list_heat_bath
#print axioms Rising.Comparison.potts
#print axioms Rising.Comparison.weighted_parameters

