import Bit.ExceptionalJob

/-! Growth under splitting and recombination. -/
namespace Bit.Work
namespace Growth

lemma p_supportCost {n : ℕ → ℕ}
    (hn : Poly n) :
    Poly (fun u => supportCost (n u)) :=
  Poly.mul (Poly.const 8) (Poly.pow (Poly.add hn (Poly.const 1)) 2)

lemma p_listCost {n : ℕ → ℕ}
    (hn : Poly n) :
    Poly (fun u => listCost (n u)) :=
  Poly.add (Poly.add (p_rankCost hn) (p_jobCost hn hn hn hn)) (p_supportCost hn)

lemma p_copyMass {m r : ℕ → ℕ}
    (hm : Poly m) (hr : Poly r) :
    Poly (fun u => copyMass (m u) (r u)) :=
  Poly.add (Poly.add (Poly.add (Poly.add (p_branchN hm) (Poly.mul (Poly.mul hm (Poly.add hm (Poly.const
      1))) hm)) (p_branchK hm hr)) hm) (Poly.add (Poly.add hr (Poly.const 1)) hm)

lemma p_oneWidth {m : ℕ → ℕ}
    (hm : Poly m) :
    Poly (fun u => oneWidth (m u)) :=
  Poly.add (p_resultWidth hm hm hm) (Poly.mul hm hm)

lemma p_exceptionCost {M : ℕ → ℕ}
    (hM : Poly M) :
    Poly (fun u => exceptionCost (M u)) :=
  Poly.mul hM (Poly.add (Poly.add (Poly.add (p_reduceCost hM (Poly.add hM (Poly.const 1))) (p_fee
      (Poly.add (Poly.add hM (Poly.mul hM (Poly.add (Poly.add hM (Poly.const 1)) (Poly.const 1))))
      (Poly.const 1)))) (Poly.add (Poly.add (Poly.mul hM (p_fee (Poly.add (Poly.add (Poly.const 0) hM)
      (Poly.const 1)))) hM) (Poly.const 2))) (Poly.const 1))

lemma p_enumCost {n m r : ℕ → ℕ}
    (hn : Poly n) (hm : Poly m) (hr : Poly r) :
    Poly (fun u => enumCost (n u) (m u) (r u)) :=
  Poly.mul (Poly.mul (Poly.const 32) (Poly.pow (Poly.add (Poly.add hn hm) (Poly.const 1)) 3)) (Poly.add
      hr (Poly.const 1))

lemma p_branchTime {m r : ℕ → ℕ}
    (hm : Poly m) (hr : Poly r) :
    Poly (fun u => branchTime (m u) (r u)) :=
  Poly.add (Poly.add (Poly.mul hr (Poly.add (p_listCost (p_copyMass hm hr)) (Poly.const 1)))
      (p_reduceCost hr (p_oneWidth (p_copyMass hm hr)))) (Poly.add (p_exceptionCost hm) (p_enumCost hm
      hm hr))

lemma p_exceptionLength {N E D r : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) (hr : Poly r) :
    Poly (fun u => exceptionLength (N u) (E u) (D u) (r u)) :=
  Poly.mul hr (p_tapeBound (p_branchN hN) hE (Poly.add (Poly.add hr (Poly.const 1)) hD))

lemma p_exceptionWidth {N E K r : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hK : Poly K) (hr : Poly r) :
    Poly (fun u => exceptionWidth (N u) (E u) (K u) (r u)) :=
  Poly.mul hr (Poly.add (Poly.add (p_resultWidth (p_branchN hN) hE (p_branchK hK hr)) (Poly.mul
      (p_branchN hN) (p_branchK hK hr))) (Poly.const 1))

lemma p_charge {i b t : ℕ → ℕ}
    (hi : Poly i) (hb : Poly b) (ht : Poly t) :
    Poly (fun u => charge (i u) (b u) (t u)) :=
  Poly.mul (Poly.add ht (Poly.const 1)) (p_fee (Poly.add (Poly.add (Poly.add hi hb) ht) (Poly.const 2)))

lemma p_allowance {m b t k : ℕ → ℕ}
    (hm : Poly m) (hb : Poly b) (ht : Poly t) (hk : Poly k) :
    Poly (fun u => allowance (m u) (b u) (t u) (k u)) :=
  Poly.add (Poly.add hb (p_charge hm hb ht)) hk

end Growth
end Bit.Work
