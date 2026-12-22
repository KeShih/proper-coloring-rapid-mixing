import Bit.Polynomial
import Bit.AssembleJob
import Bit.Exceptions

/-! Closure of the explicit resource bounds under polynomial growth. -/
namespace Bit.Work
namespace Growth

lemma p_growCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => growCost (N u)) :=
  Poly.mul hN (Poly.add (Poly.add (Poly.add (Poly.mul hN (Poly.add (Poly.const 1) (Poly.const 1)))
      (Poly.const 1)) (Poly.const 1)) (Poly.const 1))

lemma p_ballCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => ballCost (N u)) :=
  Poly.add (Poly.add hN (Poly.const 1)) (Poly.mul hN (p_growCost hN))

lemma p_tightCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => tightCost (N u)) :=
  Poly.add (Poly.mul hN (Poly.add (Poly.add (p_ballCost hN) (Poly.mul hN (Poly.add (Poly.add (Poly.mul
      (Poly.const 3) hN) (Poly.const 1)) (Poly.const 1)))) (Poly.const 1))) (Poly.mul (Poly.mul
      (Poly.const 6) hN) hN)

lemma p_deletedCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => deletedCost (N u)) :=
  Poly.mul hN (Poly.add (Poly.add (Poly.mul (Poly.const 6) hN) (Poly.const 8)) (Poly.const 1))

lemma p_rowsCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => rowsCost (N u)) :=
  Poly.add (Poly.mul hN (Poly.add (p_ballCost hN) (Poly.const 1))) (Poly.mul (Poly.mul hN hN) (Poly.add
      (Poly.mul (Poly.const 2) hN) (Poly.const 1)))

lemma p_subBound {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => subBound (N u)) :=
  Poly.mul (Poly.add hN (Poly.const 1)) (Poly.add hN (Poly.const 1))

lemma p_setup {n m p : ℕ → ℕ}
    (hn : Poly n) (hm : Poly m) (hp : Poly p) :
    Poly (fun u => setup (n u) (m u) (p u)) :=
  Poly.mul (Poly.mul (Poly.const 512) (Poly.add (Poly.add (Poly.mul hn hn) (Poly.mul hn (Poly.add hp
      (Poly.const 1)))) (Poly.const 1))) (Poly.add hm (Poly.const 1))

lemma p_planCost {r D s : ℕ → ℕ}
    (hr : Poly r) (hD : Poly D) (hs : Poly s) :
    Poly (fun u => planCost (r u) (D u) (s u)) :=
  Poly.add (Poly.const 256) (Poly.mul (Poly.const 16) (Poly.add (Poly.add (Poly.add hr hD) hs)
      (Poly.const 1)))

lemma p_pairBound {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => pairBound (N u)) :=
  Poly.add hN hN

lemma p_activityBound {N E : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) :
    Poly (fun u => activityBound (N u) (E u)) :=
  Poly.mul (Poly.mul (Poly.pow (Poly.const 2) 22) (Poly.pow hN 7)) (Poly.pow hE 3)

lemma p_errorBound {N E : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) :
    Poly (fun u => errorBound (N u) (E u)) :=
  Poly.mul (Poly.mul (Poly.pow (Poly.const 2) 5) hN) hE

lemma p_inverseBound {N E : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) :
    Poly (fun u => inverseBound (N u) (E u)) :=
  Poly.mul (Poly.mul (Poly.mul (Poly.const 4) hN) (Poly.add (Poly.const 1) (Poly.mul hN
      (p_activityBound hN hE)))) (p_errorBound hN hE)

lemma p_stepBound {N E : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) :
    Poly (fun u => stepBound (N u) (E u)) :=
  Poly.mul (Poly.mul (Poly.mul (Poly.const 8) (Poly.pow (Poly.add hN hN) 2)) (p_activityBound hN hE))
      (Poly.add (Poly.mul hN (Poly.mul (Poly.add hN (Poly.const 1)) (p_activityBound hN hE))) (Poly.mul
      (Poly.const 4) (p_inverseBound hN hE)))

lemma p_precisionBound {N E : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) :
    Poly (fun u => precisionBound (N u) (E u)) :=
  Poly.mul (Poly.mul (Poly.mul (Poly.const 2) (p_stepBound hN hE)) (Poly.add (Poly.add hN (Poly.mul
      (Poly.const 2) hN)) (Poly.const 1))) (p_inverseBound hN hE)

lemma p_batchBound {N D : ℕ → ℕ}
    (hN : Poly N) (hD : Poly D) :
    Poly (fun u => batchBound (N u) (D u)) :=
  Poly.mul (Poly.const 4) (Poly.add (p_subBound hN) hD)

lemma p_prepareCost {N E D : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) :
    Poly (fun u => prepareCost (N u) (E u) (D u)) :=
  Poly.add (p_tightCost hN) (Poly.add (p_deletedCost hN) (Poly.add (p_rowsCost hN) (Poly.mul
      (p_subBound hN) (Poly.add (Poly.add (p_setup hN hN hN) (p_planCost (p_pairBound hN)
      (p_precisionBound hN hE) (p_batchBound hN hD))) (Poly.const 1)))))

lemma p_cutCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => cutCost (N u)) :=
  Poly.add (Poly.mul (Poly.mul hN hN) (Poly.add (Poly.add (p_ballCost hN) (Poly.add (Poly.mul
      (Poly.const 4) hN) (Poly.const 5))) (Poly.const 1))) (Poly.pow hN 2)

lemma p_distCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => distCost (N u)) :=
  Poly.add (Poly.mul hN (Poly.add (Poly.add (p_ballCost hN) (Poly.const 1)) (Poly.const 1))) (Poly.add
      hN (Poly.const 1))

lemma p_availableCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => availableCost (N u)) :=
  Poly.mul hN (Poly.add (Poly.add (Poly.mul hN (Poly.add (Poly.const 2) (Poly.const 1))) (Poly.mul
      (Poly.const 3) hN)) (Poly.const 1))

lemma p_freeCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => freeCost (N u)) :=
  Poly.add (p_availableCost hN) (Poly.add (Poly.mul (Poly.const 2) hN) (Poly.const 1))

lemma p_paintCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => paintCost (N u)) :=
  Poly.add (Poly.mul hN (Poly.add (p_distCost hN) (Poly.const 1))) (Poly.add (Poly.mul hN (Poly.add
      (Poly.mul (Poly.const 4) hN) (Poly.const 1))) (Poly.add (Poly.mul hN (Poly.add (p_freeCost hN)
      (Poly.const 1))) (Poly.add hN (Poly.mul (Poly.const 3) hN))))

lemma p_blockCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => blockCost (N u)) :=
  Poly.add (Poly.mul hN (Poly.add (Poly.add (Poly.mul (Poly.const 3) (Poly.add hN hN)) (Poly.const 1))
      (Poly.const 1))) (Poly.add (Poly.mul hN (Poly.add (Poly.mul hN (Poly.add (Poly.const 4)
      (Poly.const 1))) (Poly.const 1))) (Poly.add (Poly.add (Poly.add (p_availableCost hN) (Poly.const
      1)) (Poly.const 1)) (Poly.const 5)))

lemma p_sidesCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => sidesCost (N u)) :=
  Poly.add (p_ballCost hN) (Poly.add (Poly.mul (Poly.const 5) hN) (Poly.const 1))

lemma p_pieceCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => pieceCost (N u)) :=
  Poly.add (Poly.mul hN (Poly.add (Poly.add (Poly.mul hN (Poly.add (Poly.const 5) (Poly.const 1)))
      (Poly.mul (Poly.const 3) hN)) (Poly.const 1))) (Poly.const 1)

lemma p_nodeCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => nodeCost (N u)) :=
  Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (p_cutCost hN) (p_paintCost hN))
      (p_blockCost hN)) (p_sidesCost hN)) (Poly.add (p_availableCost hN) (Poly.const 1))) (p_pieceCost
      hN)) (p_pieceCost hN)) (Poly.const 3)

lemma p_queryCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => queryCost (N u)) :=
  Poly.mul hN (Poly.add (Poly.add (p_ballCost hN) (Poly.mul (Poly.add (Poly.mul (Poly.const 2) hN)
      (Poly.const 1)) (p_nodeCost hN))) (Poly.const 1))

lemma p_fee {k : ℕ → ℕ}
    (hk : Poly k) :
    Poly (fun u => fee (k u)) :=
  Poly.mul (Poly.const 32) (Poly.pow (Poly.add (Poly.mul (Poly.const 2) hk) (Poly.const 4)) 3)

lemma p_reduceCost {N K : ℕ → ℕ}
    (hN : Poly N) (hK : Poly K) :
    Poly (fun u => reduceCost (N u) (K u)) :=
  Poly.mul hN (p_fee (Poly.add (Poly.add hK (Poly.mul hN (Poly.add hK (Poly.const 1)))) (Poly.const 1)))

lemma p_rowCost {M : ℕ → ℕ}
    (hM : Poly M) :
    Poly (fun u => rowCost (M u)) :=
  Poly.add (Poly.add (p_reduceCost hM (Poly.const 0)) (p_fee (Poly.add (Poly.add hM hM) (Poly.const
      1)))) (Poly.mul (Poly.const 2) hM)

lemma p_batchCost {N M K : ℕ → ℕ}
    (hN : Poly N) (hM : Poly M) (hK : Poly K) :
    Poly (fun u => batchCost (N u) (M u) (K u)) :=
  Poly.add (Poly.mul hN (Poly.add (p_rowCost hM) (Poly.const 1))) (Poly.add (Poly.mul hN (Poly.add
      (p_fee (Poly.add (Poly.add (Poly.add hM hM) (Poly.const 0)) (Poly.const 1))) (Poly.const 1)))
      (Poly.add (Poly.const 1) (Poly.add (p_reduceCost hN hK) (Poly.add (p_reduceCost hN (Poly.add hM
      hM)) (p_fee (Poly.add (Poly.add (Poly.mul hN hK) (Poly.mul hN (Poly.add hM hM))) (Poly.const
      1)))))))

lemma p_oneCost {N M K T : ℕ → ℕ}
    (hN : Poly N) (hM : Poly M) (hK : Poly K) (hT : Poly T) :
    Poly (fun u => oneCost (N u) (M u) (K u) (T u)) :=
  Poly.add (Poly.mul (Poly.mul hN hM) (Poly.add (Poly.add hT (Poly.const 8)) (Poly.const 1)))
      (p_batchCost hN hM hK)

lemma p_middleCost {n K : ℕ → ℕ}
    (hn : Poly n) (hK : Poly K) :
    Poly (fun u => middleCost (n u) (K u)) :=
  Poly.add (Poly.mul hn (Poly.add (p_fee (Poly.add (Poly.add hK hK) (Poly.const 1))) (Poly.const 1)))
      (Poly.add (Poly.mul hn (Poly.add (p_fee (Poly.add (Poly.add hK hK) (Poly.const 1))) (Poly.const
      1))) (Poly.const 3))

lemma p_medianCost {n K : ℕ → ℕ}
    (hn : Poly n) (hK : Poly K) :
    Poly (fun u => medianCost (n u) (K u)) :=
  Poly.add (Poly.add (Poly.mul hn (Poly.add (p_middleCost hn hK) (Poly.const 1))) (Poly.const 1))
      (Poly.const 1)

lemma p_batchWidth {n N k : ℕ → ℕ}
    (hn : Poly n) (hN : Poly N) (hk : Poly k) :
    Poly (fun u => batchWidth (n u) (N u) (k u)) :=
  Poly.add (Poly.mul hn hk) (Poly.mul hn (Poly.add hN hN))

lemma p_surveyCost {N M S K T : ℕ → ℕ}
    (hN : Poly N) (hM : Poly M) (hS : Poly S) (hK : Poly K) (hT : Poly T) :
    Poly (fun u => surveyCost (N u) (M u) (S u) (K u) (T u)) :=
  Poly.add (Poly.mul hS (Poly.add (Poly.add (p_oneCost hN hM hK hT) (Poly.const 4)) (Poly.const 1)))
      (p_medianCost hS (p_batchWidth hN hM hK))

lemma p_sampleBound {N E : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) :
    Poly (fun u => sampleBound (N u) (E u)) :=
  Poly.mul (Poly.mul (Poly.const 4) hN) (Poly.pow (p_inverseBound hN hE) 2)

lemma p_tossCost {D K : ℕ → ℕ}
    (hD : Poly D) (hK : Poly K) :
    Poly (fun u => tossCost (D u) (K u)) :=
  Poly.mul (Poly.add hD (Poly.const 16)) (p_fee (Poly.add (Poly.add hK hD) (Poly.const 3)))

lemma p_flagCost {N M K : ℕ → ℕ}
    (hN : Poly N) (hM : Poly M) (hK : Poly K) :
    Poly (fun u => flagCost (N u) (M u) (K u)) :=
  Poly.add (Poly.mul (Poly.mul hN hN) (Poly.add (p_tossCost hM (Poly.add hK (Poly.const 1)))
      (Poly.const 1))) (Poly.add (Poly.mul hN (Poly.add (p_tossCost hM hK) (Poly.const 1))) (Poly.const
      1))

lemma p_edgeCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => edgeCost (N u)) :=
  Poly.add (Poly.add (Poly.mul (Poly.mul hN hN) (Poly.add (Poly.const 4) (Poly.const 1))) (Poly.const
      1)) (Poly.add hN hN)

lemma p_eligibleCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => eligibleCost (N u)) :=
  Poly.add (p_edgeCost hN) (Poly.add (Poly.mul hN (Poly.add (Poly.const 5) (Poly.const 1))) (Poly.add
      (Poly.mul hN (Poly.add (Poly.const 1) (Poly.const 1))) (Poly.const 12)))

lemma p_sweepCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => sweepCost (N u)) :=
  Poly.add (Poly.mul hN (Poly.add (Poly.const 4) (Poly.const 1))) (Poly.mul hN (Poly.add (Poly.add
      (p_ballCost hN) (Poly.add (Poly.add (p_eligibleCost hN) (Poly.const 1)) (Poly.const 5)))
      (Poly.const 1)))

lemma p_prepCost {n D : ℕ → ℕ}
    (hn : Poly n) (hD : Poly D) :
    Poly (fun u => prepCost (n u) (D u)) :=
  Poly.add (Poly.add (Poly.mul (Poly.const 8) hn) (Poly.mul (Poly.add hD (Poly.const 4)) (p_fee
      (Poly.add hD (Poly.const 1))))) (Poly.const 3)

lemma p_moveCost {N M K : ℕ → ℕ}
    (hN : Poly N) (hM : Poly M) (hK : Poly K) :
    Poly (fun u => moveCost (N u) (M u) (K u)) :=
  Poly.add (Poly.add (p_flagCost hN hM hK) (Poly.add (p_sweepCost hN) (p_prepCost hN hM))) (Poly.const
      1)

lemma p_hitCost {N M T B K : ℕ → ℕ}
    (hN : Poly N) (hM : Poly M) (hT : Poly T) (hB : Poly B) (hK : Poly K) :
    Poly (fun u => hitCost (N u) (M u) (T u) (B u) (K u)) :=
  Poly.add (Poly.mul (Poly.const 16) (Poly.add (Poly.add hN (Poly.mul hT hB)) (Poly.const 1)))
      (Poly.add (Poly.add (Poly.mul hT (p_moveCost hN hM hK)) (Poly.const 1)) (Poly.const 5))

lemma p_ticketBound {N E : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) :
    Poly (fun u => ticketBound (N u) (E u)) :=
  Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.pow hN 2)
      (p_precisionBound hN hE)) (Poly.mul hN (p_precisionBound hN hE))) (Poly.const 1)) (p_pairBound
      hN)) (p_pairBound hN)) (p_precisionBound hN hE)) hN

lemma p_factorCost {N E D K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) (hK : Poly K) :
    Poly (fun u => factorCost (N u) (E u) (D u) (K u)) :=
  Poly.add (p_surveyCost hN (p_sampleBound hN hE) (Poly.add (Poly.mul (Poly.const 2) (p_batchBound hN
      hD)) (Poly.const 1)) hK (p_hitCost hN (p_precisionBound hN hE) (p_stepBound hN hE) (p_ticketBound
      hN hE) hK)) (p_planCost (p_pairBound hN) (p_precisionBound hN hE) (p_batchBound hN hD))

lemma p_parameterWidth {N K : ℕ → ℕ}
    (hN : Poly N) (hK : Poly K) :
    Poly (fun u => parameterWidth (N u) (K u)) :=
  Poly.add (Poly.add (Poly.add (Poly.const 100) (Poly.mul (Poly.const 10) hK)) (Poly.mul (Poly.const
      20) hN)) (p_subBound hN)

lemma p_partCost {N E D K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) (hK : Poly K) :
    Poly (fun u => partCost (N u) (E u) (D u) (K u)) :=
  p_factorCost hN hE hD (p_parameterWidth hN hK)

lemma p_weightCost {N K : ℕ → ℕ}
    (hN : Poly N) (hK : Poly K) :
    Poly (fun u => weightCost (N u) (K u)) :=
  Poly.add (Poly.mul hN (Poly.add (p_fee (Poly.add (Poly.add (Poly.const 0) hK) (Poly.const 1)))
      (Poly.const 1))) (Poly.add (Poly.add (p_reduceCost hN (Poly.add hK (Poly.const 1))) (p_fee
      (Poly.add (Poly.add hK (Poly.mul hN (Poly.add hK (Poly.const 1)))) (Poly.const 1)))) (Poly.add
      (Poly.mul (Poly.const 2) hN) (Poly.const 1)))

lemma p_weightWidth {N K : ℕ → ℕ}
    (hN : Poly N) (hK : Poly K) :
    Poly (fun u => weightWidth (N u) (K u)) :=
  Poly.add hK (Poly.mul hN (Poly.add hK (Poly.const 1)))

lemma p_estimateWidth {N E K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hK : Poly K) :
    Poly (fun u => estimateWidth (N u) (E u) (K u)) :=
  p_batchWidth hN (p_sampleBound hN hE) (p_parameterWidth hN hK)

lemma p_weightedCost {N E D K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) (hK : Poly K) :
    Poly (fun u => weightedCost (N u) (E u) (D u) (K u)) :=
  Poly.add (p_weightCost hN hK) (Poly.add (p_partCost hN hE hD hK) (p_fee (Poly.add (Poly.add
      (p_weightWidth hN hK) (p_estimateWidth hN hE hK)) (Poly.const 1))))

lemma p_fallbackCost {N E D K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) (hK : Poly K) :
    Poly (fun u => fallbackCost (N u) (E u) (D u) (K u)) :=
  Poly.add (Poly.mul hN (Poly.add (p_weightedCost hN hE hD hK) (Poly.const 1))) (p_reduceCost hN
      (Poly.add (p_weightWidth hN hK) (p_estimateWidth hN hE hK)))

lemma p_compCost {N E D K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) (hK : Poly K) :
    Poly (fun u => compCost (N u) (E u) (D u) (K u)) :=
  Poly.add (p_queryCost hN) (Poly.add (p_partCost hN hE hD hK) (p_fallbackCost hN hE hD hK))

lemma p_compWidth {N E K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hK : Poly K) :
    Poly (fun u => compWidth (N u) (E u) (K u)) :=
  Poly.add (p_estimateWidth hN hE hK) (Poly.mul hN (Poly.add (Poly.add (p_weightWidth hN hK)
      (p_estimateWidth hN hE hK)) (Poly.const 1)))

lemma p_directCost {N E D K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) (hK : Poly K) :
    Poly (fun u => directCost (N u) (E u) (D u) (K u)) :=
  Poly.add (p_partCost hN hE hD hK) (Poly.add (Poly.mul hN (Poly.add (p_compCost hN hE hD hK)
      (Poly.const 1))) (Poly.add (p_reduceCost hN (p_compWidth hN hE hK)) (p_fee (Poly.add (Poly.add
      (p_estimateWidth hN hE hK) (Poly.mul hN (p_compWidth hN hE hK))) (Poly.const 1)))))

lemma p_unitBound {N E D : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) :
    Poly (fun u => unitBound (N u) (E u) (D u)) :=
  Poly.mul (Poly.add (Poly.mul (Poly.const 2) (p_batchBound hN hD)) (Poly.const 1)) (Poly.mul (Poly.mul
      hN (p_sampleBound hN hE)) (Poly.mul (p_stepBound hN hE) (p_ticketBound hN hE)))

lemma p_tapeBound {N E D : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) :
    Poly (fun u => tapeBound (N u) (E u) (D u)) :=
  Poly.mul (p_subBound hN) (p_unitBound hN hE hD)

lemma p_jobCost {N E D K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hD : Poly D) (hK : Poly K) :
    Poly (fun u => jobCost (N u) (E u) (D u) (K u)) :=
  Poly.add (Poly.add (p_prepareCost hN hE hD) (Poly.add (p_queryCost hN) (Poly.add (p_directCost hN hE
      hD hK) (Poly.const 1)))) (Poly.add (Poly.add (Poly.mul (Poly.const 8) (Poly.pow hN 2)) (Poly.mul
      (Poly.const 4) (p_tapeBound hN hE hD))) (Poly.const 4))

lemma p_rankCost {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => rankCost (N u)) :=
  Poly.add (Poly.mul (Poly.const 4) (Poly.pow (Poly.add (Poly.add hN hN) (Poly.const 1)) 2)) (Poly.mul
      hN (Poly.add (Poly.mul hN (Poly.add (Poly.add (Poly.mul (Poly.const 4) hN) (Poly.mul (Poly.const
      2) hN)) (Poly.const 4))) (Poly.const 1)))

lemma p_resultWidth {N E K : ℕ → ℕ}
    (hN : Poly N) (hE : Poly E) (hK : Poly K) :
    Poly (fun u => resultWidth (N u) (E u) (K u)) :=
  Poly.add (p_estimateWidth hN hE hK) (Poly.mul hN (p_compWidth hN hE hK))

lemma p_branchN {N : ℕ → ℕ}
    (hN : Poly N) :
    Poly (fun u => branchN (N u)) :=
  Poly.add (Poly.add (Poly.add (Poly.mul hN (Poly.add hN (Poly.const 1))) hN) (Poly.mul (Poly.mul hN
      (Poly.add hN (Poly.const 1))) (Poly.add hN (Poly.const 1)))) (Poly.const 2)

lemma p_branchK {K r : ℕ → ℕ}
    (hK : Poly K) (hr : Poly r) :
    Poly (fun u => branchK (K u) (r u)) :=
  Poly.add (Poly.add hK hr) (Poly.const 1)

end Growth
end Bit.Work
