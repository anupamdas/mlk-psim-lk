import MlkPsim.GlobalSquaredHistogramBounds
import MlkPsim.HistogramCopiesTranspose

/-! A closed ordinary-LK identity from squared local port counts to a
weighted sum of the original vertex histogram-bin counters. -/
namespace MlkPsim.LK.SquaredHistogramBins
open CarrySave BalancedCarrySave PermutationCounting CountingEquality

def labels (r q w : Nat) (A : Fin (2^r) → Family q) (v : Fin (2^r)) : Word :=
  pad w (LocalSquaredHistogram.word q (A v))

def bins (r q w : Nat) (A : Fin (2^r) → Family q) : Pair :=
  HistogramCopiesTranspose.weighted r w (2*w) (fun k => k^2)
    (HistogramCopiesTranspose.bin r w (labels r q w A))

theorem rows_eq (r q w : Nat) (A : Fin (2^r) → Family q) :
    HistogramCopiesTranspose.rows r w (2*w) (fun k => k^2) (labels r q w A)=
      GlobalSquaredHistogram.right r q w A := by
  apply CounterMatrixStructure.sum_congr
  intro i hi
  apply Subtype.ext
  rw [CounterMatrixStructure.rowLeaf_below _ _ _ i hi]
  change _=LocalSquaredHistogram.right q w (GlobalSquaredHistogram.input r q A i)
  rw [GlobalSquaredHistogram.input_below _ _ _ i hi]
  rfl

theorem right_width (r q w : Nat) (A : Fin (2^r) → Family q) :
    PairWidth (bins r q w A) (1+2*((w+2*w)+r)) := by
  rw [Nat.add_comm (w+2*w) r]
  exact WeightedPairSum.width _ _ _

def transposeProof (r q w : Nat) (A : Fin (2^r) → Family q) :
    Proof [] [pairEq (1+2*((w+2*w)+r)) (GlobalSquaredHistogram.right r q w A) (bins r q w A)] :=
  DAG.castProof rfl (by
    unfold HistogramCopiesTranspose.formula
    rw [rows_eq,Nat.add_comm r (w+2*w)]
    rfl)
    (HistogramCopiesTranspose.prove r w (2*w) (fun k => k^2) (labels r q w A))

def formula (r q w : Nat) (A : Fin (2^r) → Family q) : Formula :=
  pairEq (1+2*((w+2*w)+r)) (GlobalSquaredHistogram.left r q w A) (bins r q w A)

def prove (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) : Proof [] [formula r q w A] :=
  (transRule (1+2*((w+2*w)+r)) (GlobalSquaredHistogram.left r q w A)
    (GlobalSquaredHistogram.right r q w A) (bins r q w A)
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (right_width r q w A)).applyClosedTwo
    (GlobalSquaredHistogram.prove r q w hw A) (transposeProof r q w A)

theorem labels_bounded (r q w K : Nat) (A : Fin (2^r) → Family q) (hK : 1≤K)
    (hA : ∀v i, (A v i).size≤K) (v : Fin (2^r)) :
    Bounded (labels r q w A v) (26^(2+2*q)*(2^q)^10*K) :=
  pad_bounded _ _ _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.two_pow_pos q))) hK)
    (LocalSquaredHistogram.word_bounded q K (A v) hK (hA v))

theorem transposeProof_symbols (r q w K : Nat) (A : Fin (2^r) → Family q) (hK : 1≤K)
    (hA : ∀v i, (A v i).size≤K) :
    (transposeProof r q w A).symbols≤
      2^162*(CountingSplit.splitLeafBudget+1)*(2^((w+2*w)+r))^86*GlobalSquaredHistogram.bitCoefficient q w*K := by
  simp only [transposeProof,DAG.castProof_symbols]
  have h := HistogramCopiesTranspose.prove_symbols r w (2*w) _ (fun k => k^2) (labels r q w A)
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.two_pow_pos q))) hK)
    (labels_bounded r q w K A hK hA)
  rw [Nat.add_comm r (w+2*w)] at h
  apply Nat.le_trans h
  have hc : (10*w+1)*(26^(2+2*q)*(2^q)^10*K)≤GlobalSquaredHistogram.bitCoefficient q w*K := by
    unfold GlobalSquaredHistogram.bitCoefficient
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  simp only [Nat.mul_assoc] at hc ⊢
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))

theorem bins_bounded (r q w K : Nat) (A : Fin (2^r) → Family q) (hK : 1≤K)
    (hA : ∀v i, (A v i).size≤K) : PairBounded (bins r q w A)
      ((2^((w+2*w)+r))^10*(GlobalSquaredHistogram.leafCoefficient q w*K)) := by
  unfold bins
  rw [←HistogramCopiesTranspose.columns_eq,CounterMatrixStructure.columns_flatten]
  have hM : 1≤GlobalSquaredHistogram.bitCoefficient q w*K := Nat.mul_pos (GlobalSquaredHistogram.bitCoefficient_pos q w) hK
  have h := FiniteCounting.counter_bounded_polynomial (r+(w+2*w))
    (CounterTransposeCertificates.columns r (w+2*w) (fun v => HistogramWeightCopies.family w (2*w) (fun k => k^2) (labels r q w A v)))
    (GlobalSquaredHistogram.bitCoefficient q w*K) hM (by
      intro j
      apply Nat.le_trans (HistogramWeightCopies.family_size w (2*w) _ _ _
        (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.two_pow_pos q))) hK)
        (labels_bounded r q w K A hK hA _) _)
      unfold GlobalSquaredHistogram.bitCoefficient
      simp only [Nat.add_mul,Nat.mul_assoc]
      omega)
  have hc : GlobalSquaredHistogram.bitCoefficient q w≤GlobalSquaredHistogram.leafCoefficient q w :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.two_pow_pos _))
  have hn : (2^(r+(w+2*w)))^10=(2^((w+2*w)+r))^10 := by rw [Nat.add_comm r (w+2*w)]
  rw [hn] at h
  have hm := Nat.mul_le_mul_left ((2^((w+2*w)+r))^10) (Nat.mul_le_mul_right K hc)
  exact ⟨bounded_mono _ hm h.1,bounded_mono _ hm h.2⟩

def coefficient (q w : Nat) (hw : 2+2*q≤w) : Nat :=
  (CountingSplit.splitLeafBudget+1)*(GlobalSquaredHistogram.coefficient q w hw+1)

theorem prove_symbols (r q w K : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q)
    (hK : 1≤K) (hA : ∀v i, (A v i).size≤K) :
    (prove r q w hw A).symbols≤2^166*(2^((w+2*w)+r))^86*coefficient q w hw*K := by
  let R := (w+2*w)+r
  let M := GlobalSquaredHistogram.leafCoefficient q w*K
  have hM : 1≤M := Nat.mul_pos (GlobalSquaredHistogram.leafCoefficient_pos q w) hK
  have hl := GlobalSquaredHistogram.total_bounded (w+2*w) r M (GlobalSquaredHistogram.leftLeaf r q w A) hM
    (GlobalSquaredHistogram.leftLeaf_bounded r q w K A hK hA)
  have hr := GlobalSquaredHistogram.total_bounded (w+2*w) r M (GlobalSquaredHistogram.rightLeaf r q w A) hM
    (GlobalSquaredHistogram.rightLeaf_bounded r q w K A hK hA)
  have hb := bins_bounded r q w K A hK hA
  have ht := transRule_symbols (1+2*R) ((2^R)^10*M) (GlobalSquaredHistogram.left r q w A)
    (GlobalSquaredHistogram.right r q w A) (bins r q w A)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos R)) hM)
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (right_width r q w A) hl hr hb
  have ht' := GlobalConservationBounds.trans_substitution_polynomial R M
  have h1 := GlobalSquaredHistogram.prove_symbols r q w K hw A hK hA
  have h2 := transposeProof_symbols r q w K A hK hA
  have h3 := applyClosedTwo_symbols_le
    (transRule (1+2*R) (GlobalSquaredHistogram.left r q w A) (GlobalSquaredHistogram.right r q w A) (bins r q w A)
      (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _) (right_width r q w A))
    (GlobalSquaredHistogram.prove r q w hw A) (transposeProof r q w A)
  have hc0 : GlobalSquaredHistogram.leafCoefficient q w≤GlobalSquaredHistogram.coefficient q w hw := by
    unfold GlobalSquaredHistogram.coefficient; omega
  have hc1 : GlobalSquaredHistogram.coefficient q w hw≤coefficient q w hw := by
    unfold coefficient
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  have hc2 : (CountingSplit.splitLeafBudget+1)*GlobalSquaredHistogram.bitCoefficient q w≤coefficient q w hw := by
    apply Nat.mul_le_mul_left
    have h : GlobalSquaredHistogram.bitCoefficient q w≤GlobalSquaredHistogram.leafCoefficient q w :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.two_pow_pos (w+2*w)))
    omega
  have hs1 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^160)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 85≤86)) hc1))
  have hs2 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^162*(2^R)^86) hc2)
  have hs3 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^46)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 44≤86)) (Nat.le_trans hc0 hc1)))
  have hs4 := Nat.mul_le_mul_right ((2^R)^86*coefficient q w hw*K)
    (by decide : 2^160+2^162+6*2^46≤2^166)
  have he : 2^162*(2^R)^86*((CountingSplit.splitLeafBudget+1)*GlobalSquaredHistogram.bitCoefficient q w)*K=
      2^162*(CountingSplit.splitLeafBudget+1)*(2^R)^86*GlobalSquaredHistogram.bitCoefficient q w*K := by ac_rfl
  rw [he] at hs2
  change (prove r q w hw A).symbols≤_ at h3
  change (prove r q w hw A).symbols≤2^166*(2^R)^86*coefficient q w hw*K
  dsimp only [M] at *
  change (GlobalSquaredHistogram.prove r q w hw A).symbols≤2^160*(2^R)^85*GlobalSquaredHistogram.coefficient q w hw*K at h1
  change (transposeProof r q w A).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^R)^86*GlobalSquaredHistogram.bitCoefficient q w*K at h2
  simp only [Nat.mul_assoc,Nat.add_mul] at ht ht' h1 h2 hs1 hs2 hs3 hs4 ⊢
  omega

theorem prove_symbols_polynomial (r q w K : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q)
    (hK : 1≤K) (hA : ∀v i, (A v i).size≤K) :
    (prove r q w hw A).symbols≤
      (2^166*(2^(w+2*w))^86*coefficient q w hw)*(2^r)^86*K := by
  have h := prove_symbols r q w K hw A hK hA
  have he : 2^166*(2^((w+2*w)+r))^86*coefficient q w hw*K=
      (2^166*(2^(w+2*w))^86*coefficient q w hw)*(2^r)^86*K := by
    rw [Nat.pow_add,Nat.mul_pow]
    ac_rfl
  rwa [he] at h

end MlkPsim.LK.SquaredHistogramBins
