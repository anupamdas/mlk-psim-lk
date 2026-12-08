import MlkPsim.ProductCounterSyntax

/-! The original unpadded product counter now has a closed ordinary-LK
connection to the actual weighted histogram bins. -/
namespace MlkPsim.LK.ProductHistogramCertificates
open CarrySave BalancedCarrySave PermutationCounting CountingEquality ProductCounterSyntax

def source (r q : Nat) (A : Fin (2^r) → Family q) : Pair :=
  BlockPaddingCertificates.source r (q+q) (fun v => LocalSquaredHistogram.products q (A v))

theorem height_eq (r q w : Nat) (hw : 2+2*q≤w) : r+(padding q w+(q+q))=(w+2*w)+r := by
  rw [padding_add q w hw,Nat.add_comm r]

theorem source_width (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) :
    PairWidth (source r q A) (1+2*((w+2*w)+r)) :=
  CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _)

def paddingProof (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) :
    Proof [] [pairEq (1+2*((w+2*w)+r)) (source r q A) (GlobalSquaredHistogram.left r q w A)] :=
  DAG.castProof rfl (by
    unfold BlockPaddingCertificates.formula
    rw [target_squared r q w hw A,height_eq r q w hw]
    rfl)
    (BlockPaddingCertificates.prove r (q+q) (padding q w) (fun v => LocalSquaredHistogram.products q (A v)))

def formula (r q w : Nat) (A : Fin (2^r) → Family q) : Formula :=
  pairEq (1+2*((w+2*w)+r)) (source r q A) (SquaredHistogramBins.bins r q w A)

def prove (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) : Proof [] [formula r q w A] :=
  (transRule (1+2*((w+2*w)+r)) (source r q A) (GlobalSquaredHistogram.left r q w A) (SquaredHistogramBins.bins r q w A)
    (source_width r q w hw A) (WeightedPairSum.width _ _ _) (SquaredHistogramBins.right_width r q w A)).applyClosedTwo
    (paddingProof r q w hw A) (SquaredHistogramBins.prove r q w hw A)

theorem products_size (r q K : Nat) (A : Fin (2^r) → Family q) (hK : 1≤K)
    (hA : ∀v i, (A v i).size≤K) (v : Fin (2^r)) (i : Fin (2^(q+q))) :
    (LocalSquaredHistogram.products q (A v) i).size≤3*K := by
  have h1 := hA v (BoundaryCountingCertificates.decode q q i).1
  have h2 := hA v (BoundaryCountingCertificates.decode q q i).2
  simp only [LocalSquaredHistogram.products,Formula.size]
  omega

theorem paddingProof_symbols (r q w K : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q)
    (hK : 1≤K) (hA : ∀v i, (A v i).size≤K) :
    (paddingProof r q w hw A).symbols≤
      2^166*(CountingSplit.splitLeafBudget+1)*(2^((w+2*w)+r))^86*(3*K) := by
  simp only [paddingProof,DAG.castProof_symbols]
  have h := BlockPaddingCertificates.prove_symbols r (q+q) (padding q w) (3*K)
    (fun v => LocalSquaredHistogram.products q (A v)) (by omega) (products_size r q K A hK hA)
  rwa [height_eq r q w hw] at h

theorem source_bounded (r q w K : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q)
    (hK : 1≤K) (hA : ∀v i, (A v i).size≤K) : PairBounded (source r q A)
      ((2^((w+2*w)+r))^10*(GlobalSquaredHistogram.leafCoefficient q w*K)) := by
  have hc : 3≤GlobalSquaredHistogram.leafCoefficient q w := by
    have h : GlobalSquaredHistogram.bitCoefficient q w≤GlobalSquaredHistogram.leafCoefficient q w :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.two_pow_pos _))
    unfold GlobalSquaredHistogram.bitCoefficient at h
    omega
  have h := BlockPaddingCertificates.source_bounded r (q+q) (padding q w)
    (GlobalSquaredHistogram.leafCoefficient q w*K) (fun v => LocalSquaredHistogram.products q (A v))
    (Nat.mul_pos (GlobalSquaredHistogram.leafCoefficient_pos q w) hK)
    (fun v i => Nat.le_trans (products_size r q K A hK hA v i) (Nat.mul_le_mul_right K hc))
  rwa [height_eq r q w hw] at h

def coefficient (q w : Nat) (hw : 2+2*q≤w) : Nat :=
  SquaredHistogramBins.coefficient q w hw+3*(CountingSplit.splitLeafBudget+1)+GlobalSquaredHistogram.leafCoefficient q w+1

theorem prove_symbols (r q w K : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q)
    (hK : 1≤K) (hA : ∀v i, (A v i).size≤K) :
    (prove r q w hw A).symbols≤2^170*(2^((w+2*w)+r))^86*coefficient q w hw*K := by
  let R := (w+2*w)+r
  let M := GlobalSquaredHistogram.leafCoefficient q w*K
  have hM : 1≤M := Nat.mul_pos (GlobalSquaredHistogram.leafCoefficient_pos q w) hK
  have hl := GlobalSquaredHistogram.total_bounded (w+2*w) r M (GlobalSquaredHistogram.leftLeaf r q w A) hM
    (GlobalSquaredHistogram.leftLeaf_bounded r q w K A hK hA)
  have ht := transRule_symbols (1+2*R) ((2^R)^10*M) (source r q A)
    (GlobalSquaredHistogram.left r q w A) (SquaredHistogramBins.bins r q w A)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos R)) hM) (source_width r q w hw A)
    (WeightedPairSum.width _ _ _) (SquaredHistogramBins.right_width r q w A)
    (source_bounded r q w K hw A hK hA) hl (SquaredHistogramBins.bins_bounded r q w K A hK hA)
  have ht' := GlobalConservationBounds.trans_substitution_polynomial R M
  have h1 := paddingProof_symbols r q w K hw A hK hA
  have h2 := SquaredHistogramBins.prove_symbols r q w K hw A hK hA
  have h3 := applyClosedTwo_symbols_le
    (transRule (1+2*R) (source r q A) (GlobalSquaredHistogram.left r q w A) (SquaredHistogramBins.bins r q w A)
      (source_width r q w hw A) (WeightedPairSum.width _ _ _) (SquaredHistogramBins.right_width r q w A))
    (paddingProof r q w hw A) (SquaredHistogramBins.prove r q w hw A)
  have hc1 : 3*(CountingSplit.splitLeafBudget+1)≤coefficient q w hw := by unfold coefficient; omega
  have hc2 : SquaredHistogramBins.coefficient q w hw≤coefficient q w hw := by unfold coefficient; omega
  have hc3 : GlobalSquaredHistogram.leafCoefficient q w≤coefficient q w hw := by unfold coefficient; omega
  have hs1 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^166*(2^R)^86) hc1)
  have hs2 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^166*(2^R)^86) hc2)
  have hs3 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^46)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 44≤86)) hc3))
  have hs4 := Nat.mul_le_mul_right ((2^R)^86*coefficient q w hw*K) (by decide : 2^166+2^166+6*2^46≤2^170)
  have he : 2^166*(2^R)^86*(3*(CountingSplit.splitLeafBudget+1))*K=
      2^166*(CountingSplit.splitLeafBudget+1)*(2^R)^86*(3*K) := by ac_rfl
  rw [he] at hs1
  change (prove r q w hw A).symbols≤_ at h3
  change (prove r q w hw A).symbols≤2^170*(2^R)^86*coefficient q w hw*K
  change (paddingProof r q w hw A).symbols≤2^166*(CountingSplit.splitLeafBudget+1)*(2^R)^86*(3*K) at h1
  change (SquaredHistogramBins.prove r q w hw A).symbols≤2^166*(2^R)^86*SquaredHistogramBins.coefficient q w hw*K at h2
  dsimp only [M] at *
  simp only [Nat.mul_assoc,Nat.add_mul] at ht ht' h1 h2 hs1 hs2 hs3 hs4 ⊢
  omega

end MlkPsim.LK.ProductHistogramCertificates
