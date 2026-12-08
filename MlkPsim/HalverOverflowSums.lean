import MlkPsim.FormulaNetworkEquality
import MlkPsim.MaskedComplementCertificates
import MlkPsim.MaskedConstantCounters
import MlkPsim.CounterSumCongruence
import MlkPsim.HalverOverflowCertificates
import MlkPsim.CommonCounterSeparator

namespace MlkPsim.LK.HalverOverflowSums
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant
open FinitePaddedCounting (counter counter_width)
variable {m : Nat}

def output (H : Net (2*m)) (F : FormulaWires (2*m)) := H.runFormula F
def X (R : Nat) (F : FormulaWires (2*m)) := counter R F
def Y (R : Nat) (F : FormulaWires (2*m)) := counter R (ComplementCounting.complement F)
def O (R : Nat) (H : Net (2*m)) (F : FormulaWires (2*m)) := counter R (output H F)
def L (R : Nat) (H : Net (2*m)) (F : FormulaWires (2*m)) := counter R (FiniteMaskPartition.selected (SeparatorMasks.bad m false) (output H F))
def right (R : Nat) (H : Net (2*m)) (F : FormulaWires (2*m)) := counter R (FiniteMaskPartition.selected (SeparatorMasks.bad m true) (output H F))
def Z (R : Nat) (H : Net (2*m)) (F : FormulaWires (2*m)) := counter R (FiniteMaskPartition.selected (SeparatorMasks.bad m true) (ComplementCounting.complement (output H F)))

theorem right_complement (m : Nat) : (fun i : Fin (2*m) => !(SeparatorMasks.bad m false i))=SeparatorMasks.bad m true := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [SeparatorMasks.bad,ChoppedHalverCounting.bad,Bool.false_eq_true,↓reduceIte,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem count_right (m : Nat) : Counting.count (SeparatorMasks.bad m true : Fin (2*m) → Bool)=m := by
  have h := Expander.RotationGraph.count_complement (SeparatorMasks.bad m false : Fin (2*m) → Bool)
  rw [right_complement m] at h
  have hL : Counting.count (SeparatorMasks.bad m false : Fin (2*m) → Bool)=m := by
    change Counting.count (fun i : Fin (2*m) => decide (i.val<2*m-m))=m
    rw [show 2*m-m=m by omega,Counting.count_prefix,Nat.min_eq_right (by omega : m≤2*m)]
  omega

def outputPartition (R : Nat) (H : Net (2*m)) (F : FormulaWires (2*m)) :
    Proof [] [sumEq (1+2*R) (O R H F) (FiniteMaskPartition.zero R) (L R H F) (right R H F)] :=
  DAG.castProof rfl (by rw [FiniteMaskPartition.formula,FiniteMaskPartition.remainder,right_complement m]; rfl)
    (FiniteMaskPartition.prove R (SeparatorMasks.bad m false) (output H F))

def outputEquality (R : Nat) (hN : 2*m≤2^R) (H : Net (2*m)) (F : FormulaWires (2*m)) :
    Proof [] [pairEq (1+2*R) (O R H F) (X R F)] :=
  CounterEqualityConjugation.inverse (1+2*R) (X R F) (O R H F) (counter_width _ _) (counter_width _ _)
    (FormulaNetworkEquality.prove R hN H F)

def leftSum (R : Nat) (hN : 2*m≤2^R) (H : Net (2*m)) (F : FormulaWires (2*m)) :
    Proof [] [sumEq (1+2*R) (L R H F) (right R H F) (X R F) zeroPair] :=
  CounterSumCongruence.prove (1+2*R) true (O R H F) (FiniteMaskPartition.zero R) (L R H F) (right R H F)
    (X R F) zeroPair (L R H F) (right R H F)
    (counter_width _ _) (build_width _ _) (counter_width _ _) (counter_width _ _)
    (counter_width _ _) (zeroPair_width _) (counter_width _ _) (counter_width _ _)
    (outputPartition R H F) (outputEquality R hN H F) (ConstantCounterCanonical.zeroProof R)
    (reflRule _ _ (counter_width _ _)) (reflRule _ _ (counter_width _ _))

def rightComplement (R : Nat) (H : Net (2*m)) (F : FormulaWires (2*m)) :
    Proof [] [sumEq (1+2*R) (right R H F) (Z R H F)
      (MaskedConstantCounters.counter (n:=2*m) R (SeparatorMasks.bad m true) false)
      (MaskedConstantCounters.counter (n:=2*m) R (SeparatorMasks.bad m true) true)] :=
  MaskedComplementCertificates.prove R (SeparatorMasks.bad m true) (output H F) (fun _ => .top)

def rightPositive (R : Nat) (hN : 2*m≤2^R) : Proof [] [pairEq (1+2*R)
    (MaskedConstantCounters.counter (n:=2*m) R (SeparatorMasks.bad m true) false) (natPair (1+2*R) m)] :=
  DAG.castProof rfl (by simp only [MaskedConstantCounters.formula,MaskedConstantCounters.target,Bool.false_eq_true,↓reduceIte,count_right])
    (MaskedConstantCounters.prove R hN (SeparatorMasks.bad m true) false)

def rightSum (R : Nat) (hN : 2*m≤2^R) (H : Net (2*m)) (F : FormulaWires (2*m)) :
    Proof [] [sumEq (1+2*R) (right R H F) (Z R H F) (natPair (1+2*R) m) zeroPair] :=
  CounterSumCongruence.prove (1+2*R) false (right R H F) (Z R H F)
    (MaskedConstantCounters.counter (n:=2*m) R (SeparatorMasks.bad m true) false) (MaskedConstantCounters.counter (n:=2*m) R (SeparatorMasks.bad m true) true)
    (right R H F) (Z R H F) (natPair (1+2*R) m) zeroPair
    (counter_width _ _) (counter_width _ _) (counter_width _ _) (counter_width _ _)
    (counter_width _ _) (counter_width _ _) (natPair_width _ _) (zeroPair_width _)
    (rightComplement R H F) (reflRule _ _ (counter_width _ _)) (reflRule _ _ (counter_width _ _))
    (rightPositive R hN) (MaskedConstantCounters.prove R hN (SeparatorMasks.bad m true) true)

def inputSum (R : Nat) (hN : 2*m≤2^R) (F : FormulaWires (2*m)) :
    Proof [] [sumEq (1+2*R) (X R F) (Y R F) (natPair (1+2*R) (2*m)) zeroPair] :=
  CounterSumCongruence.prove (1+2*R) false (X R F) (Y R F)
    (FiniteConstantCounters.positive R (2*m)) (FiniteConstantCounters.negative R (2*m))
    (X R F) (Y R F) (natPair (1+2*R) (2*m)) zeroPair
    (counter_width _ _) (counter_width _ _) (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _)
    (counter_width _ _) (counter_width _ _) (natPair_width _ _) (zeroPair_width _)
    (FiniteComplementCertificates.partitionProof R F) (reflRule _ _ (counter_width _ _)) (reflRule _ _ (counter_width _ _))
    (ConstantCounterCanonical.positiveProof R (2*m) hN) (ConstantCounterCanonical.negativeProof R (2*m) hN)

def prove (R : Nat) (hN : 2*m≤2^R) (H : Net (2*m)) (F : FormulaWires (2*m)) :
    Proof [] [HalverOverflowNumeric.sums (1+2*R) m (X R F) (Y R F) (L R H F) (right R H F) (Z R H F)] :=
  .andR _ _ (leftSum R hN H F) (.andR _ _ (rightSum R hN H F) (inputSum R hN F))
end MlkPsim.LK.HalverOverflowSums
