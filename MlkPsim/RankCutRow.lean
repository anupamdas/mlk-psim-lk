import MlkPsim.RankCutBounds

namespace MlkPsim.LK.RankCutRow
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates BalancedThresholds OccurrenceTailInvariant

def row (W k : Nat) (Z P0 P1 : Pair) (A : Formula) : Formula := .disj
  (.conj (.neg A) (pairThreshold W k P0))
  (.conj A (BinaryThresholds.threshold (W+2) k (sumWord W Z P1)))
def zeroTail (W k : Nat) (P0 : Pair) (A : Formula) := OccurrenceTailStepSyntax.selected W k P0 (.neg A)

theorem row_actual {n : Nat} (r k : Nat) (F : Fin n → Formula) (i : Fin n) :
    RankCutSyntax.family r k F i=row (1+2*r) k (RankCutSyntax.totalZero r F)
      (RankCutSyntax.zeroPrefix r i.val F) (PrefixCounterUpdate.counter r i.val F) (F i) := rfl
theorem zeroTail_actual {n : Nat} (r k : Nat) (F : Fin n → Formula) (i : Fin n) :
    OccurrenceTailCertificates.family r k (RankCutSyntax.negative F) i=
      zeroTail (1+2*r) k (RankCutSyntax.zeroPrefix r i.val F) (F i) := rfl

theorem row_subst (σ : Nat → Formula) (W k : Nat) (Z P0 P1 : Pair) (A : Formula) :
    (row W k Z P0 P1 A).subst σ=row W k (substPair σ Z) (substPair σ P0) (substPair σ P1) (A.subst σ) := by
  simp only [row,Formula.subst,pairThreshold_subst,BinaryThresholds.threshold_subst,sumWord_subst]
theorem zeroTail_subst (σ : Nat → Formula) (W k : Nat) (P0 : Pair) (A : Formula) :
    (zeroTail W k P0 A).subst σ=zeroTail W k (substPair σ P0) (A.subst σ) := by
  simp only [zeroTail,OccurrenceTailStepSyntax.selected_subst,Formula.subst]
theorem row_pad (W k : Nat) (Z P0 P1 : Pair) (A : Formula) (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) :
    row W k (pad W Z.1,pad W Z.2) (pad W P0.1,pad W P0.2) (pad W P1.1,pad W P1.2) A=row W k Z P0 P1 A := by
  simp only [row,pairThreshold_pad W k P0 h0,sumWord_pad W Z P1 hZ h1]
theorem zeroTail_pad (W k : Nat) (P0 : Pair) (A : Formula) (h0 : PairWidth P0 W) :
    zeroTail W k (pad W P0.1,pad W P0.2) A=zeroTail W k P0 A := by
  simp only [zeroTail,OccurrenceTailStepSyntax.selected,pairThreshold_pad W k P0 h0]
theorem condition_pad (W z : Nat) (Z : Pair) (hZ : PairWidth Z W) :
    CountingEquality.pairEq W (pad W Z.1,pad W Z.2) (natPair W z)=CountingEquality.pairEq W Z (natPair W z) := by
  simp only [CountingEquality.pairEq,add_pad W W W Z.1 Z.2 hZ.1 hZ.2]

theorem row_atoms (P : Nat → Prop) (W k : Nat) (Z P0 P1 : Pair) (A : Formula)
    (hZ : PairAtoms P Z) (h0 : PairAtoms P P0) (h1 : PairAtoms P P1) (hA : A.AllAtoms P) : (row W k Z P0 P1 A).AllAtoms P :=
  ⟨⟨hA,pairThreshold_atoms P W k P0 h0⟩,
    ⟨hA,BinaryThresholds.threshold_atoms P (W+2) k (sumWord W Z P1) (sumWord_atoms P W Z P1 hZ h1)⟩⟩
theorem zeroTail_atoms (P : Nat → Prop) (W k : Nat) (P0 : Pair) (A : Formula) (h0 : PairAtoms P P0) (hA : A.AllAtoms P) :
    (zeroTail W k P0 A).AllAtoms P := ⟨hA,pairThreshold_atoms P W k P0 h0⟩

def sumThresholdBudget (W : Nat) := (15*(W+2)+1)*26^(2*W+3)
def rowBudget (W : Nat) := thresholdBudget W+sumThresholdBudget W+6
theorem sumThreshold_size (W k K : Nat) (Z P1 : Pair) (hK : 1≤K) (hZ : PairBounded Z K) (h1 : PairBounded P1 K) :
    (BinaryThresholds.threshold (W+2) k (sumWord W Z P1)).size≤sumThresholdBudget W*K := by
  have hS := sumWord_bounded W K Z P1 hK hZ h1
  have h := BinaryThresholds.threshold_size (W+2) k _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) hK) hS
  simpa only [sumThresholdBudget,Nat.mul_assoc] using h

theorem row_size (W k K : Nat) (Z P0 P1 : Pair) (A : Formula) (hK : 1≤K)
    (hZ : PairBounded Z K) (h0 : PairBounded P0 K) (h1 : PairBounded P1 K) (hA : A.size≤K) :
    (row W k Z P0 P1 A).size≤rowBudget W*K := by
  have hz := pairThreshold_size W k K P0 hK h0
  have hz' : (pairThreshold W k P0).size≤thresholdBudget W*K := by simpa only [thresholdBudget,Nat.mul_assoc] using hz
  have ho := sumThreshold_size W k K Z P1 hK hZ h1
  simp only [row,Formula.size,rowBudget,Nat.add_mul]
  omega

theorem zeroTail_size (W k K : Nat) (P0 : Pair) (A : Formula) (hK : 1≤K) (h0 : PairBounded P0 K) (hA : A.size≤K) :
    (zeroTail W k P0 A).size≤rowBudget W*K := by
  have hz := pairThreshold_size W k K P0 hK h0
  have hz' : (pairThreshold W k P0).size≤thresholdBudget W*K := by simpa only [thresholdBudget,Nat.mul_assoc] using hz
  simp only [zeroTail,OccurrenceTailStepSyntax.selected,Formula.size,rowBudget,Nat.add_mul]
  omega
end MlkPsim.LK.RankCutRow
