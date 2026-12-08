import MlkPsim.OccurrenceTailInvariant

namespace MlkPsim.LK.OccurrenceTailStepSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates BalancedThresholds OccurrenceTailInvariant

def selected (W k : Nat) (C : Pair) (A : Formula) : Formula := .conj A (pairThreshold W k C)
theorem base_value (v : Nat → Bool) (A : Formula) : pairValue v (base A)=BinaryAdder.bit (A.beval v) := by
  simp only [base,pairValue,value,Formula.beval,show BinaryAdder.bit false=0 by rfl,Nat.mul_zero,Nat.add_zero]
theorem base_subst (σ : Nat → Formula) (A : Formula) : substPair σ (base A)=base (A.subst σ) := rfl
theorem base_atoms (P : Nat → Prop) (A : Formula) (hA : A.AllAtoms P) : PairAtoms P (base A) := by
  constructor
  · intro F hF
    simp only [base,List.mem_singleton] at hF
    subst F
    exact hA
  · intro F hF
    simp only [base,List.mem_singleton] at hF
    subst F
    exact True.intro

theorem arithmetic_step (k C T Cnext Tnext Z : Nat) (b : Bool)
    (hI : T+min k C=C) (hC : Cnext+Z=C+BinaryAdder.bit b)
    (hT : Tnext+Z=T+BinaryAdder.bit (b && decide (k≤C))) :
    Tnext+min k Cnext=Cnext := by
  by_cases hk : k≤C
  · rw [Nat.min_eq_left hk] at hI
    simp only [hk,decide_true,Bool.and_true] at hT
    have he : Tnext+k=Cnext := by omega
    rw [Nat.min_eq_left (show k≤Cnext by omega)]
    exact he
  · rw [Nat.min_eq_right (show C≤k by omega)] at hI
    simp only [hk,decide_false,Bool.and_false,show BinaryAdder.bit false=0 by rfl] at hT
    have hBit : BinaryAdder.bit b≤1 := by cases b <;> decide
    have hLe : Cnext≤k := by omega
    rw [Nat.min_eq_right hLe]
    omega

theorem step_eval (W k : Nat) (C T Cnext Tnext Z : Pair) (A : Formula) (hW : 1≤W) (hk : k<2^W)
    (hC : PairWidth C W) (hT : PairWidth T W) (hCn : PairWidth Cnext W) (hTn : PairWidth Tnext W) (hZ : PairWidth Z W)
    (v : Nat → Bool) (hI : (invariant W k C T).beval v=true)
    (h0 : (sumEq W Cnext Z C (base A)).beval v=true)
    (h1 : (sumEq W Tnext Z T (base (selected W k C A))).beval v=true) :
    (invariant W k Cnext Tnext).beval v=true := by
  have hInv := (invariant_eval W k C T v hk hC hT).mp hI
  have hCount := (sumEq_eval W Cnext Z C (base A) v hCn hZ hC (SingletonCounterCertificates.base_width W hW A)).mp h0
  have hTail := (sumEq_eval W Tnext Z T (base (selected W k C A)) v hTn hZ hT
    (SingletonCounterCertificates.base_width W hW _)).mp h1
  rw [base_value] at hCount hTail
  have hBool : (pairThreshold W k C).beval v=decide (k≤pairValue v C) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using pairThreshold_eval W k C v hC
  simp only [selected,Formula.beval,hBool] at hTail
  apply (invariant_eval W k Cnext Tnext v hk hCn hTn).mpr
  exact arithmetic_step k _ _ _ _ _ (A.beval v) hInv hCount hTail

def update (W : Nat) (C Cnext Z : Pair) (A : Formula) := sumEq W Cnext Z C (base A)
def stepFormula (W k : Nat) (C T Cnext Tnext Z : Pair) (A : Formula) := implies3
  (invariant W k C T) (update W C Cnext Z A) (update W T Tnext Z (selected W k C A)) (invariant W k Cnext Tnext)

theorem stepFormula_eval (W k : Nat) (C T Cnext Tnext Z : Pair) (A : Formula) (hW : 1≤W) (hk : k<2^W)
    (hC : PairWidth C W) (hT : PairWidth T W) (hCn : PairWidth Cnext W) (hTn : PairWidth Tnext W) (hZ : PairWidth Z W)
    (v : Nat → Bool) : (stepFormula W k C T Cnext Tnext Z A).beval v=true := by
  have step := step_eval W k C T Cnext Tnext Z A hW hk hC hT hCn hTn hZ v
  cases hI : (invariant W k C T).beval v <;> cases h0 : (update W C Cnext Z A).beval v <;>
    cases h1 : (update W T Tnext Z (selected W k C A)).beval v <;>
    cases h2 : (invariant W k Cnext Tnext).beval v <;>
      simp_all [stepFormula,update,implies3,BalancedCountingCertificates.implies,Formula.beval]

theorem selected_subst (σ : Nat → Formula) (W k : Nat) (C : Pair) (A : Formula) :
    (selected W k C A).subst σ=selected W k (substPair σ C) (A.subst σ) := by
  simp only [selected,Formula.subst,pairThreshold_subst]
theorem selected_atoms (P : Nat → Prop) (W k : Nat) (C : Pair) (A : Formula) (hC : PairAtoms P C) (hA : A.AllAtoms P) :
    (selected W k C A).AllAtoms P := ⟨hA,pairThreshold_atoms P W k C hC⟩
theorem selected_size (W k K : Nat) (C : Pair) (A : Formula) (hK : 1≤K) (hC : PairBounded C K) (hA : A.size≤K) :
    (selected W k C A).size≤(thresholdBudget W+2)*K := by
  have h := pairThreshold_size W k K C hK hC
  have hb : (pairThreshold W k C).size≤thresholdBudget W*K := by
    simpa only [thresholdBudget,Nat.mul_assoc] using h
  simp only [selected,Formula.size,Nat.add_mul]
  omega
end MlkPsim.LK.OccurrenceTailStepSyntax
