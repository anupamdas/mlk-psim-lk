import MlkPsim.SingletonCounterCertificates
import MlkPsim.BalancedUpperCertificates

namespace MlkPsim.LK.OccurrenceTailInvariant
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedSumCertificates BalancedUpperCertificates BalancedThresholds

def natPair (W k : Nat) : Pair := (constantWord W k,[])
def zeroPair : Pair := ([],[])
theorem natPair_width (W k : Nat) : PairWidth (natPair W k) W := by constructor <;> simp [natPair]
theorem zeroPair_width (W : Nat) : PairWidth zeroPair W := ⟨Nat.zero_le _,Nat.zero_le _⟩
theorem natPair_value (W k : Nat) (v : Nat → Bool) (hk : k<2^W) : pairValue v (natPair W k)=k := by
  simp only [natPair,pairValue,value,Nat.add_zero,constantWord_value_of_lt W k v hk]
theorem zeroPair_value (v : Nat → Bool) : pairValue v zeroPair=0 := rfl
theorem natPair_bounded (W k K : Nat) (hK : 1≤K) : PairBounded (natPair W k) K :=
  ⟨constantWord_bounded W k K hK,by intro F hF; cases hF⟩
theorem zeroPair_bounded (K : Nat) : PairBounded zeroPair K := by
  constructor <;> intro F hF <;> cases hF
theorem natPair_atoms (P : Nat → Prop) (W k : Nat) : PairAtoms P (natPair W k) :=
  ⟨constantWord_atoms P W k,by intro F hF; cases hF⟩
theorem zeroPair_atoms (P : Nat → Prop) : PairAtoms P zeroPair := by
  constructor <;> intro F hF <;> cases hF
theorem natPair_subst (σ : Nat → Formula) (W k : Nat) : substPair σ (natPair W k)=natPair W k := by
  simp only [natPair,substPair,constantWord_subst,List.map_nil]
theorem zeroPair_subst (σ : Nat → Formula) : substPair σ zeroPair=zeroPair := rfl

def invariant (W k : Nat) (C T : Pair) : Formula := .conj
  (implies (.neg (pairThreshold W k C)) (pairUpper W 0 T))
  (implies (pairThreshold W k C) (sumEq W T (natPair W k) C zeroPair))

theorem invariant_eval (W k : Nat) (C T : Pair) (v : Nat → Bool) (hk : k<2^W)
    (hC : PairWidth C W) (hT : PairWidth T W) :
    (invariant W k C T).beval v=true ↔ pairValue v T+min k (pairValue v C)=pairValue v C := by
  have hCut := pairThreshold_eval W k C v hC
  cases hb : (pairThreshold W k C).beval v
  · have hNot : ¬k≤pairValue v C := by intro h; have := hCut.mpr h; rw [hb] at this; cases this
    simp only [invariant,implies,Formula.beval,hb,Bool.not_false,Bool.not_true,Bool.false_or,Bool.true_or,Bool.and_true]
    rw [pairUpper_eval W 0 T v hT,Nat.min_eq_right (show pairValue v C≤k by omega)]
    omega
  · have hLe := hCut.mp hb
    simp only [invariant,implies,Formula.beval,hb,Bool.not_false,Bool.not_true,Bool.false_or,Bool.true_or,Bool.true_and]
    rw [sumEq_eval W T (natPair W k) C zeroPair v hT (natPair_width _ _) hC (zeroPair_width _),
      natPair_value W k v hk,zeroPair_value,Nat.add_zero,Nat.min_eq_left hLe]

theorem invariant_atoms (P : Nat → Prop) (W k : Nat) (C T : Pair) (hC : PairAtoms P C) (hT : PairAtoms P T) :
    (invariant W k C T).AllAtoms P :=
  ⟨⟨pairThreshold_atoms P W k C hC,pairUpper_atoms P W 0 T hT⟩,
    ⟨pairThreshold_atoms P W k C hC,sumEq_atoms P W T (natPair W k) C zeroPair hT (natPair_atoms _ _ _) hC (zeroPair_atoms _)⟩⟩
theorem invariant_subst (σ : Nat → Formula) (W k : Nat) (C T : Pair) :
    (invariant W k C T).subst σ=invariant W k (substPair σ C) (substPair σ T) := by
  simp only [invariant,implies,Formula.subst,pairThreshold_subst,pairUpper_subst,sumEq_subst,natPair_subst,zeroPair_subst]
theorem invariant_pad (W k : Nat) (C T : Pair) (hC : PairWidth C W) (hT : PairWidth T W) :
    invariant W k (pad W C.1,pad W C.2) (pad W T.1,pad W T.2)=invariant W k C T := by
  simp only [invariant,pairThreshold_pad W k C hC,pairUpper_pad W 0 T hT,sumEq,sumWord,add_pad W W W T.1 T.2 hT.1 hT.2,add_pad W W W C.1 C.2 hC.1 hC.2]

def thresholdBudget (W : Nat) := (15*(W+1)+1)*26^(W+1)
def invariantBudget (W : Nat) := 3*thresholdBudget W+sumBudget W+8
theorem invariant_size (W k K : Nat) (C T : Pair) (hK : 1≤K) (hC : PairBounded C K) (hT : PairBounded T K) :
    (invariant W k C T).size≤invariantBudget W*K := by
  have h0 := pairThreshold_size W k K C hK hC
  have h1 := pairUpper_size W 0 K T hK hT
  have h2 := sumEq_size W K T (natPair W k) C zeroPair hK hT (natPair_bounded W k K hK) hC (zeroPair_bounded K)
  have hAlg (a b K : Nat) : (3*a+b+8)*K=3*(a*K)+b*K+8*K := by simp only [Nat.add_mul,Nat.mul_assoc]
  simp only [invariant,implies,Formula.size,invariantBudget,hAlg]
  dsimp only [thresholdBudget,sumBudget] at *
  simp only [Nat.mul_assoc] at h0 h1 h2 ⊢
  omega
end MlkPsim.LK.OccurrenceTailInvariant
