import MlkPsim.FiniteBoundaryCertificates

namespace MlkPsim.LK.FinitePartitionSyntax
open CarrySave BalancedCarrySave CountingEquality PermutationCounting
def constant (r n : Nat) (F : Formula) := FinitePaddedCounting.counter r (fun _ : Fin n => F)
theorem constant_width (r n : Nat) (F : Formula) : PairWidth (constant r n F) (1+2*r) := FinitePaddedCounting.counter_width _ _
theorem finite_counter_subst (σ : Nat → Formula) (r : Nat) {n : Nat} (S : Fin n → Formula) :
    substPair σ (FinitePaddedCounting.counter r S)=FinitePaddedCounting.counter r (fun i => (S i).subst σ) := by
  unfold FinitePaddedCounting.counter
  rw [←build_subst]
  congr 1
  funext i
  unfold extend; split <;> rfl
theorem constant_subst (σ : Nat → Formula) (r n : Nat) (F : Formula) :
    substPair σ (constant r n F)=constant r n (F.subst σ) := finite_counter_subst σ r _
theorem constant_atoms (P : Nat → Prop) (r n : Nat) (F : Formula) (hF : F.AllAtoms P) :
    PairAtoms P (constant r n F) := by
  apply build_atoms
  intro i _
  unfold extend; split
  · exact hF
  · trivial
theorem constant_bounded (r n K : Nat) (F : Formula) (hK : 1≤K) (hF : F.size≤K) :
    PairBounded (constant r n F) ((2^r)^10*K) :=
  build_bounded_polynomial r _ K hK (fun i _ => extend_bounded (fun _ : Fin n => F) K hK (fun _ => hF) i)
def partition (r n : Nat) (p q : Pair) :=
  BalancedSumCertificates.sumEq (1+2*r) p q (constant r n .top) (constant r n (.neg .top))
theorem partition_eval (r n : Nat) (hn : n≤2^r) (p q : Pair) (hp : PairWidth p (1+2*r)) (hq : PairWidth q (1+2*r)) (v) :
    (partition r n p q).beval v=true ↔ pairValue v p+pairValue v q=n := by
  rw [partition,BalancedSumCertificates.sumEq_eval _ _ _ _ _ v hp hq (constant_width _ _ _) (constant_width _ _ _)]
  simp [constant,FinitePaddedCounting.counter_value r hn,Network.Counting.count,Formula.beval,Network.Counting.bit,Network.Counting.sum_const]
theorem partition_subst (σ : Nat → Formula) (r n : Nat) (p q : Pair) :
    (partition r n p q).subst σ=partition r n (substPair σ p) (substPair σ q) := by
  simp only [partition,BalancedSumCertificates.sumEq_subst,constant_subst,Formula.subst]
theorem partition_atoms (P : Nat → Prop) (r n : Nat) (p q : Pair) (hp : PairAtoms P p) (hq : PairAtoms P q) :
    (partition r n p q).AllAtoms P :=
  BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ hp hq (constant_atoms _ r n .top True.intro) (constant_atoms _ r n (.neg .top) True.intro)
def partitionProof (r : Nat) {n : Nat} (S : Fin n → Formula) :
    Proof [] [partition r n (FinitePaddedCounting.counter r S) (FinitePaddedCounting.counter r (ComplementCounting.complement S))] :=
  FiniteComplementCertificates.partitionProof r S
end MlkPsim.LK.FinitePartitionSyntax
