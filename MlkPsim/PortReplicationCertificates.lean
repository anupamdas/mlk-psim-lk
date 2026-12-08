import MlkPsim.CounterTransposeCertificates
import MlkPsim.CounterBlockStructure
import MlkPsim.EdgeHistogramMarginals

/-! Direct LK relation between a port-source count and the original vertex
counter. The right-hand pair repeats that very counter 2^s times; it is an
explicit arithmetic expression in its two words, not a new semantic input. -/
namespace MlkPsim.LK.PortReplicationCertificates
open CarrySave BalancedCarrySave PermutationCounting CountingEquality
open Network

def repeated (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) : Pair :=
  WeightedPairSum.build r s (fun _ => ⟨p,hp⟩)

theorem repeated_width (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) :
    PairWidth (repeated r s p hp) (1+2*(r+s)) := WeightedPairSum.width _ _ _

theorem repeated_value (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) (v : Nat → Bool) :
    pairValue v (repeated r s p hp)=2^s*pairValue v p := by
  rw [repeated,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum,Counting.sum_const]

theorem repeated_bounded (r s K : Nat) (p : Pair) (hp : PairWidth p (1+2*r))
    (hK : 1≤K) (hb : PairBounded p K) : PairBounded (repeated r s p hp) ((2^s)^10*K) :=
  WeightedPairSum.bounded_polynomial _ _ _ K hK (fun _ _ => hb)

theorem repeated_atoms (Q : Nat → Prop) (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r))
    (ha : PairAtoms Q p) : PairAtoms Q (repeated r s p hp) :=
  WeightedPairSum.atoms Q _ _ _ (fun _ _ => ha)

theorem repeated_subst (σ : Nat → Formula) (r s : Nat) (p : Pair) (hp : PairWidth p (1+2*r)) :
    substPair σ (repeated r s p hp)=repeated r s (substPair σ p)
      (by simpa only [PairWidth,substPair,List.length_map] using hp) :=
  (WeightedPairSum.subst σ r s (fun _ => ⟨p,hp⟩)).symm

def ports (r s : Nat) (S : Family r) : Family (r+s) :=
  CounterTransposeCertificates.rows r s (fun v _ => S v)

def columns (r s : Nat) (S : Family r) : Family (r+s) :=
  CounterTransposeCertificates.columns r s (fun v _ => S v)

theorem columns_counter (r s : Nat) (S : Family r) :
    counter (r+s) (columns r s S)=repeated r s (counter r S) (counter_width r S) := by
  change build (r+s) _=WeightedPairSum.build r s
    (CounterBlockStructure.row r (fun _ => extend S))
  rw [CounterBlockStructure.flatten_rows]
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hm : i%2^r<2^r := Nat.mod_lt _ (Nat.two_pow_pos r)
  simp only [columns,CounterTransposeCertificates.columns,BoundaryCountingCertificates.decode,
    Grid.col,Fin.coe_cast,CounterBlockStructure.flat]
  rw [extend_below _ _ hm]

def formula (r s : Nat) (S : Family r) : Formula :=
  pairEq (1+2*(r+s)) (counter (r+s) (ports r s S))
    (repeated r s (counter r S) (counter_width r S))

def prove (r s : Nat) (S : Family r) : Proof [] [formula r s S] :=
  DAG.castProof rfl (by
    change [pairEq (1+2*(r+s)) (counter (r+s) (ports r s S)) (counter (r+s) (columns r s S))]=_
    rw [columns_counter]; rfl)
    (CounterTransposeCertificates.prove r s (fun v _ => S v))

theorem formula_eval (r s : Nat) (S : Family r) (v : Nat → Bool) :
    (formula r s S).beval v=true ↔
      Counting.count (fun i => (ports r s S i).beval v)=2^s*Counting.count (fun i => (S i).beval v) := by
  rw [formula,pairEq_eval _ _ _ v (counter_width _ _) (repeated_width _ _ _ _),
    repeated_value,FiniteCounting.counter_value,FiniteCounting.counter_value]

theorem prove_symbols (r s K : Nat) (S : Family r) (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s S).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+s))^86*K := by
  simp only [prove,DAG.castProof_symbols]
  exact CounterTransposeCertificates.prove_symbols r s K _ hK (fun v _ => hS v)

/-- The source array in the previously constructed marginal is exactly this
replicated vertex-label array. -/
theorem histogram_source (r s w : Nat) (f : Fin (2^r) → Word) (a : Nat) :
    EdgeHistogramMarginals.source r s w f a=ports r s (fun v => HistogramPartition.label w a (f v)) := rfl

def histogramProof (r s w : Nat) (f : Fin (2^r) → Word) (a : Nat) :
    Proof [] [pairEq (1+2*(r+s)) (counter (r+s) (EdgeHistogramMarginals.source r s w f a))
      (repeated r s (counter r (fun v => HistogramPartition.label w a (f v))) (counter_width _ _))] :=
  prove r s (fun v => HistogramPartition.label w a (f v))

theorem histogramProof_symbols (r s w a K : Nat) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    (histogramProof r s w f a).symbols≤
      (2^162*(CountingSplit.splitLeafBudget+1)*(10*w+1))*(2^(r+s))^86*K := by
  have h := prove_symbols r s ((10*w+1)*K) (fun v => HistogramPartition.label w a (f v))
    (Nat.mul_pos (by omega) hK) (fun v => HistogramPartition.label_size w a K (f v) hK (hf v))
  simpa only [histogramProof,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

end MlkPsim.LK.PortReplicationCertificates
