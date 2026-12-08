import MlkPsim.WalkUpdateCertificates

/-! Closed LK mass conservation for actual walk counters. A single finite
permutation combines reversal of each walk with row/column transposition. -/
namespace MlkPsim.LK.WalkMassCertificates
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates
open Expander Network WalkLabelWords

/-- The actual power graph with its port count expressed as a power of two. -/
def dyadicPower {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) : RotationGraph n (2^(s*t)) where
  rotate p :=
    let q := (g.power t).rotate (p.1,Fin.cast (Nat.pow_mul 2 s t) p.2)
    (q.1,Fin.cast (Nat.pow_mul 2 s t).symm q.2)
  involutive p := by
    simp only [Fin.cast_trans,Fin.cast_refl,id_eq,Prod.eta,(g.power t).involutive]

theorem dyadicPower_neighbor {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (v : Fin n) (k : Fin (2^(s*t))) :
    (dyadicPower s t g).neighbor v k=(g.power t).neighbor v (Fin.cast (Nat.pow_mul 2 s t) k) := rfl

def endpoints (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Family (r+s*t) :=
  CounterTransposeCertificates.rows r (s*t) (fun v k => paths s t g S v k)

def leaves (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Nat) : WeightedPairSum.Leaf (s*t) :=
  ⟨BalancedCarrySave.build (s*t) (fun k =>
    if hv : v<2^r then extend (paths s t g S ⟨v,hv⟩) k else .bot),build_width _ _⟩

theorem leaf_below (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Nat) (hv : v<2^r) :
    (leaves r s t g S v).val=counts s t g S ⟨v,hv⟩ := by
  simp only [leaves,hv,↓reduceDIte,counts,PermutationCounting.counter]

def total (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Pair :=
  WeightedPairSum.build (s*t) r (leaves r s t g S)

theorem endpoints_counter (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PermutationCounting.counter (r+s*t) (endpoints r s t g S)=total r s t g S := by
  have hl : leaves r s t g S=CounterBlockStructure.row (s*t) (fun v k =>
    if hv : v<2^r then extend (paths s t g S ⟨v,hv⟩) k else .bot) := rfl
  unfold total
  rw [hl,CounterBlockStructure.flatten_rows,Nat.add_comm (s*t) r]
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hib : i<2^r*2^(s*t) := by simpa only [Nat.pow_add] using hi
  have hv : i/2^(s*t)<2^r := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 hib
  have hk : i%2^(s*t)<2^(s*t) := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [CounterBlockStructure.flat,hv,↓reduceDIte,extend_below _ _ hk,
    endpoints,CounterTransposeCertificates.rows,decode,Grid.row,Grid.col,Fin.coe_cast]

def permutation (r s t : Nat) (g : RotationGraph (2^r) (2^s)) : Perm (2^(r+s*t)) where
  toFun i := rotateIndex r (s*t) (dyadicPower s t g) (CounterTransposeCertificates.forward r (s*t) i)
  invFun i := CounterTransposeCertificates.backward r (s*t) (rotateIndex r (s*t) (dyadicPower s t g) i)
  left_inv i := by simp only [rotateIndex_twice,CounterTransposeCertificates.backward_forward]
  right_inv i := by simp only [CounterTransposeCertificates.forward_backward,rotateIndex_twice]

theorem endpoints_permuted (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (fun i => endpoints r s t g S ((permutation r s t g).toFun i))=PortReplicationCertificates.columns r (s*t) S := by
  funext i
  change S ((dyadicPower s t g).neighbor
    (decode r (s*t) (rotateIndex r (s*t) (dyadicPower s t g) (CounterTransposeCertificates.forward r (s*t) i))).1
    (decode r (s*t) (rotateIndex r (s*t) (dyadicPower s t g) (CounterTransposeCertificates.forward r (s*t) i))).2)=_
  simp only [rotateIndex,decode_encode,RotationGraph.neighbor,Prod.eta,(dyadicPower s t g).involutive,
    CounterTransposeCertificates.forward,decode_encode,PortReplicationCertificates.columns,CounterTransposeCertificates.columns]

def formula (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  CountingEquality.pairEq (1+2*(r+s*t)) (total r s t g S)
    (PortReplicationCertificates.repeated r (s*t) (PermutationCounting.counter r S) (counter_width r S))

def prove (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s t g S] :=
  DAG.castProof rfl (by
    simp only [PermutationCounting.formula,endpoints_permuted,endpoints_counter,
      PortReplicationCertificates.columns_counter,formula])
    (PermutationCounting.permutation (r+s*t) (permutation r s t g) (endpoints r s t g S))

theorem prove_symbols (r s t K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) :
    (prove r s t g S).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+s*t))^86*K := by
  simp only [prove,DAG.castProof_symbols]
  exact permutation_symbols_polynomial (r+s*t) (permutation r s t g) (endpoints r s t g S) K hK (fun _ => hS _)

theorem total_value (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    pairValue b (total r s t g S)=Counting.sum (g.iterateStep t (fun u => Counting.bit ((S u).beval b))) := by
  rw [total,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  apply Counting.sum_congr
  intro v
  rw [leaf_below _ _ _ _ _ v.val v.isLt,counts_value]

theorem formula_eval (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    (formula r s t g S).beval b=true ↔
      Counting.sum (g.iterateStep t (fun u => Counting.bit ((S u).beval b)))=
        (2^s)^t*Counting.count (fun u => (S u).beval b) := by
  rw [formula,CountingEquality.pairEq_eval _ _ _ b
    (by simpa only [Nat.add_comm] using WeightedPairSum.width (s*t) r (leaves r s t g S))
    (PortReplicationCertificates.repeated_width _ _ _ _),total_value,
    PortReplicationCertificates.repeated_value,FiniteCounting.counter_value,Nat.pow_mul]

/-- Uniform polynomial in vertex count, with degree and horizon explicit. -/
theorem prove_symbols_horizon (r s T t K : Nat) (ht : t≤T)
    (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) :
    (prove r s t g S).symbols≤(2^162*(CountingSplit.splitLeafBudget+1)*(2^(s*T))^86)*(2^r)^86*K := by
  have H := prove_symbols r s t K g S hK hS
  have hp := Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.add_le_add_left (Nat.mul_le_mul_left s ht) r)) 86
  have HH := Nat.le_trans H (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ hp))
  rw [Nat.pow_add,Nat.mul_pow] at HH
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using HH

end MlkPsim.LK.WalkMassCertificates
