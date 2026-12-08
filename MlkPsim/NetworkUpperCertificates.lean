import MlkPsim.BalancedUpperCertificates
import MlkPsim.NetworkThresholdCertificates

/-! Upper-bound transport for the actual network's unfolded formulas.
The proofs are contrapositives of the threshold certificates and use their
entire trees once. -/
namespace MlkPsim.LK.NetworkUpperCertificates
open BalancedUpperCertificates

def upper (r k : Nat) (U : Network.Wires (2^r)) : Formula :=
  .neg (NetworkThresholdCertificates.threshold r (k+1) U)

theorem upper_eq_pairUpper (r k : Nat) (U : Network.Wires (2^r)) :
    upper r k U = pairUpper (1+2*r) k
      (PermutationCounting.counter r (NetworkCountingCertificates.family r U)) := rfl

theorem upper_eval (r k : Nat) (U : Network.Wires (2^r)) (v : Nat → Bool) :
    (upper r k U).beval v=true ↔
      BalancedCarrySave.sumRange (2^r) (fun i => BinaryAdder.bit
        ((PermutationCounting.extend (NetworkCountingCertificates.family r U) i).beval v))≤k :=
  BalancedUpperCertificates.upper_eval r k _ v

theorem upper_size_polynomial (r k : Nat) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (upper r k U).size≤2^17*(2^r)^21*K :=
  BalancedUpperCertificates.upper_size_polynomial r k _ K hK
    (fun i _ => PermutationCounting.extend_bounded _ K hK
      (NetworkCountingCertificates.family_bounded r U K hU) i)

def forward (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r)) :
    Proof [upper r k U] [upper r k (net.run U)] :=
  contrapositive (NetworkThresholdCertificates.backward r (k+1) net U)

def backward (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r)) :
    Proof [upper r k (net.run U)] [upper r k U] :=
  contrapositive (NetworkThresholdCertificates.forward r (k+1) net U)

private theorem scale_budget (L n d K : Nat) :
    8*(2^172*(L+1)*n^86*(d+1)*2^d*K)=
      2^175*(L+1)*n^86*(d+1)*2^d*K := by
  rw [show (2^175:Nat)=8*2^172 by decide]
  ac_rfl

theorem forward_symbols (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (forward r k net U).symbols≤
      2^175*(CountingSplit.splitLeafBudget+1)*(2^r)^86*(net.depth+1)*2^net.depth*K := by
  have h := Nat.mul_le_mul_left 8
    (NetworkThresholdCertificates.backward_symbols r (k+1) net U K hK hU)
  rw [scale_budget] at h
  exact Nat.le_trans (contrapositive_symbols _) h

theorem backward_symbols (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (backward r k net U).symbols≤
      2^175*(CountingSplit.splitLeafBudget+1)*(2^r)^86*(net.depth+1)*2^net.depth*K := by
  have h := Nat.mul_le_mul_left 8
    (NetworkThresholdCertificates.forward_symbols r (k+1) net U K hK hU)
  rw [scale_budget] at h
  exact Nat.le_trans (contrapositive_symbols _) h

theorem forward_symbols_polynomial (r k : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (forward r k net U).symbols≤
      2^(D+175)*(CountingSplit.splitLeafBudget+1)*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (forward_symbols r k net U K hK hU)
    (NetworkCountingBounds.network_budget_polynomial 175 CountingSplit.splitLeafBudget
      r D net.depth K hd)

theorem backward_symbols_polynomial (r k : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (backward r k net U).symbols≤
      2^(D+175)*(CountingSplit.splitLeafBudget+1)*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (backward_symbols r k net U K hK hU)
    (NetworkCountingBounds.network_budget_polynomial 175 CountingSplit.splitLeafBudget
      r D net.depth K hd)

end MlkPsim.LK.NetworkUpperCertificates
