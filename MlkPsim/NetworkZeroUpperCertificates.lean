import MlkPsim.NetworkComplementCounting
import MlkPsim.NetworkThresholdCertificates
import MlkPsim.BalancedUpperCertificates

/-! Actual LK upper-bound transport for the number of zeros through every
comparator network. Thresholds use the balanced counters of the negated
actual input and output formulas. -/
namespace MlkPsim.LK.NetworkZeroUpperCertificates
open NetworkThresholdCertificates (applyEquality applyEquality_symbols)

open BalancedCarrySave PermutationCounting NetworkComplementCounting

/-- Threshold on the very same balanced counter used by network conservation. -/
def threshold (r k : Nat) (U : Network.Wires (2^r)) : Formula :=
  BalancedThresholds.pairThreshold (1+2*r) k (counter r (complementFamily r U))

theorem threshold_eval (r k : Nat) (U : Network.Wires (2^r)) (v : Nat → Bool) :
    (threshold r k U).beval v=true ↔
      k≤sumRange (2^r) (fun i => BinaryAdder.bit ((extend (complementFamily r U) i).beval v)) := by
  rw [threshold,BalancedThresholds.pairThreshold_eval _ _ _ v (counter_width r _)]
  exact Iff.rfl.trans (by rw [counter,build_conservation])

theorem threshold_size_polynomial (r k : Nat) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (threshold r k U).size≤2^16*(2^r)^21*K :=
  BalancedThresholds.threshold_size_polynomial r k (extend (complementFamily r U)) K hK
    (fun i _ => extend_bounded _ K hK (NetworkComplementCounting.family_bounded r U K hU) i)

/-- Actual thresholdForward threshold conservation for the original network output. -/
def thresholdForward (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r)) :
    Proof [threshold r k U] [threshold r k (net.run U)] :=
  applyEquality
    (BalancedThresholdTransport.transport (1+2*r) k
      (counter r (complementFamily r U)) (counter r (complementFamily r (net.run U)))
      (counter_width r _) (counter_width r _))
    (NetworkComplementCounting.prove r net U)

/-- Actual thresholdBackward transport uses the same proved equality, in the same orientation. -/
def thresholdBackward (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r)) :
    Proof [threshold r k (net.run U)] [threshold r k U] :=
  applyEquality
    (BalancedThresholdTransport.reverseTransport (1+2*r) k
      (counter r (complementFamily r U)) (counter r (complementFamily r (net.run U)))
      (counter_width r _) (counter_width r _))
    (NetworkComplementCounting.prove r net U)

private theorem counter_polynomial_bound (r : Nat) (f : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) : PairBounded (counter r f) ((2^r)^10*K) :=
  build_bounded_polynomial r (extend f) K hK (fun i _ => extend_bounded f K hK hf i)

private theorem network_counter_bounds (r : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    PairBounded (counter r (complementFamily r U)) ((2^r)^10*(2^net.depth*K)) ∧
    PairBounded (counter r (complementFamily r (net.run U))) ((2^r)^10*(2^net.depth*K)) := by
  have hM : 1≤2^net.depth*K := Nat.mul_le_mul (Nat.two_pow_pos _) hK
  have hKM : K≤2^net.depth*K := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.two_pow_pos net.depth)
  exact ⟨counter_polynomial_bound r _ _ hM
      (fun i => Nat.le_trans (NetworkComplementCounting.family_bounded r U K hU i) hKM),
    counter_polynomial_bound r _ _ hM
      (NetworkComplementCounting.family_bounded r (net.run U) _ (net.sizeSucc_bound U K hU))⟩

private theorem transport_rearrangement (a n M : Nat) :
    (n^10*M)*(2^a*n^30)=2^a*n^40*M := by
  rw [show (40 : Nat)=10+30 by decide,Nat.pow_add]
  ac_rfl

theorem transport_symbols (r k : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (BalancedThresholdTransport.transport (1+2*r) k
      (counter r (complementFamily r U)) (counter r (complementFamily r (net.run U)))
      (counter_width r _) (counter_width r _)).symbols≤2^44*(2^r)^40*2^net.depth*K := by
  obtain ⟨hp,hq⟩ := network_counter_bounds r net U K hK hU
  have hM : 1≤(2^r)^10*(2^net.depth*K) :=
    Nat.mul_le_mul (Nat.pow_pos (Nat.two_pow_pos r)) (Nat.mul_le_mul (Nat.two_pow_pos _) hK)
  have h := BalancedThresholdTransport.transport_symbols (1+2*r) k
    (counter r (complementFamily r U)) (counter r (complementFamily r (net.run U)))
    (counter_width r _) (counter_width r _) _ hM hp hq
  have hb := Nat.mul_le_mul_left ((2^r)^10*(2^net.depth*K))
    (BalancedThresholdTransport.transportBudget_polynomial r)
  rw [transport_rearrangement] at hb
  simpa only [Nat.mul_assoc] using Nat.le_trans h hb

theorem reverseTransport_symbols (r k : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (BalancedThresholdTransport.reverseTransport (1+2*r) k
      (counter r (complementFamily r U)) (counter r (complementFamily r (net.run U)))
      (counter_width r _) (counter_width r _)).symbols≤2^44*(2^r)^40*2^net.depth*K := by
  obtain ⟨hp,hq⟩ := network_counter_bounds r net U K hK hU
  have hM : 1≤(2^r)^10*(2^net.depth*K) :=
    Nat.mul_le_mul (Nat.pow_pos (Nat.two_pow_pos r)) (Nat.mul_le_mul (Nat.two_pow_pos _) hK)
  have h := BalancedThresholdTransport.reverseTransport_symbols (1+2*r) k
    (counter r (complementFamily r U)) (counter r (complementFamily r (net.run U)))
    (counter_width r _) (counter_width r _) _ hM hp hq
  have hb := Nat.mul_le_mul_left ((2^r)^10*(2^net.depth*K))
    (BalancedThresholdTransport.transportBudget_polynomial r)
  rw [transport_rearrangement] at hb
  simpa only [Nat.mul_assoc] using Nat.le_trans h hb

private theorem transport_dominate (L n d K : Nat) (hn : 1≤n) :
    2^44*n^40*2^d*K≤2^44*((L+1)*n^86*(d+1)*2^d*K) := by
  have hp : n^40≤n^86 := Nat.pow_le_pow_right hn (by decide)
  have hL : n^86≤(L+1)*n^86 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n^86) (by omega : 1≤L+1)
  have hd : (L+1)*n^86≤(L+1)*n^86*(d+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((L+1)*n^86) (by omega : 1≤d+1)
  have h := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (2^d)
    (Nat.mul_le_mul_left (2^44) (Nat.le_trans hp (Nat.le_trans hL hd))))
  simpa only [Nat.mul_assoc] using h

private theorem combined_cost (p q L n d K : Nat) (hn : 1≤n)
    (hp : p≤2^172*(L+1)*n^86*(d+1)*2^d*K)
    (hq : q≤2^44*n^40*2^d*K) :
    p+3*q≤2^174*(L+1)*n^86*(d+1)*2^d*K := by
  have hq' := Nat.le_trans hq (transport_dominate L n d K hn)
  have hc := Nat.mul_le_mul_right ((L+1)*n^86*(d+1)*2^d*K)
    (by decide : 2^172+3*2^44≤2^174)
  simp only [Nat.mul_assoc,Nat.add_mul] at hp hq' hc ⊢
  omega

theorem thresholdForward_symbols (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (thresholdForward r k net U).symbols≤
      2^174*(NetworkComplementCounting.budgetConstant)*(2^r)^86*(net.depth+1)*2^net.depth*K :=
  Nat.le_trans (applyEquality_symbols _ _) (combined_cost _ _ (CountingSplit.splitLeafBudget+ComplementCounting.leafBudget)
    (2^r) net.depth K (Nat.two_pow_pos r)
    (NetworkComplementCounting.prove_symbols r net U K hK hU)
    (transport_symbols r k net U K hK hU))

theorem thresholdBackward_symbols (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (thresholdBackward r k net U).symbols≤
      2^174*(NetworkComplementCounting.budgetConstant)*(2^r)^86*(net.depth+1)*2^net.depth*K :=
  Nat.le_trans (applyEquality_symbols _ _) (combined_cost _ _ (CountingSplit.splitLeafBudget+ComplementCounting.leafBudget)
    (2^r) net.depth K (Nat.two_pow_pos r)
    (NetworkComplementCounting.prove_symbols r net U K hK hU)
    (reverseTransport_symbols r k net U K hK hU))

theorem thresholdForward_symbols_polynomial (r k : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (thresholdForward r k net U).symbols≤
      2^(D+174)*(NetworkComplementCounting.budgetConstant)*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (thresholdForward_symbols r k net U K hK hU)
    (NetworkCountingBounds.network_budget_polynomial 174 (CountingSplit.splitLeafBudget+ComplementCounting.leafBudget) r D net.depth K hd)

theorem thresholdBackward_symbols_polynomial (r k : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (thresholdBackward r k net U).symbols≤
      2^(D+174)*(NetworkComplementCounting.budgetConstant)*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (thresholdBackward_symbols r k net U K hK hU)
    (NetworkCountingBounds.network_budget_polynomial 174 (CountingSplit.splitLeafBudget+ComplementCounting.leafBudget) r D net.depth K hd)

open BalancedUpperCertificates

def upper (r k : Nat) (U : Network.Wires (2^r)) : Formula :=
  pairUpper (1+2*r) k (counter r (complementFamily r U))

theorem upper_eval (r k : Nat) (U : Network.Wires (2^r)) (v : Nat → Bool) :
    (upper r k U).beval v=true ↔
      Network.Counting.count (fun i => !(((U i).toLK).beval v))≤k := by
  rw [upper,pairUpper_eval _ _ _ v (counter_width r _)]
  simp only [FiniteCounting.counter_value,complementFamily,ComplementCounting.complement,
    NetworkCountingCertificates.family,Formula.beval]

theorem upper_size_polynomial (r k : Nat) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (upper r k U).size≤2^17*(2^r)^21*K :=
  BalancedUpperCertificates.upper_size_polynomial r k _ K hK
    (fun i _ => extend_bounded _ K hK (NetworkComplementCounting.family_bounded r U K hU) i)

def forward (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r)) :
    Proof [upper r k U] [upper r k (net.run U)] :=
  contrapositive (thresholdBackward r (k+1) net U)

def backward (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r)) :
    Proof [upper r k (net.run U)] [upper r k U] :=
  contrapositive (thresholdForward r (k+1) net U)

private theorem scale_budget (L n d K : Nat) :
    8*(2^174*L*n^86*(d+1)*2^d*K)=2^177*L*n^86*(d+1)*2^d*K := by
  rw [show (2^177:Nat)=8*2^174 by decide]
  ac_rfl

theorem forward_symbols (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (forward r k net U).symbols≤
      2^177*NetworkComplementCounting.budgetConstant*(2^r)^86*(net.depth+1)*2^net.depth*K := by
  have h := Nat.mul_le_mul_left 8 (thresholdBackward_symbols r (k+1) net U K hK hU)
  rw [scale_budget] at h
  exact Nat.le_trans (contrapositive_symbols _) h

theorem backward_symbols (r k : Nat) (net : Network.Net (2^r)) (U : Network.Wires (2^r))
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (backward r k net U).symbols≤
      2^177*NetworkComplementCounting.budgetConstant*(2^r)^86*(net.depth+1)*2^net.depth*K := by
  have h := Nat.mul_le_mul_left 8 (thresholdForward_symbols r (k+1) net U K hK hU)
  rw [scale_budget] at h
  exact Nat.le_trans (contrapositive_symbols _) h

theorem forward_symbols_polynomial (r k : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (forward r k net U).symbols≤
      2^(D+177)*NetworkComplementCounting.budgetConstant*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (forward_symbols r k net U K hK hU)
    (NetworkCountingBounds.network_budget_polynomial 177
      (CountingSplit.splitLeafBudget+ComplementCounting.leafBudget) r D net.depth K hd)

theorem backward_symbols_polynomial (r k : Nat) (net : Network.Net (2^r))
    (U : Network.Wires (2^r)) (K D : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) (hd : net.depth≤D*(r+1)) :
    (backward r k net U).symbols≤
      2^(D+177)*NetworkComplementCounting.budgetConstant*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (backward_symbols r k net U K hK hU)
    (NetworkCountingBounds.network_budget_polynomial 177
      (CountingSplit.splitLeafBudget+ComplementCounting.leafBudget) r D net.depth K hd)

end MlkPsim.LK.NetworkZeroUpperCertificates
