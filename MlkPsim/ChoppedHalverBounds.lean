import MlkPsim.ChoppedHalverSizes

namespace MlkPsim.LK.ChoppedHalverCertificates
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m half : Nat}

def inputBudget (r D K : Nat) := 8*(ExtremeInputCounting.budget r K+M r D K*reflBudget (1+2*r)+
  6*(M r D K*transBudget (1+2*r))+3*(M r D K*BalancedThresholdTransport.transportBudget (1+2*r)))
def outputBudget (r D K : Nat) := 4*(K*SmallPointwiseCounting.budget r (S D)+3*(M r D K*UpperComparisonTransport.proofBudget (1+2*r))+
  8*(FinitePermutationCounting.budget r (K*S D)+3*(M r D K*BalancedThresholdTransport.transportBudget (1+2*r))))

theorem inputForward_symbols (r D k K : Nat) (hn : 2*half≤2^r) (H : Net (2*half)) (hd : H.depth≤D)
    (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) :
    (inputForward r hn k e c U).symbols≤inputBudget r D K := by
  have hb := counters_bounded r D K H hd e c U hK hU
  let E := ExtremeInputCounting.prove r hn e c U
  let I := CounterEqualityConjugation.inverse (1+2*r) _ _ (FinitePaddedCounting.counter_width r (ExtremeInputCounting.big e c U))
    (FinitePaddedCounting.counter_width r (FiniteNetworkUpper.labels c U)) E
  have he := ExtremeInputCounting.prove_symbols r K hn e c U hK hU
  have hi := CounterEqualityConjugation.inverse_symbols (1+2*r) (M r D K) _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) E (M_pos r D K hK) hb.2.1 hb.1
  have hi' : I.symbols≤ExtremeInputCounting.budget r K+M r D K*reflBudget (1+2*r)+6*(M r D K*transBudget (1+2*r)) := by
    change I.symbols≤_ at hi
    change E.symbols≤_ at he
    omega
  have hf := FiniteNetworkUpper.pairForward_symbols (1+2*r) k (M r D K) _ _
    (FinitePaddedCounting.counter_width r (FiniteNetworkUpper.labels c U)) (FinitePaddedCounting.counter_width r (ExtremeInputCounting.big e c U))
    I (M_pos r D K hK) hb.1 hb.2.1
  change (inputForward r hn k e c U).symbols≤_ at hf
  exact Nat.le_trans hf (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hi' _))

theorem outputForward_symbols (r D ratio k K : Nat) (hn : 2*half≤2^r) (H : Net (2*half)) (hd : H.depth≤D)
    (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) :
    (outputForward r ratio k hn H e c U).symbols≤outputBudget r D K := by
  have hb := counters_bounded r D K H hd e c U hK hU
  have hu (i) : (U i).size≤K := by have := hU i; omega
  have hc := ChoppedHalverCounting.prove_symbols r D K H hd e c U hK hu
  have hs := (output_sizes D K H hd e c U hK hu).2
  have he := InclusionCounterEquality.prove_symbols r (K*S D) hn (orderedOutput (network H e c).1)
    (ChoppedHalverCounting.small H e c U) (Nat.mul_pos hK (S_pos D)) hs
  let C := ChoppedHalverCounting.prove r H e c U
  let E := InclusionCounterEquality.prove r hn (orderedOutput (network H e c).1) (ChoppedHalverCounting.small H e c U)
  let P := UpperComparisonTransport.fromComparison (1+2*r) (k/ratio) _ _
    (FinitePaddedCounting.counter_width r (ChoppedHalverCounting.laid H e c U))
    (FinitePaddedCounting.counter_width r (ChoppedHalverCounting.large H e c U)) C
  let Q := FiniteNetworkUpper.pairForward (1+2*r) (k/ratio) _ _
    (FinitePaddedCounting.counter_width r (ChoppedHalverCounting.laid H e c U))
    (FinitePaddedCounting.counter_width r (ChoppedHalverCounting.small H e c U)) E
  have hp := UpperComparisonTransport.fromComparison_symbols (1+2*r) (k/ratio) (M r D K) _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) C (M_pos r D K hK) hb.2.2.1 hb.2.2.2.1
  have hq := FiniteNetworkUpper.pairForward_symbols (1+2*r) (k/ratio) (M r D K) _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) E (M_pos r D K hK) hb.2.2.1 hb.2.2.2.2
  have hp' : P.symbols≤K*SmallPointwiseCounting.budget r (S D)+3*(M r D K*UpperComparisonTransport.proofBudget (1+2*r)) := by
    change P.symbols≤_ at hp
    change C.symbols≤K*SmallPointwiseCounting.budget r (S D) at hc
    omega
  have hq' : Q.symbols≤8*(FinitePermutationCounting.budget r (K*S D)+3*(M r D K*BalancedThresholdTransport.transportBudget (1+2*r))) := by
    change Q.symbols≤_ at hq
    change E.symbols≤_ at he
    exact Nat.le_trans hq (Nat.mul_le_mul_left 8 (Nat.add_le_add_right he _))
  have ht := Proof.chain_symbols P Q
  change (outputForward r ratio k hn H e c U).symbols≤_ at ht
  have combine (p q X Y : Nat) (hp : p≤X) (hq : q≤Y) : 4*p+4*q≤4*(X+Y) := by rw [Nat.mul_add]; omega
  exact Nat.le_trans ht (combine _ _ _ _ hp' hq')
end MlkPsim.LK.ChoppedHalverCertificates
