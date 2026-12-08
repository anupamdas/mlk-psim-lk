import MlkPsim.FiniteCounterPaddingCertificates
import MlkPsim.CounterWidthUpperTransport
import MlkPsim.FiniteHalverCountingCertificates
import MlkPsim.CounterEqualityConjugation

namespace MlkPsim.LK.FiniteCounterUpperHeight
open CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedUpperCertificates
variable {m : Nat}

theorem width_le (r R : Nat) (hR : r≤R) : 1+2*r≤1+2*R := by omega
def up (r R : Nat) (hR : r≤R) (hm : m≤2^r) (k : Nat) (F : Fin m → Formula) :
    Proof [FiniteHalverCountingCertificates.upper r k F] [FiniteHalverCountingCertificates.upper R k F] :=
  (CounterWidthUpperTransport.rule false (1+2*r) (1+2*R) k (width_le r R hR)
    (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter_width _ _)).chain
    (FiniteNetworkUpper.pairForward (1+2*R) k (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter R F)
      (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width _ _))
      (FinitePaddedCounting.counter_width _ _) (FiniteCounterPaddingCertificates.toHeight r R hR hm F))
def down (r R : Nat) (hR : r≤R) (hm : m≤2^r) (k : Nat) (F : Fin m → Formula) :
    Proof [FiniteHalverCountingCertificates.upper R k F] [FiniteHalverCountingCertificates.upper r k F] :=
  (FiniteNetworkUpper.pairForward (1+2*R) k (FinitePaddedCounting.counter R F) (FinitePaddedCounting.counter r F)
    (FinitePaddedCounting.counter_width _ _)
    (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width _ _))
    (CounterEqualityConjugation.inverse (1+2*R) _ _
      (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width r F))
      (FinitePaddedCounting.counter_width R F) (FiniteCounterPaddingCertificates.toHeight r R hR hm F))).chain
    (CounterWidthUpperTransport.rule true (1+2*r) (1+2*R) k (width_le r R hR)
      (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter_width _ _))

def M (R K : Nat) := (2^R)^10*K
def E (R K : Nat) := 2^37*(2^R)^56*K
def budget (R K : Nat) := 4*(M R K*CounterWidthUpperTransport.proofBudget (1+2*R)+
  8*(E R K+M R K*reflBudget (1+2*R)+6*(M R K*transBudget (1+2*R))+
    3*(M R K*BalancedThresholdTransport.transportBudget (1+2*R))))
theorem bounds (r R K : Nat) (hR : r≤R) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    PairBounded (FinitePaddedCounting.counter r F) (M R K) ∧ PairBounded (FinitePaddedCounting.counter R F) (M R K) := by
  have hs := LazyCutCounterBridge.bounded r R K (FiniteRotationPadding.family r F) hR hK
    (fun i => extend_bounded F K hK hF i.val)
  rw [FiniteRotationPadding.counter_identity] at hs
  exact ⟨hs,FiniteNetworkCounting.counter_bounded R K F hK hF⟩

theorem symbols (r R k K : Nat) (hR : r≤R) (hm : m≤2^r) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (up r R hR hm k F).symbols≤budget R K ∧ (down r R hR hm k F).symbols≤budget R K := by
  have hM : 1≤M R K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  obtain ⟨hs,hb⟩ := bounds r R K hR F hK hF
  let e := FiniteCounterPaddingCertificates.toHeight r R hR hm F
  let inv := CounterEqualityConjugation.inverse (1+2*R) _ _
    (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width r F))
    (FinitePaddedCounting.counter_width R F) e
  let a := CounterWidthUpperTransport.rule false (1+2*r) (1+2*R) k (width_le r R hR)
    (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter_width _ _)
  let b := FiniteNetworkUpper.pairForward (1+2*R) k (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter R F)
    (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width _ _)) (FinitePaddedCounting.counter_width _ _) e
  let c := FiniteNetworkUpper.pairForward (1+2*R) k (FinitePaddedCounting.counter R F) (FinitePaddedCounting.counter r F)
    (FinitePaddedCounting.counter_width _ _) (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width _ _)) inv
  let d := CounterWidthUpperTransport.rule true (1+2*r) (1+2*R) k (width_le r R hR)
    (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter_width _ _)
  have he := FiniteCounterPaddingCertificates.toHeight_symbols r R K hR hm F hK hF
  change e.symbols≤E R K at he
  have hi := CounterEqualityConjugation.inverse_symbols (1+2*R) (M R K) _ _
    (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width r F))
    (FinitePaddedCounting.counter_width R F) e hM hs hb
  have ha := CounterWidthUpperTransport.rule_symbols false (1+2*r) (1+2*R) k (M R K) (width_le r R hR) _ (FinitePaddedCounting.counter_width _ _) hM hs
  have hb' := FiniteNetworkUpper.pairForward_symbols (1+2*R) k (M R K) _ _
    (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width r F)) (FinitePaddedCounting.counter_width R F) e hM hs hb
  have hc := FiniteNetworkUpper.pairForward_symbols (1+2*R) k (M R K) _ _
    (FinitePaddedCounting.counter_width R F) (CounterPaddingStructure.width_mono _ (width_le r R hR) (FinitePaddedCounting.counter_width r F)) inv hM hb hs
  have hd := CounterWidthUpperTransport.rule_symbols true (1+2*r) (1+2*R) k (M R K) (width_le r R hR) _ (FinitePaddedCounting.counter_width _ _) hM hs
  have hu := Proof.chain_symbols a b
  have hv := Proof.chain_symbols c d
  change a.symbols≤_ at ha
  change b.symbols≤_ at hb'
  change c.symbols≤_ at hc
  change d.symbols≤_ at hd
  change inv.symbols≤_ at hi
  change (up r R hR hm k F).symbols≤_ at hu
  change (down r R hR hm k F).symbols≤_ at hv
  unfold budget
  constructor <;> omega

theorem budget_scale (R K : Nat) : budget R K=K*budget R 1 := by
  have alg (Z A B C T W K : Nat) : 4*((Z*K)*W+8*(A*K+(Z*K)*B+6*((Z*K)*C)+3*((Z*K)*T)))=
      K*(4*((Z*1)*W+8*(A*1+(Z*1)*B+6*((Z*1)*C)+3*((Z*1)*T)))) := by
    simp only [Nat.mul_one,Nat.mul_add]; ac_rfl
  unfold budget M E
  exact alg _ _ _ _ _ _ _
theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r R (hR : r≤R) m (hm : m≤2^r) k K (F : Fin m → Formula),
    1≤K → (∀i,(F i).size≤K) →
      (up r R hR hm k F).symbols≤C*(2^R)^d*K ∧ (down r R hR hm k F).symbols≤C*(2^R)^d*K := by
  have hp : DyadicGrowth.Bound (fun R _ => budget R 1) := by dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r R hR m hm k K F hK hF
  have h := symbols r R k K hR hm F hK hF
  have hb : budget R K≤C*(2^R)^d*K := by
    rw [budget_scale]
    simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hp R 0)
  exact ⟨Nat.le_trans h.1 hb,Nat.le_trans h.2 hb⟩
end MlkPsim.LK.FiniteCounterUpperHeight
