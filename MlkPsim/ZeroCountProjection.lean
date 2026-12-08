import MlkPsim.SingletonComparison
import MlkPsim.UpperComparisonTransport

namespace MlkPsim.LK.ZeroCountProjection
open Network CarrySave BalancedCarrySave CountingEquality BalancedUpperCertificates
open SingletonCounterCertificates (single)
variable {n : Nat}

def first (r : Nat) (F : FormulaWires n) (i : Fin n) :
    Proof [pairUpper (1+2*r) 0 (FinitePaddedCounting.counter r F)]
      [pairUpper (1+2*r) 0 (FinitePaddedCounting.counter r (single i (F i)))] :=
  UpperComparisonTransport.fromComparison (1+2*r) 0 _ _ (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (SingletonComparison.prove r F i)

def second (r : Nat) (hn : n≤2^r) (F : FormulaWires n) (i : Fin n) :
    Proof [pairUpper (1+2*r) 0 (FinitePaddedCounting.counter r (single i (F i)))] [pairUpper (1+2*r) 0 (base (F i))] :=
  FiniteNetworkUpper.pairForward (1+2*r) 0 _ _ (FinitePaddedCounting.counter_width _ _)
    (SingletonCounterCertificates.base_width _ (by omega) _) (SingletonCounterCertificates.prove r hn i (F i))

def prove (r : Nat) (hn : n≤2^r) (F : FormulaWires n) (i : Fin n) :
    Proof [pairUpper (1+2*r) 0 (FinitePaddedCounting.counter r F)] [.neg (F i)] :=
  ((first r F i).chain (second r hn F i)).chain (BaseZeroCertificates.rule (1+2*r) (by omega) (F i))

def coefficient (r : Nat) :=
  16*(SingletonComparison.coefficient r+3*(2^r)^10*UpperComparisonTransport.proofBudget (1+2*r))+
  128*(SingletonCounterCertificates.coefficient r+3*(2^r)^10*BalancedThresholdTransport.transportBudget (1+2*r))+
  4*BaseZeroCertificates.proofBudget (1+2*r)

theorem prove_symbols (r K : Nat) (hn : n≤2^r) (F : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i : Fin n) :
    (prove r hn F i).symbols≤coefficient r*K := by
  let M := (2^r)^10*K
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) hK
  have hKM : K≤M := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (Nat.pow_pos (Nat.two_pow_pos r) : 1≤(2^r)^10)
  have hSingle (j : Fin n) : (single i (F i) j).size≤K := by unfold single; split; exact hF i; exact hK
  have hS := FiniteNetworkCounting.counter_bounded r K (single i (F i)) hK hSingle
  have hT := FiniteNetworkCounting.counter_bounded r K F hK hF
  have hA := SingletonCounterCertificates.base_bounded M hM (F i) (Nat.le_trans (hF i) hKM)
  have hc := SingletonComparison.prove_symbols r K F hK hF i
  have he := SingletonCounterCertificates.prove_symbols r K hn i (F i) hK (hF i)
  have h0 := UpperComparisonTransport.fromComparison_symbols (1+2*r) 0 M _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (SingletonComparison.prove r F i) hM hS hT
  change (first r F i).symbols≤_ at h0
  have h1 := FiniteNetworkUpper.pairForward_symbols (1+2*r) 0 M _ _
    (FinitePaddedCounting.counter_width _ _) (SingletonCounterCertificates.base_width _ (by omega) _)
    (SingletonCounterCertificates.prove r hn i (F i)) hM hS hA
  change (second r hn F i).symbols≤_ at h1
  have h2 := BaseZeroCertificates.rule_symbols (1+2*r) K (by omega) (F i) hK (hF i)
  have hs0 := Proof.chain_symbols (first r F i) (second r hn F i)
  have hs1 := Proof.chain_symbols ((first r F i).chain (second r hn F i)) (BaseZeroCertificates.rule (1+2*r) (by omega) (F i))
  change (prove r hn F i).symbols≤_ at hs1
  dsimp only [coefficient,M] at *
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
  simp only [Nat.mul_comm K (UpperComparisonTransport.proofBudget (1+2*r)),
    Nat.mul_comm K (BalancedThresholdTransport.transportBudget (1+2*r)),Nat.mul_comm K (BaseZeroCertificates.proofBudget (1+2*r))] at *
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) K (F : FormulaWires n),1≤K → (∀i,(F i).size≤K) →
    ∀i,(prove r hn F i).symbols≤C*(2^r)^d*K := by
  have hg : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,SingletonComparison.coefficient,SingletonCounterCertificates.coefficient,
      UpperComparisonTransport.proofBudget,UpperComparisonTransport.formulaBudget,UpperComparisonTransport.baseBudget,
      BaseZeroCertificates.proofBudget,BaseZeroCertificates.formulaBudget,OccurrenceTailInvariant.thresholdBudget,
      BalancedThresholdTransport.transportBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n hn K F hK hF i
  exact Nat.le_trans (prove_symbols r K hn F hK hF i)
    (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.ZeroCountProjection
