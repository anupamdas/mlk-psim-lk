import MlkPsim.ChoppedHalverPolynomial

namespace MlkPsim.LK.InclusionUpper
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedUpperCertificates
variable {m n : Nat}

def prove (r : Nat) (hn : n≤2^r) (k : Nat) (e : WireInclusion m n) (F : Fin m → Formula) :
    Proof [FiniteHalverCountingCertificates.upper r k F]
      [FiniteHalverCountingCertificates.upper r k (InclusionCounterEquality.filled e F)] :=
  FiniteNetworkUpper.pairForward (1+2*r) k _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (CounterEqualityConjugation.inverse (1+2*r) _ _
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
      (InclusionCounterEquality.prove r hn e F))
def budget (r K : Nat) := 8*(FinitePermutationCounting.budget r K+((2^r)^10*K)*reflBudget (1+2*r)+
  6*(((2^r)^10*K)*transBudget (1+2*r))+3*(((2^r)^10*K)*BalancedThresholdTransport.transportBudget (1+2*r)))
theorem prove_symbols (r k K : Nat) (hn : n≤2^r) (e : WireInclusion m n) (F : Fin m → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (prove r hn k e F).symbols≤budget r K := by
  have hFill := InclusionCounterEquality.filled_size e F K hK hF
  have hM : 1≤(2^r)^10*K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have hb := FiniteNetworkCounting.counter_bounded r K F hK hF
  have hf := FiniteNetworkCounting.counter_bounded r K _ hK hFill
  let E := InclusionCounterEquality.prove r hn e F
  let I := CounterEqualityConjugation.inverse (1+2*r) _ _
    (FinitePaddedCounting.counter_width r (InclusionCounterEquality.filled e F))
    (FinitePaddedCounting.counter_width r F) E
  have he := InclusionCounterEquality.prove_symbols r K hn e F hK hF
  have hi := CounterEqualityConjugation.inverse_symbols (1+2*r) ((2^r)^10*K) _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) E hM hf hb
  have hp := FiniteNetworkUpper.pairForward_symbols (1+2*r) k ((2^r)^10*K) _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) I hM hb hf
  change E.symbols≤_ at he
  change I.symbols≤_ at hi
  change (prove r hn k e F).symbols≤_ at hp
  apply Nat.le_trans hp
  unfold budget
  omega
theorem budget_scale (r K : Nat) : budget r K=K*budget r 1 := by
  have he (A X R T U K : Nat) :
      8*(K*A+(X*K)*R+6*((X*K)*T)+3*((X*K)*U))=
      K*(8*(A+(X*1)*R+6*((X*1)*T)+3*((X*1)*U))) := by
    simp only [Nat.mul_add,Nat.mul_one]
    ac_rfl
  have hFin : FinitePermutationCounting.budget r K=K*FinitePermutationCounting.budget r 1 := by
    simpa only [Nat.mul_one] using ChoppedHalverCertificates.finiteBudget_scale r K 1
  unfold budget
  rw [hFin]
  exact he _ _ _ _ _ _
theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r m n (hn : n≤2^r) k K (e : WireInclusion m n) (F : Fin m → Formula),
    1≤K → (∀i,(F i).size≤K) → (prove r hn k e F).symbols≤C*(2^r)^d*K := by
  have hp : DyadicGrowth.Bound (fun r _ => budget r 1) := by unfold budget; dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r m n hn k K e F hK hF
  have h := prove_symbols r k K hn e F hK hF
  rw [budget_scale] at h
  exact Nat.le_trans h (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hp r 0))
end MlkPsim.LK.InclusionUpper
