import MlkPsim.ProjectionUpper

namespace MlkPsim.LK.ProjectionUpper
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedUpperCertificates
variable {m n : Nat}

def budget (r K : Nat) :=
  4*(K*SmallPointwiseCounting.budget r 2+3*((2^r)^10*K*UpperComparisonTransport.proofBudget (1+2*r)))+
  32*(FinitePermutationCounting.budget r K+3*((2^r)^10*K*BalancedThresholdTransport.transportBudget (1+2*r)))
theorem prove_symbols (r k K : Nat) (hn : n≤2^r) (e : WireInclusion m n) (c : Bool) (U : Wires n)
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) : (prove r hn k e c U).symbols≤budget r K := by
  have hu (i) : (U i).size≤K := by have := hU i; omega
  have hL (i) : (FiniteNetworkUpper.labels c U i).size≤K := Nat.le_trans (FiniteNetworkUpper.labels_size c U i) (hU i)
  have hP (i) : (FiniteNetworkUpper.labels c (project e U) i).size≤K :=
    Nat.le_trans (FiniteNetworkUpper.labels_size c (project e U) i) (hU (e.forward i))
  have hPlaced := InclusionCounterEquality.filled_size e _ K hK hP
  have hM : 1≤(2^r)^10*K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have hb (F : Fin n → Formula) (hF : ∀i,(F i).size≤K) := FiniteNetworkCounting.counter_bounded r K F hK hF
  have hs := FiniteNetworkCounting.counter_bounded r K _ hK hP
  let C := localProof r e c U
  let E := InclusionCounterEquality.prove r hn e (FiniteNetworkUpper.labels c (project e U))
  let P := UpperComparisonTransport.fromComparison (1+2*r) k _ _
    (FinitePaddedCounting.counter_width r (placed e c U))
    (FinitePaddedCounting.counter_width r (FiniteNetworkUpper.labels c U)) C
  let Q := FiniteNetworkUpper.pairForward (1+2*r) k _ _
    (FinitePaddedCounting.counter_width r (placed e c U))
    (FinitePaddedCounting.counter_width r (FiniteNetworkUpper.labels c (project e U))) E
  have hc := localProof_symbols r K e c U hK hu
  have he := InclusionCounterEquality.prove_symbols r K hn e _ hK hP
  have hp := UpperComparisonTransport.fromComparison_symbols (1+2*r) k ((2^r)^10*K) _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) C hM (hb _ hPlaced) (hb _ hL)
  have hq := FiniteNetworkUpper.pairForward_symbols (1+2*r) k ((2^r)^10*K) _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) E hM (hb _ hPlaced) hs
  change P.symbols≤_ at hp
  change Q.symbols≤_ at hq
  change C.symbols≤_ at hc
  change E.symbols≤_ at he
  have ht := Proof.chain_symbols P Q
  change (prove r hn k e c U).symbols≤_ at ht
  apply Nat.le_trans ht
  unfold budget
  omega
theorem budget_scale (r K : Nat) : budget r K=K*budget r 1 := by
  have hFin (r K : Nat) : FinitePermutationCounting.budget r K=K*FinitePermutationCounting.budget r 1 := by
    have he (A X K : Nat) : A*X*K=K*(A*X*1) := by simp only [Nat.mul_one]; ac_rfl
    unfold FinitePermutationCounting.budget
    exact he _ _ _
  unfold budget
  rw [hFin r K]
  have he (A B C X Y K : Nat) :
      4*(K*A+3*(X*K*B))+32*(K*C+3*(X*K*Y))=
      K*(4*(1*A+3*(X*1*B))+32*(C+3*(X*1*Y))) := by
    simp only [Nat.mul_add,Nat.one_mul,Nat.mul_one]
    ac_rfl
  exact he _ _ _ _ _ _
theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r m n (hn : n≤2^r) k K (e : WireInclusion m n) c (U : Wires n),
    1≤K → (∀i,(U i).size+1≤K) → (prove r hn k e c U).symbols≤C*(2^r)^d*K := by
  have hp : DyadicGrowth.Bound (fun r _ => budget r 1) := by unfold budget; dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r m n hn k K e c U hK hU
  have h := prove_symbols r k K hn e c U hK hU
  rw [budget_scale] at h
  exact Nat.le_trans h (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hp r 0))
end MlkPsim.LK.ProjectionUpper
