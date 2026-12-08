import MlkPsim.ExtremeInputCounting

namespace MlkPsim.LK.ExtremeInputCounting
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m n : Nat}

def rule (r : Nat) (e : WireInclusion m n) (c : Bool) (U : Wires m) :=
  CountingEquality.transRule (1+2*r) (FinitePaddedCounting.counter r (big e c U)) (FinitePaddedCounting.counter r (image e c U))
    (FinitePaddedCounting.counter r (FiniteNetworkUpper.labels c U))
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
def formula (r : Nat) (e : WireInclusion m n) (c : Bool) (U : Wires m) :=
  pairEq (1+2*r) (FinitePaddedCounting.counter r (big e c U)) (FinitePaddedCounting.counter r (FiniteNetworkUpper.labels c U))
def prove (r : Nat) (hn : n≤2^r) (e : WireInclusion m n) (c : Bool) (U : Wires m) : Proof [] [formula r e c U] :=
  (rule r e c U).applyClosedTwo (localProof r e c U) (InclusionCounterEquality.prove r hn e (FiniteNetworkUpper.labels c U))

theorem big_size (e : WireInclusion m n) (c : Bool) (U : Wires m) (K : Nat) (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) (j : Fin n) :
    (big e c U j).size≤2*K := by
  have h2 : 2≤2*K := Nat.mul_le_mul_left 2 hK
  have hf : (fill e c U j).size+1≤2*K := by
    cases hj : e.locate j with
    | some i => have h := hU i; simp only [fill,hj]; omega
    | none => cases c <;> simp only [fill,hj,Bool.false_eq_true,↓reduceIte,Form.size] <;> omega
  exact Nat.le_trans (FiniteNetworkUpper.labels_size c (fill e c U) j) hf

def budget (r K : Nat) := K*SmallPointwiseCounting.equalityBudget r 2+FinitePermutationCounting.budget r K+
  6*((2^r)^10*(2*K)*CountingEquality.transBudget (1+2*r))
theorem prove_symbols (r K : Nat) (hn : n≤2^r) (e : WireInclusion m n) (c : Bool) (U : Wires m)
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) : (prove r hn e c U).symbols≤budget r K := by
  have hs (i) : (FiniteNetworkUpper.labels c U i).size≤K := Nat.le_trans (FiniteNetworkUpper.labels_size c U i) (hU i)
  have hK2 : 1≤2*K := by omega
  have h0 := localProof_symbols r K e c U hK (fun i => by have := hU i; omega)
  have h1 := InclusionCounterEquality.prove_symbols r K hn e (FiniteNetworkUpper.labels c U) hK hs
  let M := (2^r)^10*(2*K)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK2
  have hbs := FiniteNetworkCounting.counter_bounded r (2*K) _ hK2 (big_size e c U K hK hU)
  have his := FiniteNetworkCounting.counter_bounded r (2*K) (image e c U) hK2
    (fun j => Nat.le_trans (InclusionCounterEquality.filled_size e _ K hK hs j) (by omega))
  have hss := FiniteNetworkCounting.counter_bounded r (2*K) (FiniteNetworkUpper.labels c U) hK2
    (fun j => Nat.le_trans (hs j) (by omega))
  have hr := CountingEquality.transRule_symbols (1+2*r) M _ _ _ hM
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) hbs his hss
  change (rule r e c U).symbols≤_ at hr
  have hm := Nat.mul_le_mul_left 6 hr
  have hp := PermutationCounting.applyClosedTwo_symbols_le (rule r e c U) (localProof r e c U)
    (InclusionCounterEquality.prove r hn e (FiniteNetworkUpper.labels c U))
  change (prove r hn e c U).symbols≤_ at hp
  unfold budget
  dsimp only [M] at hm
  omega

theorem budget_scale (r K : Nat) : budget r K=K*budget r 1 := by
  have alg (A B C D K : Nat) : K*A+B*K+6*(C*(2*K)*D)=K*(1*A+B*1+6*(C*(2*1)*D)) := by
    simp only [Nat.one_mul,Nat.mul_one,Nat.mul_add]
    ac_rfl
  unfold budget FinitePermutationCounting.budget
  exact alg _ _ _ _ K

theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r m n (hn : n≤2^r) K (e : WireInclusion m n) c (U : Wires m),
    1≤K → (∀i,(U i).size+1≤K) → (prove r hn e c U).symbols≤C*(2^r)^d*K := by
  have hp : DyadicGrowth.Bound (fun r _ => budget r 1) := by dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r m n hn K e c U hK hU
  have hb := prove_symbols r K hn e c U hK hU
  rw [budget_scale] at hb
  exact Nat.le_trans hb (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hp r 0))
end MlkPsim.LK.ExtremeInputCounting
