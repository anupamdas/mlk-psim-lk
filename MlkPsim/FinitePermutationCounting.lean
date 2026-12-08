import MlkPsim.FiniteRotationPadding
import MlkPsim.NetworkPrefixPadding
import MlkPsim.DyadicGrowthAutomation

namespace MlkPsim.LK.FinitePermutationCounting
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m : Nat}

def embedded (r : Nat) (hm : m≤2^r) (p : Perm m) := p.embed (PrefixPadding.inclusion m (2^r) hm)
theorem output_family (r : Nat) (hm : m≤2^r) (p : Perm m) (F : Fin m → Formula) :
    (fun i => FiniteRotationPadding.family r F ((embedded r hm p).toFun i))=
      FiniteRotationPadding.family r (fun j => F (p.toFun j)) := by
  funext i
  by_cases hi : i.val<m
  · simp [embedded,Perm.embed,WireInclusion.extend,PrefixPadding.inclusion,WireInclusion.interval,
      FiniteRotationPadding.family,extend,hi]
  · simp [embedded,Perm.embed,WireInclusion.extend,PrefixPadding.inclusion,WireInclusion.interval,
      FiniteRotationPadding.family,extend,hi]
def formula (r : Nat) (p : Perm m) (F : Fin m → Formula) :=
  pairEq (1+2*r) (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter r (fun j => F (p.toFun j)))
def prove (r : Nat) (hm : m≤2^r) (p : Perm m) (F : Fin m → Formula) : Proof [] [formula r p F] :=
  DAG.castProof rfl (by
    simp only [PermutationCounting.formula,output_family,FiniteRotationPadding.counter_identity]
    rfl) (PermutationCounting.permutation r (embedded r hm p) (FiniteRotationPadding.family r F))
def budget (r K : Nat) := 2^162*(CountingSplit.splitLeafBudget+1)*(2^r)^86*K
theorem prove_symbols (r K : Nat) (hm : m≤2^r) (p : Perm m) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (prove r hm p F).symbols≤budget r K := by
  simp only [prove,DAG.castProof_symbols]
  exact PermutationCounting.permutation_symbols_polynomial r _ _ K hK (fun i => extend_bounded F K hK hF i.val)
theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r m (hm : m≤2^r) K (p : Perm m) (F : Fin m → Formula),
    1≤K → (∀i,(F i).size≤K) → (prove r hm p F).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => 2^162*(CountingSplit.splitLeafBudget+1)*(2^r)^86) := by dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩; intro r m hm K p F hK hF
  exact Nat.le_trans (prove_symbols r K hm p F hK hF)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.FinitePermutationCounting
