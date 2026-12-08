import MlkPsim.PrefixCounterUpdate
import MlkPsim.FinitePortNeighborhoodCounting

namespace MlkPsim.LK.PrefixCounterComparison
open CarrySave BalancedCarrySave BalancedCountingCertificates PermutationCounting
variable {n : Nat}

def localProof (i : Nat) (F : Fin n → Formula) (j : Fin n) : Proof [PrefixCounterUpdate.initial i F j] [F j] :=
  if h : j.val<i then DAG.castProof (by rw [PrefixCounterUpdate.initial,if_pos h]) rfl (.ax (F j) (by simp) (by simp))
  else DAG.castProof (by rw [PrefixCounterUpdate.initial,if_neg h]) rfl (.botL (by simp))
theorem localProof_symbols (i K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) (j : Fin n) :
    (localProof i F j).symbols≤3*K := by
  have h := hF j
  unfold localProof
  split <;> simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size] <;> omega

def formula (r i : Nat) (F : Fin n → Formula) :=
  pairLe (1+2*r) (PrefixCounterUpdate.counter r i F) (FinitePaddedCounting.counter r F)
def prove (r i : Nat) (F : Fin n → Formula) : Proof [] [formula r i F] :=
  FinitePaddedCounting.prove r (PrefixCounterUpdate.initial i F) F
    (fun j _ => FinitePortNeighborhoodCounting.extendInclusion _ F (localProof i F) j)
theorem prove_symbols (r i K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) :
    (prove r i F).symbols≤2^94*(leafBudget+1)*(2^r)^49*(K+6*(3*K+3)+1) := by
  exact FinitePaddedCounting.prove_symbols r (PrefixCounterUpdate.initial i F) F
    (fun j _ => FinitePortNeighborhoodCounting.extendInclusion _ F (localProof i F) j) K (3*K+3) hK
    (PrefixCounterUpdate.initial_size i K F hK hF) hF
    (fun j _ => FinitePortNeighborhoodCounting.extendInclusion_symbols _ F (localProof i F) (3*K) (localProof_symbols i K F hK hF) j)

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n i K (F : Fin n → Formula),1≤K → (∀j,(F j).size≤K) →
    (prove r i F).symbols≤C*(2^r)^d*K := by
  let A := 2^94*(leafBudget+1)
  refine ⟨56*A,49,Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (by omega)),?_⟩
  intro r n i K F hK hF
  have hs := prove_symbols r i K F hK hF
  have hInside : K+6*(3*K+3)+1≤56*K := by omega
  have hm := Nat.mul_le_mul_left (A*(2^r)^49) hInside
  have he : A*(2^r)^49*(56*K)=(56*A)*(2^r)^49*K := by ac_rfl
  rw [he] at hm
  exact Nat.le_trans hs hm
end MlkPsim.LK.PrefixCounterComparison
