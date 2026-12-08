import MlkPsim.RankIntervalLeaf
import MlkPsim.FiniteComplementCertificates

namespace MlkPsim.LK.MaskedComplementCertificates
open BalancedCarrySave PermutationCounting GlobalSumConservation
open ComplementCounting (complement)
open FiniteMaskPartition (selected)
variable {n : Nat}

def localProof (mask : Fin n → Bool) (F G : Fin n → Formula) (j : Nat) :
    Proof [] [leafEquation (extend (selected mask F) j) (extend (selected mask (complement F)) j)
      (extend (selected mask G) j) (extend (selected mask (complement G)) j)] :=
  if hj : j<n then
    if hm : mask ⟨j,hj⟩=true then
      DAG.castProof rfl (by simp only [extend_below _ j hj,selected,hm,↓reduceIte,complement,ComplementCounting.leafFormula])
        (ComplementCounting.leafProof (F ⟨j,hj⟩) (G ⟨j,hj⟩))
    else DAG.castProof rfl (by simp only [extend_below _ j hj,selected,hm,Bool.false_eq_true,↓reduceIte]) RankCutLowerCounting.zeroLeaf
  else DAG.castProof rfl (by simp only [extend,hj,↓reduceDIte]) RankCutLowerCounting.zeroLeaf

def formula (r : Nat) (mask : Fin n → Bool) (F G : Fin n → Formula) :=
  equation r (extend (selected mask F)) (extend (selected mask (complement F)))
    (extend (selected mask G)) (extend (selected mask (complement G)))
def prove (r : Nat) (mask : Fin n → Bool) (F G : Fin n → Formula) : Proof [] [formula r mask F G] :=
  GlobalSumConservation.prove r (extend (selected mask F)) (extend (selected mask (complement F)))
    (extend (selected mask G)) (extend (selected mask (complement G))) (fun j _ => localProof mask F G j)

def leafCoefficient := ComplementCounting.leafBudget+CountingSplit.splitLeafBudget

theorem localProof_symbols (mask : Fin n → Bool) (F G : Fin n → Formula) (K : Nat) (hK : 1≤K)
    (hF : ∀i,(F i).size≤K) (hG : ∀i,(G i).size≤K) (j : Nat) :
    (localProof mask F G j).symbols≤K*leafCoefficient := by
  have h0 : CountingSplit.splitLeafBudget≤K*CountingSplit.splitLeafBudget := by
    simpa only [Nat.mul_one,Nat.mul_comm] using Nat.mul_le_mul_left CountingSplit.splitLeafBudget hK
  unfold localProof
  split
  · split
    · simp only [DAG.castProof_symbols]
      exact Nat.le_trans (ComplementCounting.leafProof_symbols _ _ K hK (hF _) (hG _))
        (Nat.mul_le_mul_left K (by unfold leafCoefficient; omega))
    · simp only [DAG.castProof_symbols]
      have h := RankCutLowerCounting.zeroLeaf_symbols
      have hc : CountingSplit.splitLeafBudget≤K*leafCoefficient := by
        have hh := Nat.mul_le_mul_left K (show CountingSplit.splitLeafBudget≤leafCoefficient by unfold leafCoefficient; omega)
        omega
      omega
  · simp only [DAG.castProof_symbols]
    have h := RankCutLowerCounting.zeroLeaf_symbols
    have hc : CountingSplit.splitLeafBudget≤K*leafCoefficient := by
      have hh := Nat.mul_le_mul_left K (show CountingSplit.splitLeafBudget≤leafCoefficient by unfold leafCoefficient; omega)
      omega
    omega

theorem prove_symbols (r K : Nat) (mask : Fin n → Bool) (F G : Fin n → Formula) (hK : 1≤K)
    (hF : ∀i,(F i).size≤K) (hG : ∀i,(G i).size≤K) :
    (prove r mask F G).symbols≤2^154*(leafCoefficient+1)*(2^r)^85*K := by
  have h2K : 1≤2*K := by omega
  have hF' := FiniteMaskPartition.selected_size mask F K hK hF
  have hG' := FiniteMaskPartition.selected_size mask G K hK hG
  have hNF := FiniteMaskPartition.selected_size mask (complement F) (2*K) h2K (ComplementCounting.complement_bounded F K hK hF)
  have hNG := FiniteMaskPartition.selected_size mask (complement G) (2*K) h2K (ComplementCounting.complement_bounded G K hK hG)
  have hs := GlobalConservationBounds.prove_symbols_polynomial r
    (extend (selected mask F)) (extend (selected mask (complement F)))
    (extend (selected mask G)) (extend (selected mask (complement G))) (fun j _ => localProof mask F G j)
    (2*K) (K*leafCoefficient) h2K
    (fun j _ => Nat.le_trans (extend_bounded _ K hK hF' j) (by omega))
    (fun j _ => extend_bounded _ (2*K) h2K hNF j)
    (fun j _ => Nat.le_trans (extend_bounded _ K hK hG' j) (by omega))
    (fun j _ => extend_bounded _ (2*K) h2K hNG j)
    (fun j _ => localProof_symbols mask F G K hK hF hG j)
  change (prove r mask F G).symbols≤_ at hs
  have hInside : 2*K+K*leafCoefficient+1≤4*(leafCoefficient+1)*K := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm K leafCoefficient,Nat.mul_assoc]
    omega
  have hm := Nat.mul_le_mul_left (2^152*(2^r)^85) hInside
  have he : 2^152*(2^r)^85*(4*(leafCoefficient+1)*K)=2^154*(leafCoefficient+1)*(2^r)^85*K := by
    rw [show (2^154:Nat)=2^152*4 by decide]
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans hs hm
end MlkPsim.LK.MaskedComplementCertificates
