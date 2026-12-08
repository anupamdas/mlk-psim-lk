import MlkPsim.DyadicReplacementGraph

namespace MlkPsim.LK.ReplacementPortGraph
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
local notation "roundingCost" => 2^192*(BalancedCountingCertificates.leafBudget+1)*(BoundaryRoundingCertificates.leafCoefficient+LocalBoundaryRounding.leafBudget+1)
local notation "perturbationCost" => 36*(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))+72+27*2^106

theorem prove_symbols (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+s))
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s g H S).symbols≤perturbationCost*(2^(r+s+2))^86*K := by
  simp only [prove,DAG.castProof_symbols]
  simpa only [Nat.add_zero] using BoundaryPerturbationCertificates.prove_symbols (r+s) 0 K (graph r s g)
    (ColumnRoundingCertificates.lift r s H) S hK (fun _ => hH _) hS
def majorityProof (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+s)) :
    Proof [] [formula r s g (ColumnRoundingCertificates.majority r s S) S] :=
  prove r s g (ColumnRoundingCertificates.majority r s S) S
theorem majorityProof_symbols (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+s))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (majorityProof r s g S).symbols≤(2^16*perturbationCost)*(2^(r+s+2))^107*K := by
  have hM : 1≤TensorMassAssembly.majorityBound s K := TensorExpansionCertificates.majorityBound_pos s K hK
  have hKM := TensorExpansionCertificates.majorityBound_ge s K
  have hh := prove_symbols r s (TensorMassAssembly.majorityBound s K) g (ColumnRoundingCertificates.majority r s S) S hM
    (ColumnRoundingCertificates.majority_size r s K S hK hS) (fun i => Nat.le_trans (hS i) hKM)
  have hp := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (show s≤r+s+2 by omega)) 21
  have factor (C N M K : Nat) : C*N^86*(2^16*M*K)=(2^16*C)*(N^86*M)*K := by ac_rfl
  change (majorityProof r s g S).symbols≤perturbationCost*(2^(r+s+2))^86*(2^16*(2^s)^21*K) at hh
  rw [factor] at hh
  have hm := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^16*perturbationCost) (Nat.mul_le_mul_left ((2^(r+s+2))^86) hp))
  rw [←Nat.pow_add] at hm
  exact Nat.le_trans hh hm
end MlkPsim.LK.ReplacementPortGraph
