import MlkPsim.ClosedRecursiveExpansion

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace MlkPsim.LK.ClosedRecursiveExpansion
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open Expander.SeedCompletion
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff

def tensorBudget (i j K : Nat) (B C : Nat → Nat) :=
  TensorExpansionCertificates.budget i j (degreeExponent+1) (degreeExponent+1) 96 K
    (2*B (TensorMassAssembly.inputBound j K)) (2*C (2*K))
def poweredBudget (i j K : Nat) (B C : Nat → Nat) :=
  WalkPoweringAssembly.budget (i+j) tensorDegree parameter K
    (tensorBudget i j (WalkPoweringAssembly.subsetBound tensorDegree parameter K) B C)
def operationBudget (i j K : Nat) (B C : Nat → Nat) :=
  ReplacementExpansionCertificates.budget (i+j) cutoff degreeExponent 4 K
    (2*poweredBudget i j (TensorMassAssembly.inputBound cutoff K) B C)
    (2*((2*K)*ClosedSeedExpansionCertificates.fixedBudget))

theorem input_bound_positive (r L : Nat) (F : Family r) (hF : ∀i, (F i).size≤L) : 1≤L := by
  have h : 1≤(F ⟨0,Nat.two_pow_pos r⟩).size := by cases F ⟨0,Nat.two_pow_pos r⟩ <;> simp only [Formula.size] <;> omega
  exact Nat.le_trans h (hF _)
theorem tensorProof_symbols (i j K : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1)))
    (eg : ExpansionProofs i (degreeExponent+1) 96 g) (eh : ExpansionProofs j (degreeExponent+1) 96 h) (B C : Nat → Nat)
    (hB : ∀L, 1≤L → ∀F : Family i, (∀v, (F v).size≤L) → (eg F).symbols≤B L)
    (hC : ∀L, 1≤L → ∀F : Family j, (∀v, (F v).size≤L) → (eh F).symbols≤C L)
    (S : Family (i+j)) (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (tensorProof i j g h eg eh S).symbols≤tensorBudget i j K B C :=
  TensorExpansionCertificates.prove_symbols i j (degreeExponent+1) (degreeExponent+1) 96 96 K (by decide) (by decide)
    g h eg eh S B C hB hC hK hS
theorem poweredProof_symbols (i j K : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1)))
    (eg : ExpansionProofs i (degreeExponent+1) 96 g) (eh : ExpansionProofs j (degreeExponent+1) 96 h) (B C : Nat → Nat)
    (hB : ∀L, 1≤L → ∀F : Family i, (∀v, (F v).size≤L) → (eg F).symbols≤B L)
    (hC : ∀L, 1≤L → ∀F : Family j, (∀v, (F v).size≤L) → (eh F).symbols≤C L)
    (S : Family (i+j)) (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (poweredProof i j g h eg eh S).symbols≤poweredBudget i j K B C := by
  simp only [poweredProof,ExpansionDimensionCast.degreeProof_symbols]
  exact WalkPoweringAssembly.proveFromExpansion_symbols (i+j) tensorDegree parameter K (by decide) (tensor i j g h)
    (tensorProof i j g h eg eh) (fun L => tensorBudget i j L B C)
    (fun L F hF => tensorProof_symbols i j L g h eg eh B C hB hC F (input_bound_positive (i+j) L F hF) hF) S hK hS
theorem operationProof_symbols (i j K : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1)))
    (eg : ExpansionProofs i (degreeExponent+1) 96 g) (eh : ExpansionProofs j (degreeExponent+1) 96 h) (B C : Nat → Nat)
    (hB : ∀L, 1≤L → ∀F : Family i, (∀v, (F v).size≤L) → (eg F).symbols≤B L)
    (hC : ∀L, 1≤L → ∀F : Family j, (∀v, (F v).size≤L) → (eh F).symbols≤C L)
    (S : Family (i+j+cutoff)) (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (operationProof i j g h eg eh S).symbols≤operationBudget i j K B C := by
  apply ReplacementExpansionCertificates.prove_symbols (i+j) cutoff degreeExponent 4 4 K (by decide) (by decide)
    (ExpansionDimensionCast.degree powerDegree_eq (powered i j g h)) ClosedSeedExpansionCertificates.seedGraph
    (ExpansionDimensionCast.degreeProof powerDegree_eq (powered i j g h) 4 (poweredProof i j g h eg eh)) ClosedSeedExpansionCertificates.seedProof S
    (fun L => poweredBudget i j L B C) (fun L => L*ClosedSeedExpansionCertificates.fixedBudget)
  · intro L hL F hF
    rw [ExpansionDimensionCast.degreeProof_symbols]
    exact poweredProof_symbols i j L g h eg eh B C hB hC F hL hF
  · intro L hL F hF
    exact ClosedSeedExpansionCertificates.seedProof_symbols F L hL hF
  · exact hK
  · exact hS

def cost (r : Nat) : Nat → Nat :=
  if _hr : r≤cutoff then fun K => K*ClosedSeedExpansionCertificates.fixedBudget
  else fun K => operationBudget (left r) (right r) K (cost (left r)) (cost (right r))
termination_by r
decreasing_by
  · exact left_lt r (by omega)
  · exact right_lt r (by omega)
theorem cost_base (r K : Nat) (hr : r≤cutoff) : cost r K=K*ClosedSeedExpansionCertificates.fixedBudget := by
  rw [cost]; simp only [hr,↓reduceDIte]
theorem cost_step (r K : Nat) (hr : cutoff<r) : cost r K=operationBudget (left r) (right r) K (cost (left r)) (cost (right r)) := by
  rw [cost]; simp only [show ¬r≤cutoff by omega,↓reduceDIte]
theorem proofs_symbols : ∀r K (S : Family r), 1≤K → (∀v, (S v).size≤K) → (proofs r S).symbols≤cost r K := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro K S hK hS
    by_cases hr : r≤cutoff
    · rw [proofs,cost]
      simp only [hr,↓reduceDIte,DAG.castProof_symbols]
      exact ClosedSeedExpansionCertificates.baseProof_symbols r hr S K hK hS
    · rw [proofs,cost]
      simp only [hr,↓reduceDIte,DAG.castProof_symbols,ExpansionDimensionCast.vertexProof_symbols]
      exact operationProof_symbols (left r) (right r) K (graph (left r)) (graph (right r)) (proofs (left r)) (proofs (right r))
        (cost (left r)) (cost (right r))
        (fun L hL F hF => ih (left r) (left_lt r (by omega)) L F hL hF)
        (fun L hL F hF => ih (right r) (right_lt r (by omega)) L F hL hF)
        _ hK (ExpansionDimensionCast.pull_bounded (children r (by omega)) S K hS)
end MlkPsim.LK.ClosedRecursiveExpansion
