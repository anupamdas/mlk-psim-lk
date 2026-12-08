import MlkPsim.ClosedRecursiveExpansionBounds

/-! Extend one atomic-cut certificate to arbitrary formula-valued cuts with
linear substitution cost. This keeps input-formula growth out of recursion. -/
namespace MlkPsim.LK.AtomicExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
def atoms (r : Nat) : Family r := fun i => .atom i.val
def substitution (r : Nat) (S : Family r) (i : Nat) : Formula := if hi : i<2^r then S ⟨i,hi⟩ else .bot
theorem atoms_subst (r : Nat) (S : Family r) : (fun i => (atoms r i).subst (substitution r S))=S := by
  funext i; simp [atoms,Formula.subst,substitution,i.isLt]
def instantiate (r s a : Nat) (g : RotationGraph (2^r) (2^s))
    (p : Proof [] [EdgeExpansionEncoding.formula r s g a (atoms r)]) (S : Family r) :
    Proof [] [EdgeExpansionEncoding.formula r s g a S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,EdgeExpansionEncoding.formula_subst,atoms_subst]) (p.subst (substitution r S))
theorem instantiate_symbols (r s a K : Nat) (g : RotationGraph (2^r) (2^s))
    (p : Proof [] [EdgeExpansionEncoding.formula r s g a (atoms r)]) (S : Family r)
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) : (instantiate r s a g p S).symbols≤K*p.symbols := by
  simp only [instantiate,DAG.castProof_symbols]
  exact Proof.subst_symbols_le (substitution r S) K hK (by
    intro i; unfold substitution; split; exact hS _; exact hK) p
end MlkPsim.LK.AtomicExpansionCertificates

namespace MlkPsim.LK.ClosedRecursiveExpansion
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open Expander.SeedCompletion
open AtomicExpansionCertificates (atoms instantiate)
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff
set_option maxRecDepth 4096

def atomicProofs (r : Nat) : Proof [] [EdgeExpansionEncoding.formula r (degreeExponent+1) (graph r) 96 (atoms r)] :=
  if hr : r≤cutoff then DAG.castProof rfl (by rw [graph_base r hr]) (ClosedSeedExpansionCertificates.baseProof r hr (atoms r))
  else DAG.castProof rfl (by rw [graph_step r (by omega)])
    (ExpansionDimensionCast.vertexProof (children r (by omega)) _ 96
      (operationProof (left r) (right r) (graph (left r)) (graph (right r))
        (instantiate (left r) (degreeExponent+1) 96 (graph (left r)) (atomicProofs (left r)))
        (instantiate (right r) (degreeExponent+1) 96 (graph (right r)) (atomicProofs (right r)))) (atoms r))
termination_by r
decreasing_by
  · exact left_lt r (by omega)
  · exact right_lt r (by omega)
def linearProofs (r : Nat) : ExpansionProofs r (degreeExponent+1) 96 (graph r) :=
  instantiate r (degreeExponent+1) 96 (graph r) (atomicProofs r)
def atomicCost (r : Nat) : Nat :=
  if _hr : r≤cutoff then ClosedSeedExpansionCertificates.fixedBudget
  else operationBudget (left r) (right r) 1 (fun K => K*atomicCost (left r)) (fun K => K*atomicCost (right r))
termination_by r
decreasing_by
  · exact left_lt r (by omega)
  · exact right_lt r (by omega)
theorem atomicCost_step (r : Nat) (hr : cutoff<r) : atomicCost r=
    operationBudget (left r) (right r) 1 (fun K => K*atomicCost (left r)) (fun K => K*atomicCost (right r)) := by
  rw [atomicCost]; simp only [show ¬r≤cutoff by omega,↓reduceDIte]
theorem atomicProofs_symbols (r : Nat) : (atomicProofs r).symbols≤atomicCost r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hr : r≤cutoff
    · rw [atomicProofs,atomicCost]
      simp only [hr,↓reduceDIte,DAG.castProof_symbols]
      simpa only [Nat.one_mul] using ClosedSeedExpansionCertificates.baseProof_symbols r hr (atoms r) 1 (by decide) (fun _ => Nat.le_refl _)
    · rw [atomicProofs,atomicCost]
      simp only [hr,↓reduceDIte,DAG.castProof_symbols,ExpansionDimensionCast.vertexProof_symbols]
      apply operationProof_symbols (left r) (right r) 1 (graph (left r)) (graph (right r))
        (instantiate (left r) (degreeExponent+1) 96 (graph (left r)) (atomicProofs (left r)))
        (instantiate (right r) (degreeExponent+1) 96 (graph (right r)) (atomicProofs (right r)))
        (fun K => K*atomicCost (left r)) (fun K => K*atomicCost (right r))
      · intro K hK S hS
        exact Nat.le_trans (AtomicExpansionCertificates.instantiate_symbols _ _ _ K _ _ S hK hS)
          (Nat.mul_le_mul_left K (ih (left r) (left_lt r (by omega))))
      · intro K hK S hS
        exact Nat.le_trans (AtomicExpansionCertificates.instantiate_symbols _ _ _ K _ _ S hK hS)
          (Nat.mul_le_mul_left K (ih (right r) (right_lt r (by omega))))
      · decide
      · intro i; exact Nat.le_refl _
theorem linearProofs_symbols (r K : Nat) (S : Family r) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (linearProofs r S).symbols≤K*atomicCost r :=
  Nat.le_trans (AtomicExpansionCertificates.instantiate_symbols _ _ _ K _ _ S hK hS) (Nat.mul_le_mul_left K (atomicProofs_symbols r))
end MlkPsim.LK.ClosedRecursiveExpansion
