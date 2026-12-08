import MlkPsim.RankIntervalLeaf

namespace MlkPsim.LK.UnionCounterLeaf
open CarrySave BalancedCarrySave CountingEquality

def formula (A B : Formula) := GlobalSumConservation.leafEquation (.disj A B) (.conj A B) A B

def template := formula (.atom 0) (.atom 1)

theorem template_eval (v : Nat → Bool) : template.beval v=true := by
  apply (GlobalSumConservation.leafEquation_eval _ _ _ _ v).mpr
  cases h0 : v 0 <;> cases h1 : v 1 <;>
    simp only [Formula.beval,h0,h1,Bool.or_false,Bool.false_or,Bool.true_or,Bool.or_true,
      Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,BinaryAdder.bit] <;> decide

theorem template_atoms : template.AllAtoms (fun i => i<2) := by
  have h0 : (Formula.atom 0).AllAtoms (fun i => i<2) := by change 0<2; decide
  have h1 : (Formula.atom 1).AllAtoms (fun i => i<2) := by change 1<2; decide
  exact BalancedSumCertificates.sumEq_atoms _ 1 _ _ _ _
    (OccurrenceTailStepSyntax.base_atoms _ _ ⟨h0,h1⟩)
    (OccurrenceTailStepSyntax.base_atoms _ _ ⟨h0,h1⟩)
    (OccurrenceTailStepSyntax.base_atoms _ _ h0) (OccurrenceTailStepSyntax.base_atoms _ _ h1)

def formulaBudget := 3*GlobalSumConservation.leafSize
def proofBudget := truthBudget 2 formulaBudget

theorem template_size : template.size≤formulaBudget := by
  have hs := GlobalSumConservation.leafEquation_size (.disj (.atom 0) (.atom 1)) (.conj (.atom 0) (.atom 1)) (.atom 0) (.atom 1)
    3 (by decide) (Nat.le_refl _) (Nat.le_refl _) (by decide) (by decide)
  simpa only [template,formulaBudget,Nat.mul_comm] using hs

def templateProof := tautology template 2 template_atoms template_eval

theorem templateProof_symbols : templateProof.symbols≤proofBudget :=
  tautology_symbols _ _ _ template_atoms template_eval template_size

def substitution (A B : Formula) (i : Nat) := if i=0 then A else if i=1 then B else .bot

def prove (A B : Formula) : Proof [] [formula A B] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,template,formula,GlobalSumConservation.leafEquation_subst,
    Formula.subst,substitution,show (1:Nat)≠0 by decide,↓reduceIte]) (templateProof.subst (substitution A B))

theorem prove_symbols (A B : Formula) (K : Nat) (hK : 1≤K) (hA : A.size≤K) (hB : B.size≤K) :
    (prove A B).symbols≤K*proofBudget := by
  simp only [prove,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i
    unfold substitution
    split
    · exact hA
    · split
      · exact hB
      · exact hK) _)
  exact Nat.mul_le_mul_left K templateProof_symbols
end MlkPsim.LK.UnionCounterLeaf
