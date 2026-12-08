import MlkPsim.SparseFormulaSupport

namespace MlkPsim.LK.SmallImplicationCertificates
open CountingEquality BalancedCountingCertificates

def support (A B : Formula) := SparseFormulaSupport.variables A++SparseFormulaSupport.variables B
theorem atoms (A B : Formula) : (implies A B).AllAtoms (fun i => i∈support A B) :=
  ⟨TruthTable.allAtoms_mono A (SparseFormulaSupport.support A) (fun _ h => List.mem_append_left _ h),
    TruthTable.allAtoms_mono B (SparseFormulaSupport.support B) (fun _ h => List.mem_append_right _ h)⟩
theorem valid (A B : Formula) (h : ∀v,A.beval v=true → B.beval v=true) (v) : (implies A B).beval v=true := by
  cases ha : A.beval v <;> cases hb : B.beval v <;> simp_all [implies,Formula.beval]
def prove (A B : Formula) (h : ∀v,A.beval v=true → B.beval v=true) : Proof [] [implies A B] :=
  SparseTruthTable.prove (support A B) _ (atoms A B) (valid A B h)
def proofBudget (S : Nat) := truthBudget (2*S) (2*S+2)
theorem prove_symbols (S : Nat) (A B : Formula) (h : ∀v,A.beval v=true → B.beval v=true)
    (hA : A.size≤S) (hB : B.size≤S) : (prove A B h).symbols≤proofBudget S := by
  apply SparseTruthTable.prove_symbols (support A B) _ (atoms A B) (valid A B h)
  · have ha := SparseFormulaSupport.length_le_size A
    have hb := SparseFormulaSupport.length_le_size B
    simp only [support,List.length_append]
    omega
  · simp only [implies,Formula.size]
    omega
end MlkPsim.LK.SmallImplicationCertificates
