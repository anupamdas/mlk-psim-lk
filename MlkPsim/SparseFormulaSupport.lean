import MlkPsim.SparseTruthTable

namespace MlkPsim.LK.SparseFormulaSupport

def variables : Formula → List Nat
  | .atom i => [i]
  | .bot | .top => []
  | .neg A => variables A
  | .conj A B | .disj A B => variables A++variables B

theorem support (F : Formula) : F.AllAtoms (fun i => i∈variables F) := by
  induction F with
  | atom i => simp [Formula.AllAtoms,variables]
  | bot | top => trivial
  | neg A ih => exact ih
  | conj A B ihA ihB | disj A B ihA ihB =>
    exact ⟨TruthTable.allAtoms_mono A ihA (fun _ h => List.mem_append_left _ h),
      TruthTable.allAtoms_mono B ihB (fun _ h => List.mem_append_right _ h)⟩
theorem length_le_size (F : Formula) : (variables F).length≤F.size := by
  induction F <;> simp_all [variables,Formula.size,List.length_append] <;> omega

end MlkPsim.LK.SparseFormulaSupport
