import MlkPsim.SelectionSorter
import MlkPsim.NetworkChopCertificates

namespace MlkPsim.LK.SelectionSorterCertificates
open Network Network.SelectionSorter BalancedCountingCertificates
open NetworkChopCertificates (atoms substitution toLK_subst atoms_subst outputBound sizeBudget proofBudget)
variable {m : Nat}

def output (U : Wires m) (i : Fin m) := ((net m).run U i).toLK
def template (U : Wires m) (i j : Fin m) := implies (output U i) (output U j)
def support (i j : Fin m) := SparseFormulaSupport.variables (output (atoms m) i)++SparseFormulaSupport.variables (output (atoms m) j)
theorem template_atoms (i j : Fin m) : (template (atoms m) i j).AllAtoms (fun k => k∈support i j) :=
  ⟨TruthTable.allAtoms_mono _ (SparseFormulaSupport.support (output (atoms m) i))
      (fun _ h => List.mem_append_left _ h),
    TruthTable.allAtoms_mono _ (SparseFormulaSupport.support (output (atoms m) j))
      (fun _ h => List.mem_append_right _ h)⟩
theorem template_eval (U : Wires m) (i j : Fin m) (hij : i.val≤j.val) (v : Nat → Bool) :
    (template U i j).beval v=true := by
  have h := ordered m U v i j hij
  simp only [template,output,implies,Formula.beval,HalverSelections.toLK_beval]
  cases hi : ((net m).run U i).beval v
  · rfl
  · rw [h hi]
    rfl

def atomicProof (i j : Fin m) (hij : i.val≤j.val) : Proof [] [template (atoms m) i j] :=
  SparseTruthTable.prove (support i j) _ (template_atoms i j) (template_eval (atoms m) i j hij)
def atomicRule (i j : Fin m) (hij : i.val≤j.val) : Proof [output (atoms m) i] [output (atoms m) j] :=
  useImp _ _ (atomicProof i j hij)

theorem atomicRule_symbols (D : Nat) (hd : (net m).depth≤D) (i j : Fin m) (hij : i.val≤j.val) :
    (atomicRule i j hij).symbols≤proofBudget D := by
  have hb (a : Fin m) : (output (atoms m) a).size≤outputBound D := by
    have hs := (net m).sizeSucc_bound (atoms m) 2 (fun _ => Nat.le_refl _) a
    have hp := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 1≤2) hd)
    simp only [output,Form.toLK_size,outputBound,Nat.pow_succ]
    omega
  have hi := hb i
  have hj := hb j
  have hlen : (support i j).length≤2*outputBound D := by
    have h0 := SparseFormulaSupport.length_le_size (output (atoms m) i)
    have h1 := SparseFormulaSupport.length_le_size (output (atoms m) j)
    simp only [support,List.length_append]
    omega
  have hs : (template (atoms m) i j).size≤sizeBudget D := by
    simp only [template,implies,Formula.size,sizeBudget]
    omega
  have hp := SparseTruthTable.prove_symbols (support i j) _ (template_atoms i j)
    (template_eval (atoms m) i j hij) _ _ hlen hs
  have hu := useImp_symbols _ _ (atomicProof i j hij)
  change (atomicProof i j hij).symbols≤_ at hp
  dsimp only [sizeBudget] at hp
  change (atomicRule i j hij).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hu
  unfold proofBudget sizeBudget
  omega

theorem output_subst (U : Wires m) (i : Fin m) :
    (output (atoms m) i).subst (fun k => (substitution U k).toLK)=output U i := by
  rw [output,←toLK_subst,Net.run_subst,atoms_subst]
  rfl

def prove (U : Wires m) (i j : Fin m) (hij : i.val≤j.val) : Proof [output U i] [output U j] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,output_subst])
    (by simp only [List.map_cons,List.map_nil,output_subst])
    ((atomicRule i j hij).subst (fun k => (substitution U k).toLK))
theorem prove_symbols (B K : Nat) (hm : m≤B) (U : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size≤K)
    (i j : Fin m) (hij : i.val≤j.val) : (prove U i j hij).symbols≤K*proofBudget (B*B) := by
  simp only [prove,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro k
    simp only [substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK) _)
  apply Nat.mul_le_mul_left K
  exact atomicRule_symbols (B*B) (Nat.le_trans (net_depth m) (Nat.mul_le_mul hm hm)) i j hij
end MlkPsim.LK.SelectionSorterCertificates
