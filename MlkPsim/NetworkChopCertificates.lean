import MlkPsim.NetworkChop
import MlkPsim.SparseFormulaSupport
import MlkPsim.HalverSelections

namespace MlkPsim.LK.NetworkChopCertificates
open Network Network.Chop CountingEquality BalancedCountingCertificates
variable {m n : Nat}

def atoms (m : Nat) : Wires m := fun i => .atom i.val
def before (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) :=
  (q.run (fill e c U) ((network q e c).1.forward i)).toLK
def after (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) :=
  ((network q e c).2.run U i).toLK
def template (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) (reverse : Bool) :=
  if reverse then implies (after q e c U i) (before q e c U i) else implies (before q e c U i) (after q e c U i)
def support (q : Net n) (e : WireInclusion m n) (c : Bool) (i : Fin m) :=
  SparseFormulaSupport.variables (before q e c (atoms m) i)++SparseFormulaSupport.variables (after q e c (atoms m) i)
theorem equal_eval (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) (v) :
    (before q e c U i).beval v=(after q e c U i).beval v := by
  simp only [before,after,HalverSelections.toLK_beval]
  exact network_forward_eval q e c U v i
theorem template_eval (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) (reverse : Bool) (v) :
    (template q e c U i reverse).beval v=true := by
  have h := equal_eval q e c U i v
  cases reverse <;> simp only [template,Bool.false_eq_true,↓reduceIte,implies,Formula.beval,h] <;>
    cases (after q e c U i).beval v <;> rfl
theorem template_atoms (q : Net n) (e : WireInclusion m n) (c : Bool) (i : Fin m) (reverse : Bool) :
    (template q e c (atoms m) i reverse).AllAtoms (fun j => j∈support q e c i) := by
  have h0 := TruthTable.allAtoms_mono _ (SparseFormulaSupport.support (before q e c (atoms m) i))
    (fun _ h => List.mem_append_left (SparseFormulaSupport.variables (after q e c (atoms m) i)) h)
  have h1 := TruthTable.allAtoms_mono _ (SparseFormulaSupport.support (after q e c (atoms m) i))
    (fun _ h => List.mem_append_right (SparseFormulaSupport.variables (before q e c (atoms m) i)) h)
  cases reverse
  · exact ⟨h0,h1⟩
  · exact ⟨h1,h0⟩

def outputBound (D : Nat) := 2^(D+1)
def sizeBudget (D : Nat) := 2*outputBound D+2
def proofBudget (D : Nat) := truthBudget (2*outputBound D) (sizeBudget D)+12*sizeBudget D
theorem atom_outputs_size (D : Nat) (q : Net n) (hd : q.depth≤D) (e : WireInclusion m n) (c : Bool) (i : Fin m) :
    (before q e c (atoms m) i).size≤outputBound D ∧ (after q e c (atoms m) i).size≤outputBound D := by
  have hF (j : Fin n) : (fill e c (atoms m) j).size+1≤2 := by
    unfold fill
    split
    · exact Nat.le_refl _
    · cases c <;> exact Nat.le_refl _
  have h0 := q.sizeSucc_bound (fill e c (atoms m)) 2 hF ((network q e c).1.forward i)
  have h1 := (network q e c).2.sizeSucc_bound (atoms m) 2 (fun _ => Nat.le_refl _) i
  have hq := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 1≤2) hd)
  have hch := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_trans (network_depth q e c) hd))
  simp only [before,after,Form.toLK_size,outputBound,Nat.pow_succ]
  omega

def atomicProof (q : Net n) (e : WireInclusion m n) (c : Bool) (i : Fin m) (reverse : Bool) :
    Proof [] [template q e c (atoms m) i reverse] :=
  SparseTruthTable.prove (support q e c i) _ (template_atoms q e c i reverse) (template_eval q e c (atoms m) i reverse)
def atomicRule (q : Net n) (e : WireInclusion m n) (c : Bool) (i : Fin m) (reverse : Bool) :
    Proof [if reverse then after q e c (atoms m) i else before q e c (atoms m) i]
      [if reverse then before q e c (atoms m) i else after q e c (atoms m) i] :=
  match reverse with
  | false => useImp _ _ (atomicProof q e c i false)
  | true => useImp _ _ (atomicProof q e c i true)
theorem atomicRule_symbols (D : Nat) (q : Net n) (hd : q.depth≤D) (e : WireInclusion m n) (c : Bool) (i : Fin m) (reverse : Bool) :
    (atomicRule q e c i reverse).symbols≤proofBudget D := by
  obtain ⟨h0,h1⟩ := atom_outputs_size D q hd e c i
  have hlen : (support q e c i).length≤2*outputBound D := by
    have ha := SparseFormulaSupport.length_le_size (before q e c (atoms m) i)
    have hb := SparseFormulaSupport.length_le_size (after q e c (atoms m) i)
    simp only [support,List.length_append]
    omega
  have hsize (reverse : Bool) : (template q e c (atoms m) i reverse).size≤sizeBudget D := by
    cases reverse <;> simp only [template,Bool.false_eq_true,↓reduceIte,implies,Formula.size]
    all_goals unfold sizeBudget; omega
  have hp := SparseTruthTable.prove_symbols (support q e c i) _ (template_atoms q e c i reverse)
    (template_eval q e c (atoms m) i reverse) _ _ hlen (hsize reverse)
  change (atomicProof q e c i reverse).symbols≤_ at hp
  dsimp only [sizeBudget] at hp
  cases reverse
  · have h := useImp_symbols _ _ (atomicProof q e c i false)
    change (atomicRule q e c i false).symbols≤_ at h
    unfold proofBudget sizeBudget
    omega
  · have h := useImp_symbols _ _ (atomicProof q e c i true)
    change (atomicRule q e c i true).symbols≤_ at h
    unfold proofBudget sizeBudget
    omega

def substitution (U : Wires m) (j : Nat) : Form := if hj : j<m then U ⟨j,hj⟩ else .bot
theorem toLK_subst (A : Form) (σ : Nat → Form) : (A.subst σ).toLK=A.toLK.subst (fun j => (σ j).toLK) := by
  induction A <;> simp_all [Form.subst,Form.toLK,Formula.subst]
theorem atoms_subst (U : Wires m) : (fun i => (atoms m i).subst (substitution U))=U := by
  funext i
  simp only [atoms,Form.subst,substitution,i.isLt,↓reduceDIte]
theorem fill_subst (e : WireInclusion m n) (c : Bool) (U : Wires m) :
    (fun j => (fill e c (atoms m) j).subst (substitution U))=fill e c U := by
  funext j
  unfold fill
  split
  · simp only [congrFun (atoms_subst U)]
  · cases c <;> rfl

theorem before_subst (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) :
    (before q e c (atoms m) i).subst (fun j => (substitution U j).toLK)=before q e c U i := by
  rw [before,←toLK_subst,Net.run_subst,fill_subst]
  rfl
theorem after_subst (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) :
    (after q e c (atoms m) i).subst (fun j => (substitution U j).toLK)=after q e c U i := by
  rw [after,←toLK_subst,Net.run_subst,atoms_subst]
  rfl

def prove (q : Net n) (e : WireInclusion m n) (c : Bool) (U : Wires m) (i : Fin m) (reverse : Bool) :
    Proof [if reverse then after q e c U i else before q e c U i]
      [if reverse then before q e c U i else after q e c U i] :=
  DAG.castProof (by cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,before_subst,after_subst])
    (by cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,before_subst,after_subst])
    ((atomicRule q e c i reverse).subst (fun j => (substitution U j).toLK))
theorem prove_symbols (D K : Nat) (q : Net n) (hd : q.depth≤D) (e : WireInclusion m n) (c : Bool) (U : Wires m)
    (i : Fin m) (reverse : Bool) (hK : 1≤K) (hU : ∀i,(U i).size≤K) :
    (prove q e c U i reverse).symbols≤K*proofBudget D := by
  simp only [prove,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro j
    simp only [substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK) _)
  exact Nat.mul_le_mul_left K (atomicRule_symbols D q hd e c i reverse)
end MlkPsim.LK.NetworkChopCertificates
