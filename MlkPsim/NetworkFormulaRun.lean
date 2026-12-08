import MlkPsim.NetworkChopCertificates

namespace MlkPsim.Network
abbrev FormulaWires (m : Nat) := Fin m → LK.Formula

def Layer.runFormula {m : Nat} (l : Layer m) (U : FormulaWires m) (i : Fin m) : LK.Formula :=
  if l.partner i=i then U i else if l.high i then .disj (U i) (U (l.partner i)) else .conj (U (l.partner i)) (U i)
def Net.runFormula {m : Nat} : Net m → FormulaWires m → FormulaWires m
  | .nil,U => U
  | .layer l H,U => H.runFormula (l.runFormula U)
  | .perm p H,U => H.runFormula (fun i => U (p.toFun i))

theorem Layer.toLK_run {m : Nat} (l : Layer m) (U : Wires m) :
    (fun i => (l.run U i).toLK)=l.runFormula (fun i => (U i).toLK) := by
  funext i
  unfold Layer.run Layer.runFormula
  split
  · rfl
  · split <;> rfl
theorem Net.toLK_run {m : Nat} (H : Net m) (U : Wires m) :
    (fun i => (H.run U i).toLK)=H.runFormula (fun i => (U i).toLK) := by
  induction H generalizing U with
  | nil => rfl
  | layer l H ih => rw [Net.run,ih,Layer.toLK_run]; rfl
  | perm p H ih => rw [Net.run,ih]; rfl

theorem Layer.runFormula_subst {m : Nat} (l : Layer m) (U : FormulaWires m) (σ : Nat → LK.Formula) :
    (fun i => (l.runFormula U i).subst σ)=l.runFormula (fun i => (U i).subst σ) := by
  funext i
  unfold Layer.runFormula
  split
  · rfl
  · split <;> rfl
theorem Net.runFormula_subst {m : Nat} (H : Net m) (U : FormulaWires m) (σ : Nat → LK.Formula) :
    (fun i => (H.runFormula U i).subst σ)=H.runFormula (fun i => (U i).subst σ) := by
  induction H generalizing U with
  | nil => rfl
  | layer l H ih => rw [Net.runFormula,ih,Layer.runFormula_subst]; rfl
  | perm p H ih => rw [Net.runFormula,ih]; rfl

def formulaSubstitution {m : Nat} (U : FormulaWires m) (k : Nat) : LK.Formula :=
  if hk : k<m then U ⟨k,hk⟩ else .bot

theorem Net.atomic_runFormula_subst {m : Nat} (H : Net m) (U : FormulaWires m) (i : Fin m) :
    ((H.run (LK.NetworkChopCertificates.atoms m) i).toLK).subst (formulaSubstitution U)=H.runFormula U i := by
  have h := congrFun (Net.runFormula_subst H (fun i : Fin m => LK.Formula.atom i.val) (formulaSubstitution U)) i
  have ha : (fun i : Fin m => (LK.Formula.atom i.val).subst (formulaSubstitution U))=U := by
    funext j
    simp only [LK.Formula.subst,formulaSubstitution,j.isLt,↓reduceDIte]
  rw [ha] at h
  have ht := congrFun (Net.toLK_run H (LK.NetworkChopCertificates.atoms m)) i
  change (H.run (LK.NetworkChopCertificates.atoms m) i).toLK=H.runFormula (fun j => LK.Formula.atom j.val) i at ht
  rw [ht]
  exact h

theorem Layer.runFormula_sizeSucc_bound {m : Nat} (l : Layer m) (U : FormulaWires m) (K : Nat)
    (hU : ∀i,(U i).size+1≤K) (i : Fin m) : (l.runFormula U i).size+1≤2*K := by
  have hi := hU i
  have hp := hU (l.partner i)
  unfold runFormula
  split
  · omega
  · split <;> simp only [LK.Formula.size] <;> omega
theorem Net.runFormula_sizeSucc_bound {m : Nat} (H : Net m) (U : FormulaWires m) (K : Nat)
    (hU : ∀i,(U i).size+1≤K) (i : Fin m) : (H.runFormula U i).size+1≤2^H.depth*K := by
  induction H generalizing U K with
  | nil => simpa only [Net.runFormula,Net.depth,Nat.pow_zero,Nat.one_mul] using hU i
  | layer l H ih =>
    have h := ih (l.runFormula U) (2*K) (l.runFormula_sizeSucc_bound U K hU)
    simpa only [Net.runFormula,Net.depth,Nat.pow_succ,Nat.mul_assoc] using h
  | perm p H ih =>
    have h := ih (fun j => U (p.toFun j)) K (fun j => hU (p.toFun j))
    exact Nat.le_trans h (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_succ H.depth)))
end MlkPsim.Network
