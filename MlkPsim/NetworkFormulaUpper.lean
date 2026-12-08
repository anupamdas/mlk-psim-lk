import MlkPsim.NetworkFormulaRun
import MlkPsim.ClosedSeparator
import MlkPsim.FinitePartitionSyntax

namespace MlkPsim.LK.NetworkFormulaUpper
open Network BalancedUpperCertificates
variable {m : Nat}

def labels (c : Bool) (F : FormulaWires m) (i : Fin m) : Formula := if c then .neg (F i) else F i
def upper (c : Bool) (r k : Nat) (F : FormulaWires m) :=
  pairUpper (1+2*r) k (FinitePaddedCounting.counter r (labels c F))
def maskedUpper (c : Bool) (r k : Nat) (mask : Fin m → Bool) (F : FormulaWires m) :=
  pairUpper (1+2*r) k (FinitePaddedCounting.counter r (FiniteMaskPartition.selected mask (labels c F)))

theorem labels_subst (c : Bool) (F : FormulaWires m) (σ : Nat → Formula) :
    (fun i => (labels c F i).subst σ)=labels c (fun i => (F i).subst σ) := by
  funext i
  cases c <;> rfl
theorem upper_subst (c : Bool) (r k : Nat) (F : FormulaWires m) (σ : Nat → Formula) :
    (upper c r k F).subst σ=upper c r k (fun i => (F i).subst σ) := by
  rw [upper,pairUpper_subst,FinitePartitionSyntax.finite_counter_subst,labels_subst]
  rfl
theorem selected_subst (mask : Fin m → Bool) (F : FormulaWires m) (σ : Nat → Formula) :
    (fun i => (FiniteMaskPartition.selected mask F i).subst σ)=FiniteMaskPartition.selected mask (fun i => (F i).subst σ) := by
  funext i
  unfold FiniteMaskPartition.selected
  split <;> rfl
theorem maskedUpper_subst (c : Bool) (r k : Nat) (mask : Fin m → Bool) (F : FormulaWires m) (σ : Nat → Formula) :
    (maskedUpper c r k mask F).subst σ=maskedUpper c r k mask (fun i => (F i).subst σ) := by
  rw [maskedUpper,pairUpper_subst,FinitePartitionSyntax.finite_counter_subst,selected_subst,labels_subst]
  rfl

theorem positive_upper (c : Bool) (r k : Nat) (U : Wires m) :
    FiniteNetworkUpper.upper c r k U=upper c r k (fun i => (U i).toLK) := rfl
theorem positive_maskedUpper (c : Bool) (r k : Nat) (mask : Fin m → Bool) (U : Wires m) :
    EmbeddedMaskCounting.upper r k mask c U=maskedUpper c r k mask (fun i => (U i).toLK) := rfl

theorem atomic_upper_subst (c : Bool) (r k : Nat) (F : FormulaWires m) :
    (FiniteNetworkUpper.upper c r k (NetworkChopCertificates.atoms m)).subst (formulaSubstitution F)=upper c r k F := by
  rw [positive_upper,upper_subst]
  congr 1
  funext i
  simp only [NetworkChopCertificates.atoms,Form.toLK,Formula.subst,formulaSubstitution,i.isLt,↓reduceDIte]
theorem atomic_output_subst (c : Bool) (r k : Nat) (mask : Fin m → Bool) (H : Net m) (F : FormulaWires m) :
    (EmbeddedMaskCounting.upper r k mask c (H.run (NetworkChopCertificates.atoms m))).subst (formulaSubstitution F)=
      maskedUpper c r k mask (H.runFormula F) := by
  rw [positive_maskedUpper,maskedUpper_subst]
  congr 1
  funext i
  exact H.atomic_runFormula_subst F i

theorem upper_eval (c : Bool) (r k : Nat) (hm : m≤2^r) (F : FormulaWires m) (v : Nat → Bool) :
    (upper c r k F).beval v=true ↔ Network.Counting.count (fun i => if c then !((F i).beval v) else (F i).beval v)≤k := by
  rw [upper,pairUpper_eval _ _ _ v (FinitePaddedCounting.counter_width _ _),FinitePaddedCounting.counter_value r hm]
  have he (i : Fin m) : (labels c F i).beval v=if c then !((F i).beval v) else (F i).beval v := by cases c <;> rfl
  simp only [he]
theorem maskedUpper_eval (c : Bool) (r k : Nat) (hm : m≤2^r) (mask : Fin m → Bool) (F : FormulaWires m) (v : Nat → Bool) :
    (maskedUpper c r k mask F).beval v=true ↔
      Network.Counting.count (fun i => if mask i then (if c then !((F i).beval v) else (F i).beval v) else false)≤k := by
  rw [maskedUpper,pairUpper_eval _ _ _ v (FinitePaddedCounting.counter_width _ _),FinitePaddedCounting.counter_value r hm]
  have he (i : Fin m) : (FiniteMaskPartition.selected mask (labels c F) i).beval v=
      if mask i then (if c then !((F i).beval v) else (F i).beval v) else false := by
    cases hi : mask i <;> cases c <;> simp only [FiniteMaskPartition.selected,labels,hi,Bool.false_eq_true,↓reduceIte,Formula.beval]
  simp only [he]
end MlkPsim.LK.NetworkFormulaUpper
