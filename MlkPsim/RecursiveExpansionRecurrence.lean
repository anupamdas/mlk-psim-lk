import MlkPsim.AtomicExpansionCertificates

set_option maxRecDepth 4096
namespace MlkPsim.LK.ClosedRecursiveExpansion
open Expander.SeedCompletion
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff
  WalkPoweringAssembly.inputCoefficient WalkPoweringAssembly.budget TensorExpansionCertificates.budget
  ReplacementExpansionCertificates.budget tensorBudget poweredBudget

theorem tensorBudget_linear (i j K P Q : Nat) : tensorBudget i j K (fun L => L*P) (fun L => L*Q)=
    (11858*TensorMassAssembly.inputBound j K)*P+(9604*2^i*K)*Q+tensorBudget i j K (fun _ => 0) (fun _ => 0) := by
  unfold tensorBudget
  rw [TensorExpansionCertificates.budget_split]
  simp only [Nat.mul_zero]
  rw [show (11858:Nat)=5929*2 by decide,show (9604:Nat)=2401*2*2 by decide]
  ac_rfl
theorem poweredBudget_linear (i j K P Q : Nat) : poweredBudget i j K (fun L => L*P) (fun L => L*Q)=
    (WalkPoweringAssembly.inputCoefficient tensorDegree parameter*(11858*TensorMassAssembly.inputBound j (WalkPoweringAssembly.subsetBound tensorDegree parameter K)))*P+
    (WalkPoweringAssembly.inputCoefficient tensorDegree parameter*(9604*2^i*WalkPoweringAssembly.subsetBound tensorDegree parameter K))*Q+
    poweredBudget i j K (fun _ => 0) (fun _ => 0) := by
  unfold poweredBudget
  conv => lhs; rw [WalkPoweringAssembly.budget_split,tensorBudget_linear]
  conv => rhs; rw [WalkPoweringAssembly.budget_split]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
def substitutionInput (K : Nat) := WalkPoweringAssembly.subsetBound tensorDegree parameter (TensorMassAssembly.inputBound cutoff K)
attribute [local irreducible] substitutionInput

def leftCoefficient (j K : Nat) :=
  8712*WalkPoweringAssembly.inputCoefficient tensorDegree parameter*11858*TensorMassAssembly.inputBound j (substitutionInput K)
def rightCoefficient (i K : Nat) :=
  8712*WalkPoweringAssembly.inputCoefficient tensorDegree parameter*9604*2^i*substitutionInput K
theorem operationBudget_linear (i j K P Q : Nat) : operationBudget i j K (fun L => L*P) (fun L => L*Q)=
    leftCoefficient j K*P+rightCoefficient i K*Q+operationBudget i j K (fun _ => 0) (fun _ => 0) := by
  unfold operationBudget
  conv => lhs; rw [ReplacementExpansionCertificates.budget_split,poweredBudget_linear]
  conv => rhs; rw [ReplacementExpansionCertificates.budget_split]
  unfold leftCoefficient rightCoefficient substitutionInput
  rw [show (8712:Nat)=4356*2 by decide]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
theorem leftCoefficient_polynomial (j K : Nat) : leftCoefficient j K=
    (8712*WalkPoweringAssembly.inputCoefficient tensorDegree parameter*11858*2^17*substitutionInput K)*(2^j)^21 := by
  unfold leftCoefficient TensorMassAssembly.inputBound TensorMassAssembly.majorityBound
  rw [show (2^17:Nat)=2*2^16 by decide]
  ac_rfl
theorem rightCoefficient_polynomial (i K : Nat) : rightCoefficient i K=
    (8712*WalkPoweringAssembly.inputCoefficient tensorDegree parameter*9604*substitutionInput K)*2^i := by
  unfold rightCoefficient; ac_rfl
theorem atomicCost_recurrence (r : Nat) (hr : cutoff<r) : atomicCost r=
    leftCoefficient (right r) 1*atomicCost (left r)+rightCoefficient (left r) 1*atomicCost (right r)+
      operationBudget (left r) (right r) 1 (fun _ => 0) (fun _ => 0) := by
  rw [atomicCost_step r hr,operationBudget_linear]
theorem children_halves (r : Nat) : left r≤r/2 ∧ right r≤r/2 := by
  have hpos := cutoff_pos
  simp only [left,right,Expander.RotationGraph.uniformLeft,Expander.RotationGraph.uniformRight]
  omega
end MlkPsim.LK.ClosedRecursiveExpansion
