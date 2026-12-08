import MlkPsim.RecursiveExpansionRecurrence
import MlkPsim.DyadicGrowthAutomation
import MlkPsim.BalancedTwoChildBound

/-! Closed, uniform polynomial ordinary-LK expansion certificates. Only proof
size is bounded; no construction-time claim is made. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
namespace MlkPsim.LK.ClosedRecursiveExpansion
open Expander.SeedCompletion
open DyadicGrowth
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff

theorem structural_budget_growth :
    Bound (fun i j => operationBudget i j 1 (fun _ => 0) (fun _ => 0)) := by dyadic_growth
theorem recurrence_budget_growth : Bound (fun i j =>
    leftCoefficient j 1+rightCoefficient i 1+operationBudget i j 1 (fun _ => 0) (fun _ => 0)) := by
  exact add (add (by dyadic_growth) (by dyadic_growth)) structural_budget_growth

theorem atomicCost_polynomial : ∃C d : Nat, 1≤C ∧ ∀r, atomicCost r≤C*(2^r)^d := by
  obtain ⟨C,e,_hC,h⟩ := polynomial recurrence_budget_growth
  apply Bootstrap.polynomial_of_balanced_two_child_recurrence atomicCost left right cutoff C e
    cutoff_pos (fun r _ => (children_halves r).1) (fun r _ => (children_halves r).2)
  intro r hr
  have hc := children r hr
  have hwidth : 2^(left r+right r)≤2^r := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum := Nat.le_trans (h (left r) (right r))
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hwidth e))
  have hL : leftCoefficient (right r) 1≤C*(2^r)^e := by omega
  have hR : rightCoefficient (left r) 1≤C*(2^r)^e := by omega
  have hD : operationBudget (left r) (right r) 1 (fun _ => 0) (fun _ => 0)≤C*(2^r)^e := by omega
  rw [atomicCost_recurrence r hr]
  have hb := Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right (atomicCost (left r)) hL)
    (Nat.mul_le_mul_right (atomicCost (right r)) hR)) hD
  simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using hb

theorem linearProofs_polynomial : ∃C d : Nat, 1≤C ∧
    ∀r K (S : PermutationCounting.Family r), 1≤K → (∀i, (S i).size≤K) →
      (linearProofs r S).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := atomicCost_polynomial
  refine ⟨C,d,hC,?_⟩; intro r K S hK hS
  have hh := Nat.le_trans (linearProofs_symbols r K S hK hS) (Nat.mul_le_mul_left K (h r))
  simpa only [Nat.mul_comm K] using hh

end MlkPsim.LK.ClosedRecursiveExpansion
