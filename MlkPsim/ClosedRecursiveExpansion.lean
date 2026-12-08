import MlkPsim.ExpansionDimensionCast
import MlkPsim.ClosedSeedExpansionCertificates
import MlkPsim.WalkPoweringCertificates

/-! A closed recursive family of actual ordinary-LK expansion proofs.
This module composes the bounded transformers; it does not yet prove a
uniform polynomial bound for their full recursive proof sizes. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace MlkPsim.LK.ClosedRecursiveExpansion
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open Expander.RotationGraph Expander.SeedCompletion
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff

def parameter : Nat := 12*96*96
def tensorDegree : Nat := ((degreeExponent+1)+1)+((degreeExponent+1)+1)
def powerDegree : Nat := (tensorDegree+1)*(PoweringAssemblySyntax.steps parameter+PoweringAssemblySyntax.steps parameter)
theorem powerDegree_eq : powerDegree=cutoff := by
  have hT : tensorDegree+1=5+2*degreeExponent := by unfold tensorDegree; omega
  have hS : PoweringAssemblySyntax.steps parameter+PoweringAssemblySyntax.steps parameter=32*parameter^2 := by
    unfold PoweringAssemblySyntax.steps
    omega
  have hP : powerExponent=32*parameter^2 := by rw [powerExponent_eq]; rfl
  rw [powerDegree,hT,hS,cutoff_eq]
  unfold uniformShift
  rw [hP]
  ac_rfl
theorem cutoff_pos : 0<cutoff := by
  rw [cutoff_eq,powerExponent_eq]
  exact uniformShift_pos degreeExponent (uniformPower 4) (uniformPower_pos 4 (by decide))
def left (r : Nat) := uniformLeft cutoff r
def right (r : Nat) := uniformRight cutoff r
theorem left_lt (r : Nat) (hr : cutoff<r) : left r<r := uniformLeft_lt cutoff r cutoff_pos hr
theorem right_lt (r : Nat) (hr : cutoff<r) : right r<r := uniformRight_lt cutoff r cutoff_pos hr
theorem children (r : Nat) (hr : cutoff<r) : left r+right r+cutoff=r := uniform_children_sum cutoff r (Nat.le_of_lt hr)

def tensor (i j : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1))) :=
  DyadicTensorGraph.lazyGraph i j (degreeExponent+1) (degreeExponent+1) g h
def rawPowered (i j : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1))) :=
  WalkPoweringAssembly.graph (i+j) tensorDegree parameter (tensor i j g h)
def powered (i j : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1))) :
    RotationGraph (2^(i+j)) (2^powerDegree) :=
  ExpansionDimensionCast.degree (show (tensorDegree+1)*(PoweringAssemblySyntax.steps parameter+PoweringAssemblySyntax.steps parameter)=powerDegree from rfl) (rawPowered i j g h)
def operation (i j : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1))) :
    RotationGraph (2^(i+j+cutoff)) (2^(degreeExponent+1)) :=
  DyadicReplacementGraph.graph (i+j) cutoff degreeExponent (ExpansionDimensionCast.degree powerDegree_eq (powered i j g h))
    ClosedSeedExpansionCertificates.seedGraph

abbrev ExpansionProofs := TensorExpansionCertificates.ExpansionProofs
def tensorProof (i j : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1)))
    (eg : ExpansionProofs i (degreeExponent+1) 96 g) (eh : ExpansionProofs j (degreeExponent+1) 96 h) :
    ExpansionProofs (i+j) tensorDegree parameter (tensor i j g h) :=
  fun S => TensorExpansionCertificates.prove i j (degreeExponent+1) (degreeExponent+1) 96 96 (by decide) (by decide) g h eg eh S
def poweredProof (i j : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1)))
    (eg : ExpansionProofs i (degreeExponent+1) 96 g) (eh : ExpansionProofs j (degreeExponent+1) 96 h) :
    ExpansionProofs (i+j) powerDegree 4 (powered i j g h) :=
  ExpansionDimensionCast.degreeProof
    (show (tensorDegree+1)*(PoweringAssemblySyntax.steps parameter+PoweringAssemblySyntax.steps parameter)=powerDegree from rfl)
    (rawPowered i j g h) 4
    (WalkPoweringAssembly.proveFromExpansion (i+j) tensorDegree parameter (by decide) (tensor i j g h) (tensorProof i j g h eg eh))
def operationProof (i j : Nat) (g : RotationGraph (2^i) (2^(degreeExponent+1))) (h : RotationGraph (2^j) (2^(degreeExponent+1)))
    (eg : ExpansionProofs i (degreeExponent+1) 96 g) (eh : ExpansionProofs j (degreeExponent+1) 96 h) :
    ExpansionProofs (i+j+cutoff) (degreeExponent+1) 96 (operation i j g h) :=
  fun S => ReplacementExpansionCertificates.prove (i+j) cutoff degreeExponent 4 4 (by decide) (by decide)
    (ExpansionDimensionCast.degree powerDegree_eq (powered i j g h)) ClosedSeedExpansionCertificates.seedGraph
    (ExpansionDimensionCast.degreeProof powerDegree_eq (powered i j g h) 4 (poweredProof i j g h eg eh))
    ClosedSeedExpansionCertificates.seedProof S

def graph (r : Nat) : RotationGraph (2^r) (2^(degreeExponent+1)) :=
  if hr : r≤cutoff then ClosedSeedExpansionCertificates.baseGraph r hr
  else ExpansionDimensionCast.vertices (children r (by omega))
    (operation (left r) (right r) (graph (left r)) (graph (right r)))
termination_by r
decreasing_by
  · exact left_lt r (by omega)
  · exact right_lt r (by omega)
theorem graph_base (r : Nat) (hr : r≤cutoff) : graph r=ClosedSeedExpansionCertificates.baseGraph r hr := by rw [graph]; simp only [hr,↓reduceDIte]
theorem graph_step (r : Nat) (hr : cutoff<r) : graph r=ExpansionDimensionCast.vertices (children r hr)
    (operation (left r) (right r) (graph (left r)) (graph (right r))) := by rw [graph]; simp only [show ¬r≤cutoff by omega,↓reduceDIte]

def proofs (r : Nat) : ExpansionProofs r (degreeExponent+1) 96 (graph r) :=
  if hr : r≤cutoff then fun S => DAG.castProof rfl (by rw [graph_base r hr]) (ClosedSeedExpansionCertificates.baseProof r hr S)
  else fun S => DAG.castProof rfl (by rw [graph_step r (by omega)])
    (ExpansionDimensionCast.vertexProof (children r (by omega)) _ 96
      (operationProof (left r) (right r) (graph (left r)) (graph (right r)) (proofs (left r)) (proofs (right r))) S)
termination_by r
decreasing_by
  · exact left_lt r (by omega)
  · exact right_lt r (by omega)
theorem expands (r : Nat) : EdgeExpands (graph r) 96 :=
  ExpansionDimensionCast.expansion_of_proofs r (degreeExponent+1) 96 (graph r) (proofs r)

end MlkPsim.LK.ClosedRecursiveExpansion
