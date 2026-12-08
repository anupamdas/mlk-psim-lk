import MlkPsim.ReplacementExpansionBounds
import MlkPsim.LKSoundness

/-! Exact reindexing along equality of vertex/degree exponents. These
transports change no proof-tree symbol costs. -/
namespace MlkPsim.LK.ExpansionDimensionCast
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
abbrev ExpansionProofs := TensorExpansionCertificates.ExpansionProofs
def vertices {r R s : Nat} (h : r=R) (g : RotationGraph (2^r) (2^s)) : RotationGraph (2^R) (2^s) :=
  RotationGraph.castVertices (congrArg (fun n => 2^n) h) g
def pull {r R : Nat} (h : r=R) (S : Family R) : Family r := fun i => S (Fin.cast (congrArg (fun n => 2^n) h) i)
theorem vertex_formula {r R s : Nat} (h : r=R) (g : RotationGraph (2^r) (2^s)) (a : Nat) (S : Family R) :
    EdgeExpansionEncoding.formula r s g a (pull h S)=EdgeExpansionEncoding.formula R s (vertices h g) a S := by cases h; rfl
def vertexProof {r R s : Nat} (h : r=R) (g : RotationGraph (2^r) (2^s)) (a : Nat) (e : ExpansionProofs r s a g) :
    ExpansionProofs R s a (vertices h g) :=
  fun S => DAG.castProof rfl (congrArg (fun F => [F]) (vertex_formula h g a S)) (e (pull h S))
theorem vertexProof_symbols {r R s : Nat} (h : r=R) (g : RotationGraph (2^r) (2^s)) (a : Nat) (e : ExpansionProofs r s a g) (S : Family R) :
    (vertexProof h g a e S).symbols=(e (pull h S)).symbols := DAG.castProof_symbols _ _ _
theorem pull_bounded {r R : Nat} (h : r=R) (S : Family R) (K : Nat) (hS : ∀i, (S i).size≤K) : ∀i, (pull h S i).size≤K := fun _ => hS _
def degree {r s T : Nat} (h : s=T) (g : RotationGraph (2^r) (2^s)) : RotationGraph (2^r) (2^T) :=
  LazyDyadicGraph.castDegree (congrArg (fun n => 2^n) h) g
theorem degree_formula {r s T : Nat} (h : s=T) (g : RotationGraph (2^r) (2^s)) (a : Nat) (S : Family r) :
    EdgeExpansionEncoding.formula r s g a S=EdgeExpansionEncoding.formula r T (degree h g) a S := by cases h; rfl
def degreeProof {r s T : Nat} (h : s=T) (g : RotationGraph (2^r) (2^s)) (a : Nat) (e : ExpansionProofs r s a g) :
    ExpansionProofs r T a (degree h g) :=
  fun S => DAG.castProof rfl (congrArg (fun F => [F]) (degree_formula h g a S)) (e S)
theorem degreeProof_symbols {r s T : Nat} (h : s=T) (g : RotationGraph (2^r) (2^s)) (a : Nat) (e : ExpansionProofs r s a g) (S : Family r) :
    (degreeProof h g a e S).symbols=(e S).symbols := DAG.castProof_symbols _ _ _
theorem boolean_eval (A : Formula) (v : Nat → Bool) : A.beval v=true ↔ A.eval (fun i => v i=true) := by
  induction A <;> simp_all [Formula.beval,Formula.eval,Bool.not_eq_true]
  case neg A ih =>
    rw [←ih]
    cases A.beval v <;> decide
theorem closed_beval {A : Formula} (p : Proof [] [A]) (v : Nat → Bool) : A.beval v=true := by
  obtain ⟨B,hB,hv⟩ := p.sound (fun i => v i=true) (by intro F hF; cases hF)
  have he : B=A := List.mem_singleton.mp hB
  subst B
  exact (boolean_eval A v).mpr hv
theorem expansion_of_proofs (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (e : ExpansionProofs r s a g) : RotationGraph.EdgeExpands g a := by
  intro X
  let F : Family r := fun i => if X i then .top else .bot
  have hF (i) : (F i).beval (fun _ => false)=X i := by cases h : X i <;> simp [F,h,Formula.beval]
  have hh := (EdgeExpansionEncoding.formula_eval r s g a F (fun _ => false)).mp (closed_beval (e F) (fun _ => false))
  simpa only [hF] using hh
end MlkPsim.LK.ExpansionDimensionCast
