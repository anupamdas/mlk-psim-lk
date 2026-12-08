import MlkPsim.SparseFormulaSupport
import MlkPsim.CoverNeighborhoodSupport
import MlkPsim.VertexIterationPowerSemantics

namespace MlkPsim.LK.PowerCoverNeighborhoodCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Expander.RotationGraph
open CoverNeighborhoodSupport (selection portSupport neighborhoodFormula)

def embed (n : Nat) (c : Bool) (F : Fin n → Formula) (i : Fin (2*n)) : Formula :=
  if hi : i.val<n then if c=false then F ⟨i.val,hi⟩ else .bot
  else if c=true then F ⟨i.val-n,by have := i.isLt; omega⟩ else .bot
theorem embed_left (n : Nat) (c : Bool) (F : Fin n → Formula) (i : Fin n) :
    embed n c F (left i)=if c=false then F i else .bot := by simp [embed,left,i.isLt]
theorem embed_right (n : Nat) (c : Bool) (F : Fin n → Formula) (i : Fin n) :
    embed n c F (right i)=if c=true then F i else .bot := by
  simp [embed,right,show ¬n+i.val<n by omega,Nat.add_sub_cancel_left]
def copy (n : Nat) (c : Bool) (i : Fin n) := if c then right i else left i
def initial (r : Nat) (c : Bool) : Family r := fun i => selection (2^r) c (copy (2^r) c i)
theorem initial_size (r : Nat) (c : Bool) (i) : (initial r c i).size≤1 := by
  cases c <;> simp [initial,copy,selection,CoverNeighborhoodSupport.atoms,NeighborhoodCounting.selected,Formula.size]
def before (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j : Fin (2*(2^r))) :=
  embed (2^r) (!c) (VertexIterationCertificates.iterate r s g (initial r c) t) j
def after (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j : Fin (2*(2^r))) :=
  neighborhoodFormula (g.lazyGraph.power t) c j

theorem before_size (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) :
    (before r s t g c j).size≤VertexIterationCertificates.factor s^t := by
  have hpos : 1≤VertexIterationCertificates.factor s^t := Nat.pow_pos (VertexIterationCertificates.factor_pos _)
  have hi := VertexIterationCertificates.iterate_size r s 1 g (initial r c) (by decide) (initial_size r c) t
  simp only [Nat.mul_one] at hi
  unfold before embed
  split
  · split
    · exact hi _
    · exact hpos
  · split
    · exact hi _
    · exact hpos

theorem equal_eval (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) (v : Nat → Bool) :
    (before r s t g c j).beval v=(after r s t g c j).beval v := by
  rcases cover_cases j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · cases c with
    | false =>
      rw [before,embed_left]
      simp only [Bool.not_false,Bool.true_eq_false,↓reduceIte,Formula.beval]
      rw [after,CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood_eval,cover_neighbors_left]
      have he : (fun u => (selection (2^r) false (right u)).beval v)=(fun _ => false) := by
        funext u; simp [selection,NeighborhoodCounting.selected,Formula.beval]
      rw [he,neighborhood_empty]
    | true =>
      rw [before,embed_left]
      simp only [Bool.not_true,↓reduceIte]
      rw [after,CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood_eval,cover_neighbors_left]
      simpa only [initial,copy,↓reduceIte] using
        congrFun (VertexIterationCertificates.iterate_power_eval r s g (initial r true) t v) i
  · cases c with
    | false =>
      rw [before,embed_right]
      simp only [Bool.not_false,↓reduceIte]
      rw [after,CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood_eval,cover_neighbors_right]
      simpa only [initial,copy,↓reduceIte] using
        congrFun (VertexIterationCertificates.iterate_power_eval r s g (initial r false) t v) i
    | true =>
      rw [before,embed_right]
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,Formula.beval]
      rw [after,CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood_eval,cover_neighbors_right]
      have he : (fun u => (selection (2^r) true (left u)).beval v)=(fun _ => false) := by
        funext u; simp [selection,NeighborhoodCounting.selected,Formula.beval]
      rw [he,neighborhood_empty]

def support (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) :=
  SparseFormulaSupport.variables (before r s t g c j)++portSupport (g.lazyGraph.power t) j
def supportBudget (s t : Nat) := VertexIterationCertificates.factor s^t+(2*2^s)^t
def sizeBudget (r s t : Nat) := VertexIterationCertificates.factor s^t+(2*(2^r))*2+3
def proofBudget (r s t : Nat) := truthBudget (supportBudget s t) (sizeBudget r s t)
theorem support_length (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) :
    (support r s t g c j).length≤supportBudget s t := by
  have h := Nat.le_trans (SparseFormulaSupport.length_le_size (before r s t g c j)) (before_size r s t g c j)
  simpa only [support,List.length_append,CoverNeighborhoodSupport.portSupport_length,supportBudget]
    using Nat.add_le_add_right h ((2*2^s)^t)
theorem before_atoms (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) :
    (before r s t g c j).AllAtoms (fun i => i∈support r s t g c j) :=
  TruthTable.allAtoms_mono _ (SparseFormulaSupport.support _) (fun _ h => List.mem_append_left _ h)
theorem after_atoms (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) :
    (after r s t g c j).AllAtoms (fun i => i∈support r s t g c j) :=
  TruthTable.allAtoms_mono _ (CoverNeighborhoodSupport.neighborhood_atoms _ _ _) (fun _ h => List.mem_append_right _ h)

def template (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) (reverse : Bool) :=
  if reverse then MlkPsim.LK.implies (after r s t g c j) (before r s t g c j)
  else MlkPsim.LK.implies (before r s t g c j) (after r s t g c j)
theorem template_atoms (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) (reverse : Bool) :
    (template r s t g c j reverse).AllAtoms (fun i => i∈support r s t g c j) := by
  cases reverse
  · exact ⟨before_atoms _ _ _ _ _ _,after_atoms _ _ _ _ _ _⟩
  · exact ⟨after_atoms _ _ _ _ _ _,before_atoms _ _ _ _ _ _⟩
theorem template_eval (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) (reverse : Bool) (v) :
    (template r s t g c j reverse).beval v=true := by
  have he := equal_eval r s t g c j v
  cases reverse <;> simp only [template,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,MlkPsim.LK.implies,Formula.beval,he] <;>
    cases (after r s t g c j).beval v <;> rfl
theorem template_size (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) (reverse : Bool) :
    (template r s t g c j reverse).size≤sizeBudget r s t := by
  have hA := before_size r s t g c j
  have hB := CoverNeighborhoodSupport.neighborhood_size (g.lazyGraph.power t) c j
  change (after r s t g c j).size≤_ at hB
  cases reverse <;> simp only [template,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,MlkPsim.LK.implies,Formula.size]
  all_goals unfold sizeBudget; omega
def prove (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) (reverse : Bool) :
    Proof [] [template r s t g c j reverse] :=
  SparseTruthTable.prove (support r s t g c j) _ (template_atoms r s t g c j reverse) (template_eval r s t g c j reverse)
theorem prove_symbols (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (c : Bool) (j) (reverse : Bool) :
    (prove r s t g c j reverse).symbols≤proofBudget r s t :=
  SparseTruthTable.prove_symbols (support r s t g c j) _ (template_atoms r s t g c j reverse)
    (template_eval r s t g c j reverse) _ _ (support_length r s t g c j) (template_size r s t g c j reverse)

end MlkPsim.LK.PowerCoverNeighborhoodCertificates
