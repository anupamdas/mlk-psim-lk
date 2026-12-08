import MlkPsim.SparseFormulaSupport
import MlkPsim.CoverNeighborhoodSupport
import MlkPsim.FiniteVertexIterationPowerSemantics
import MlkPsim.PowerCoverNeighborhoodCertificates

namespace MlkPsim.LK.FinitePowerCoverNeighborhoodCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Expander.RotationGraph
open CoverNeighborhoodSupport (selection portSupport neighborhoodFormula)

open PowerCoverNeighborhoodCertificates (embed copy embed_left embed_right)
def initial (n : Nat) (c : Bool) : Fin n → Formula := fun i => selection n c (copy n c i)
theorem initial_size (n : Nat) (c : Bool) (i) : (initial n c i).size≤1 := by
  cases c <;> simp [initial,copy,selection,CoverNeighborhoodSupport.atoms,NeighborhoodCounting.selected,Formula.size]
def before (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j : Fin (2*n)) :=
  embed n (!c) (FiniteVertexIterationCertificates.iterate r s g (initial n c) t) j
def after (s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j : Fin (2*n)) :=
  neighborhoodFormula (g.lazyGraph.power t) c j

theorem before_size (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) :
    (before r s t g c j).size≤FiniteVertexIterationCertificates.factor s^t := by
  have hpos : 1≤FiniteVertexIterationCertificates.factor s^t := Nat.pow_pos (FiniteVertexIterationCertificates.factor_pos _)
  have hi := FiniteVertexIterationCertificates.iterate_size r s 1 g (initial n c) (by decide) (initial_size n c) t
  simp only [Nat.mul_one] at hi
  unfold before embed
  split
  · split
    · exact hi _
    · exact hpos
  · split
    · exact hi _
    · exact hpos

theorem equal_eval (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) (v : Nat → Bool) :
    (before r s t g c j).beval v=(after s t g c j).beval v := by
  rcases cover_cases j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · cases c with
    | false =>
      rw [before,embed_left]
      simp only [Bool.not_false,Bool.true_eq_false,↓reduceIte,Formula.beval]
      rw [after,CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood_eval,cover_neighbors_left]
      have he : (fun u => (selection n false (right u)).beval v)=(fun _ => false) := by
        funext u; simp [selection,NeighborhoodCounting.selected,Formula.beval]
      rw [he,neighborhood_empty]
    | true =>
      rw [before,embed_left]
      simp only [Bool.not_true,↓reduceIte]
      rw [after,CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood_eval,cover_neighbors_left]
      simpa only [initial,copy,↓reduceIte] using
        congrFun (FiniteVertexIterationCertificates.iterate_power_eval r s g (initial n true) t v) i
  · cases c with
    | false =>
      rw [before,embed_right]
      simp only [Bool.not_false,↓reduceIte]
      rw [after,CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood_eval,cover_neighbors_right]
      simpa only [initial,copy,↓reduceIte] using
        congrFun (FiniteVertexIterationCertificates.iterate_power_eval r s g (initial n false) t v) i
    | true =>
      rw [before,embed_right]
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,Formula.beval]
      rw [after,CoverNeighborhoodSupport.neighborhoodFormula,NeighborhoodCounting.neighborhood_eval,cover_neighbors_right]
      have he : (fun u => (selection n true (left u)).beval v)=(fun _ => false) := by
        funext u; simp [selection,NeighborhoodCounting.selected,Formula.beval]
      rw [he,neighborhood_empty]

def support (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) :=
  SparseFormulaSupport.variables (before r s t g c j)++portSupport (g.lazyGraph.power t) j
def supportBudget (s t : Nat) := FiniteVertexIterationCertificates.factor s^t+(2*2^s)^t
def sizeBudget (r s t : Nat) := FiniteVertexIterationCertificates.factor s^t+(2*(2^r))*2+3
def proofBudget (r s t : Nat) := truthBudget (supportBudget s t) (sizeBudget r s t)
theorem support_length (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) :
    (support r s t g c j).length≤supportBudget s t := by
  have h := Nat.le_trans (SparseFormulaSupport.length_le_size (before r s t g c j)) (before_size r s t g c j)
  simpa only [support,List.length_append,CoverNeighborhoodSupport.portSupport_length,supportBudget]
    using Nat.add_le_add_right h ((2*2^s)^t)
theorem before_atoms (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) :
    (before r s t g c j).AllAtoms (fun i => i∈support r s t g c j) :=
  TruthTable.allAtoms_mono _ (SparseFormulaSupport.support _) (fun _ h => List.mem_append_left _ h)
theorem after_atoms (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) :
    (after s t g c j).AllAtoms (fun i => i∈support r s t g c j) :=
  TruthTable.allAtoms_mono _ (CoverNeighborhoodSupport.neighborhood_atoms _ _ _) (fun _ h => List.mem_append_right _ h)

def template (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) (reverse : Bool) :=
  if reverse then MlkPsim.LK.implies (after s t g c j) (before r s t g c j)
  else MlkPsim.LK.implies (before r s t g c j) (after s t g c j)
theorem template_atoms (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) (reverse : Bool) :
    (template r s t g c j reverse).AllAtoms (fun i => i∈support r s t g c j) := by
  cases reverse
  · exact ⟨before_atoms _ _ _ _ _ _,after_atoms _ _ _ _ _ _⟩
  · exact ⟨after_atoms _ _ _ _ _ _,before_atoms _ _ _ _ _ _⟩
theorem template_eval (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) (reverse : Bool) (v) :
    (template r s t g c j reverse).beval v=true := by
  have he := equal_eval r s t g c j v
  cases reverse <;> simp only [template,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,MlkPsim.LK.implies,Formula.beval,he] <;>
    cases (after s t g c j).beval v <;> rfl
theorem template_size (r s t : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool) (j) (reverse : Bool) :
    (template r s t g c j reverse).size≤sizeBudget r s t := by
  have hA := before_size r s t g c j
  have hB := CoverNeighborhoodSupport.neighborhood_size (g.lazyGraph.power t) c j
  change (after s t g c j).size≤_ at hB
  cases reverse <;> simp only [template,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,MlkPsim.LK.implies,Formula.size]
  all_goals unfold sizeBudget; omega
def prove (r s t : Nat) {n : Nat} (g : RotationGraph n (2^s)) (c : Bool) (j) (reverse : Bool) :
    Proof [] [template r s t g c j reverse] :=
  SparseTruthTable.prove (support r s t g c j) _ (template_atoms r s t g c j reverse) (template_eval r s t g c j reverse)
theorem prove_symbols (r s t : Nat) {n : Nat} (hn : n≤2^r) (g : RotationGraph n (2^s)) (c : Bool) (j) (reverse : Bool) :
    (prove r s t g c j reverse).symbols≤proofBudget r s t :=
  SparseTruthTable.prove_symbols (support r s t g c j) _ (template_atoms r s t g c j reverse)
    (template_eval r s t g c j reverse) _ _ (support_length r s t g c j) (template_size r s t hn g c j reverse)

end MlkPsim.LK.FinitePowerCoverNeighborhoodCertificates
