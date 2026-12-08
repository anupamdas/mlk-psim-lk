import MlkPsim.PointwiseCountEquality
import MlkPsim.RotationLazyBoundary

/-! Ordinary-LK preservation of a cut count when every original port is
accompanied by a self-loop. The right side uses the same counter width, with
false padding at loop ports. Fixed local Boolean proofs are composed by the
balanced count-equality construction; no expansion premise is used. -/
namespace MlkPsim.LK.LazyBoundaryCertificates
open BalancedCarrySave PermutationCounting GlobalSumConservation
open Expander Network RotationGraph

theorem portCount_eq (r s : Nat) : 2^(r+s+1)=2^r*(2*2^s) := by
  rw [Nat.pow_succ,Nat.pow_add]
  ac_rfl

theorem degree_pos (s : Nat) : 0<2*2^s :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos s)

def decode (r s : Nat) (i : Fin (2^(r+s+1))) : Fin (2^r) × Fin (2*2^s) :=
  let j := Fin.cast (portCount_eq r s) i
  (Grid.row (degree_pos s) j,Grid.col (degree_pos s) j)

def lazyCut (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Family (r+s+1) :=
  fun i => .conj (S (decode r s i).1)
    (.neg (S (g.lazyGraph.neighbor (decode r s i).1 (decode r s i).2)))

def paddedAt (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Fin (2^r)) (a : Fin (2*2^s)) : Formula :=
  if h : a.val<2^s then .conj (S v) (.neg (S (g.neighbor v ⟨a.val,h⟩))) else .bot

@[simp] theorem paddedAt_original (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Fin (2^r)) (a : Fin (2^s)) :
    paddedAt r s g S v (lazyOriginal a)=.conj (S v) (.neg (S (g.neighbor v a))) := by
  simp only [paddedAt,lazyOriginal,a.isLt,↓reduceDIte]

@[simp] theorem paddedAt_loop (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Fin (2^r)) (a : Fin (2^s)) : paddedAt r s g S v (lazyLoop a)=.bot := by
  simp only [paddedAt,lazyLoop,show ¬2^s+a.val<2^s by omega,↓reduceDIte]

def paddedCut (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Family (r+s+1) :=
  fun i => paddedAt r s g S (decode r s i).1 (decode r s i).2

private theorem sum_cast {n m : Nat} (h : n=m) (f : Fin m → Nat) :
    Counting.sum (fun i : Fin n => f (Fin.cast h i))=Counting.sum f := by
  cases h
  rfl

theorem lazyCut_count (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Nat → Bool) : Counting.count (fun i => (lazyCut r s g S i).beval v)=
      g.lazyGraph.boundary (fun i => (S i).beval v) := by
  let F : Fin (2^r*(2*2^s)) → Nat := fun i => Counting.bit
    ((S (Grid.row (degree_pos s) i)).beval v &&
      !((S (g.lazyGraph.neighbor (Grid.row (degree_pos s) i)
        (Grid.col (degree_pos s) i))).beval v))
  change Counting.sum (fun i => F (Fin.cast (portCount_eq r s) i))=_
  rw [sum_cast,sum_grid (degree_pos s)]
  simp only [F,Grid.row_pair,Grid.col_pair]
  rfl

theorem paddedCut_count (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Nat → Bool) : Counting.count (fun i => (paddedCut r s g S i).beval v)=
      g.boundary (fun i => (S i).beval v) := by
  let F : Fin (2^r*(2*2^s)) → Nat := fun i => Counting.bit
    ((paddedAt r s g S (Grid.row (degree_pos s) i) (Grid.col (degree_pos s) i)).beval v)
  change Counting.sum (fun i => F (Fin.cast (portCount_eq r s) i))=_
  rw [sum_cast,sum_grid (degree_pos s)]
  simp only [F,Grid.row_pair,Grid.col_pair]
  unfold boundary portSum
  apply Counting.sum_congr
  intro w
  rw [sum_lazyPorts]
  simp only [paddedAt_original,paddedAt_loop,Formula.beval,Counting.bit,
    Bool.false_eq_true,↓reduceIte,Counting.sum_zero,Nat.add_zero]

def originalFormula (A B : Formula) : Formula :=
  leafEquation .bot (.conj A (.neg B)) .bot (.conj A (.neg B))

def loopFormula (A : Formula) : Formula :=
  leafEquation .bot (.conj A (.neg A)) .bot .bot

def originalTemplate : Formula := originalFormula (.atom 0) (.atom 1)
def loopTemplate : Formula := loopFormula (.atom 0)

private theorem base_atoms (P : Nat → Prop) (A : Formula) (h : A.AllAtoms P) :
    PairAtoms P (base A) := by
  constructor
  · intro F hF; simp only [base,List.mem_singleton] at hF; subst F; exact h
  · intro F hF; simp only [base,List.mem_singleton] at hF; subst F; trivial

theorem originalTemplate_atoms : originalTemplate.AllAtoms (fun i => i<2) := by
  apply BalancedSumCertificates.sumEq_atoms
  all_goals apply base_atoms
  all_goals simp [Formula.AllAtoms]

theorem loopTemplate_atoms : loopTemplate.AllAtoms (fun i => i<1) := by
  apply BalancedSumCertificates.sumEq_atoms
  all_goals apply base_atoms
  all_goals simp [Formula.AllAtoms]

theorem originalTemplate_eval (v : Nat → Bool) : originalTemplate.beval v=true := by
  rw [originalTemplate,originalFormula,leafEquation_eval]

theorem loopTemplate_eval (v : Nat → Bool) : loopTemplate.beval v=true := by
  rw [loopTemplate,loopFormula,leafEquation_eval]
  simp [Formula.beval]

def originalTemplateProof : Proof [] [originalTemplate] :=
  CountingEquality.tautology _ 2 originalTemplate_atoms originalTemplate_eval

def loopTemplateProof : Proof [] [loopTemplate] :=
  CountingEquality.tautology _ 1 loopTemplate_atoms loopTemplate_eval

def leafBudget : Nat := originalTemplateProof.symbols+loopTemplateProof.symbols

def originalProof (A B : Formula) : Proof [] [originalFormula A B] :=
  DAG.castProof rfl (by simp [originalTemplate,originalFormula,leafEquation_subst,Formula.subst])
    (originalTemplateProof.subst (fun i => if i=0 then A else B))

def loopProof (A : Formula) : Proof [] [loopFormula A] :=
  DAG.castProof rfl (by simp [loopTemplate,loopFormula,leafEquation_subst,Formula.subst])
    (loopTemplateProof.subst (fun _ => A))

theorem originalProof_symbols (A B : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) : (originalProof A B).symbols≤K*leafBudget := by
  simp only [originalProof,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by intro i; split <;> assumption) _)
  exact Nat.mul_le_mul_left K (by unfold leafBudget; omega)

theorem loopProof_symbols (A : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) : (loopProof A).symbols≤K*leafBudget := by
  simp only [loopProof,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by intro i; exact hA) _)
  exact Nat.mul_le_mul_left K (by unfold leafBudget; omega)

def pointwiseAt (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Fin (2^r)) (a : Fin (2*2^s)) :
    Proof [] [leafEquation .bot (.conj (S v) (.neg (S (g.lazyGraph.neighbor v a))))
      .bot (paddedAt r s g S v a)] :=
  if h : a.val<2^s then
    let b : Fin (2^s) := ⟨a.val,h⟩
    DAG.castProof rfl (by
      have e : a=lazyOriginal b := by apply Fin.ext; rfl
      rw [e]
      simp only [originalFormula,lazy_neighbor_original,paddedAt_original])
      (originalProof (S v) (S (g.neighbor v b)))
  else
    let b : Fin (2^s) := ⟨a.val-2^s,by have := a.isLt; omega⟩
    DAG.castProof rfl (by
      have e : a=lazyLoop b := by apply Fin.ext; simp only [b,lazyLoop]; omega
      rw [e]
      simp only [loopFormula,lazy_neighbor_loop,paddedAt_loop])
      (loopProof (S v))

def pointwise (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (i : Fin (2^(r+s+1))) :
    Proof [] [leafEquation .bot (lazyCut r s g S i) .bot (paddedCut r s g S i)] :=
  pointwiseAt r s g S (decode r s i).1 (decode r s i).2

def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  PermutationCounting.formula (r+s+1) (lazyCut r s g S) (paddedCut r s g S)

/-- Both actual lazy cut and original cut are represented at the lazy-port width. -/
theorem formula_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Nat → Bool) : (formula r s g S).beval v=true ↔
      g.lazyGraph.boundary (fun i => (S i).beval v)=g.boundary (fun i => (S i).beval v) := by
  rw [formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
    (counter_width _ _) (counter_width _ _),FiniteCounting.counter_value,
    FiniteCounting.counter_value,lazyCut_count,paddedCut_count]

/-- Actual tree-LK proof, with no expansion hypothesis. -/
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [formula r s g S] :=
  PointwiseCountEquality.prove (r+s+1) _ _ (pointwise r s g S)

theorem lazyCut_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (i : Fin (2^(r+s+1))) :
    (lazyCut r s g S i).size≤4*K := by
  have h1 := hS (decode r s i).1
  have h2 := hS (g.lazyGraph.neighbor (decode r s i).1 (decode r s i).2)
  simp only [lazyCut,Formula.size]
  omega

theorem paddedCut_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (i : Fin (2^(r+s+1))) :
    (paddedCut r s g S i).size≤4*K := by
  unfold paddedCut paddedAt
  split
  · have h1 := hS (decode r s i).1
    have h2 := hS (g.neighbor (decode r s i).1 ⟨(decode r s i).2.val,by assumption⟩)
    simp only [Formula.size]
    omega
  · simp only [Formula.size]
    omega

theorem pointwiseAt_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K)
    (v : Fin (2^r)) (a : Fin (2*2^s)) :
    (pointwiseAt r s g S v a).symbols≤K*leafBudget := by
  unfold pointwiseAt
  split
  · simp only [DAG.castProof_symbols]
    exact originalProof_symbols _ _ K hK (hS _) (hS _)
  · simp only [DAG.castProof_symbols]
    exact loopProof_symbols _ K hK (hS _)

/-- Polynomial bound in the total number of ports of the actual lazy graph. -/
theorem prove_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (prove r s g S).symbols≤2^160*(leafBudget+1)*(2^(r+s+1))^85*K := by
  have h := PointwiseCountEquality.prove_symbols (r+s+1) (lazyCut r s g S) (paddedCut r s g S)
    (pointwise r s g S) (4*K) (K*leafBudget) (by omega)
    (lazyCut_size r s g S K hK hS) (paddedCut_size r s g S K hK hS)
    (fun i => pointwiseAt_symbols r s g S K hK hS (decode r s i).1 (decode r s i).2)
  have hk : 4*K+K*leafBudget+1≤16*(leafBudget+1)*K := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm K leafBudget,Nat.mul_assoc]
    omega
  have hm := Nat.mul_le_mul_left (2^156*(2^(r+s+1))^85) hk
  have he : (2^156*(2^(r+s+1))^85)*(16*(leafBudget+1)*K)=
      2^160*(leafBudget+1)*(2^(r+s+1))^85*K := by
    rw [show (2^160:Nat)=2^156*16 by decide]
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans h hm

end MlkPsim.LK.LazyBoundaryCertificates
