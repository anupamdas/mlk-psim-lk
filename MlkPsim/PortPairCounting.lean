import MlkPsim.BoundaryCountingCertificates
import MlkPsim.RotationGraph
import MlkPsim.RotationBoundary

/-! Ordinary-LK symmetry of oriented edge-pair counts on an undirected graph.
The rotation map is an actual finite permutation of ports. Only a fixed
two-atom Boolean identity is used at each port; count equality is assembled
by the checked balanced counter and finite-permutation constructions. -/
namespace MlkPsim.LK.PortPairCounting
open BalancedCarrySave PermutationCounting GlobalSumConservation
open Expander Network
open BoundaryCountingCertificates (decode rotateIndex rotationPermutation)

def cut (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r) : Family (r+s) :=
  fun i => .conj (S (decode r s i).1) (T (g.rotate (decode r s i)).1)

def rotated (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r) : Family (r+s) :=
  fun i => cut r s g T S (rotateIndex r s g i)

theorem rotated_eq (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (i : Fin (2^(r+s))) : rotated r s g S T i =
      .conj (T (g.rotate (decode r s i)).1) (S (decode r s i).1) := by
  simp [rotated,cut,BoundaryCountingCertificates.rotateIndex,g.involutive]

def leafFormula (A B : Formula) : Formula :=
  leafEquation .bot (.conj A B) .bot (.conj B A)

def leafTemplate : Formula := leafFormula (.atom 0) (.atom 1)

private theorem base_atoms (P : Nat → Prop) (A : Formula) (h : A.AllAtoms P) :
    PairAtoms P (base A) := by
  constructor
  · intro F hF; simp only [base,List.mem_singleton] at hF; subst F; exact h
  · intro F hF; simp only [base,List.mem_singleton] at hF; subst F; trivial

theorem leafTemplate_atoms : leafTemplate.AllAtoms (fun i => i<2) := by
  apply BalancedSumCertificates.sumEq_atoms
  all_goals apply base_atoms
  all_goals simp [Formula.AllAtoms]

theorem leafTemplate_eval (v : Nat → Bool) : leafTemplate.beval v=true := by
  rw [leafTemplate,leafFormula,leafEquation_eval]
  simp [Formula.beval,Bool.and_comm]

def leafTemplateProof : Proof [] [leafTemplate] :=
  CountingEquality.tautology _ 2 leafTemplate_atoms leafTemplate_eval

def leafBudget : Nat := leafTemplateProof.symbols

def leafProof (A B : Formula) : Proof [] [leafFormula A B] :=
  DAG.castProof rfl (by simp [leafTemplate,leafFormula,leafEquation_subst,Formula.subst])
    (leafTemplateProof.subst (fun i => if i=0 then A else B))

theorem leafProof_symbols (A B : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) : (leafProof A B).symbols≤K*leafBudget := by
  simp only [leafProof,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (by intro i; split <;> assumption) _

def pointwise (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (i : Fin (2^(r+s))) :
    Proof [] [leafEquation .bot (cut r s g S T i) .bot (rotated r s g S T i)] :=
  DAG.castProof rfl (by rw [rotated_eq]; rfl)
    (leafProof (S (decode r s i).1) (T (g.rotate (decode r s i)).1))

def localEquality (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r) :
    Proof [] [PermutationCounting.formula (r+s) (cut r s g S T) (rotated r s g S T)] :=
  PointwiseCountEquality.prove (r+s) _ _ (pointwise r s g S T)

def permutationEquality (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r) :
    Proof [] [PermutationCounting.formula (r+s) (rotated r s g S T) (cut r s g T S)] :=
  DAG.castProof rfl (by
    change [PermutationCounting.formula (r+s) (rotated r s g S T)
      (fun i => cut r s g T S (rotateIndex r s g (rotateIndex r s g i)))]=_
    simp only [BoundaryCountingCertificates.rotateIndex_twice])
    (PermutationCounting.permutation (r+s) (rotationPermutation r s g) (rotated r s g S T))

/-- Symmetry for arbitrary formulas, including histogram label predicates. -/
def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r) : Formula :=
  PermutationCounting.formula (r+s) (cut r s g S T) (cut r s g T S)

theorem formula_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (v : Nat → Bool) : (formula r s g S T).beval v=true ↔
      Counting.count (fun i => (cut r s g S T i).beval v)=
      Counting.count (fun i => (cut r s g T S i).beval v) := by
  rw [formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
    (counter_width _ _) (counter_width _ _),FiniteCounting.counter_value,FiniteCounting.counter_value]

/-- No expansion or global count equality premise is needed. -/
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r) :
    Proof [] [PermutationCounting.formula (r+s) (cut r s g S T) (cut r s g T S)] :=
  (PermutationCounting.composeRule (r+s) (cut r s g S T) (rotated r s g S T)
    (cut r s g T S)).applyClosedTwo
      (localEquality r s g S T) (permutationEquality r s g S T)

theorem cut_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K) (i : Fin (2^(r+s))) :
    (cut r s g S T i).size≤6*K := by
  have h1 := hS (decode r s i).1
  have h2 := hT (g.rotate (decode r s i)).1
  simp only [cut,Formula.size]
  omega

theorem rotated_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K) (i : Fin (2^(r+s))) :
    (rotated r s g S T i).size≤6*K :=
  cut_size r s g T S K hK hT hS (rotateIndex r s g i)

theorem localEquality_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K) :
    (localEquality r s g S T).symbols≤2^160*(leafBudget+1)*(2^(r+s))^85*K := by
  have h := PointwiseCountEquality.prove_symbols (r+s) (cut r s g S T) (rotated r s g S T)
    (pointwise r s g S T) (6*K) (K*leafBudget) (by omega)
    (cut_size r s g S T K hK hS hT) (rotated_size r s g S T K hK hS hT)
    (fun i => by
      simp only [pointwise,DAG.castProof_symbols]
      exact leafProof_symbols _ _ K hK (hS _) (hT _))
  have hk : 6*K+K*leafBudget+1≤16*(leafBudget+1)*K := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm K leafBudget,Nat.mul_assoc]
    omega
  have hm := Nat.mul_le_mul_left (2^156*(2^(r+s))^85) hk
  have he : (2^156*(2^(r+s))^85)*(16*(leafBudget+1)*K)=
      2^160*(leafBudget+1)*(2^(r+s))^85*K := by
    rw [show (2^160:Nat)=2^156*16 by decide]
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans h hm

theorem permutationEquality_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K) :
    (permutationEquality r s g S T).symbols≤
      2^165*(CountingSplit.splitLeafBudget+1)*(2^(r+s))^86*K := by
  have h := PermutationCounting.permutation_symbols_polynomial (r+s)
    (rotationPermutation r s g) (rotated r s g S T) (6*K) (by omega)
    (rotated_size r s g S T K hK hS hT)
  simp only [permutationEquality,DAG.castProof_symbols]
  have he (L N K : Nat) : 2^162*(L+1)*N^86*(6*K)=(6*2^162)*(L+1)*N^86*K := by ac_rfl
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 6*2^162≤2^165))))

theorem composeRule_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K) :
    (PermutationCounting.composeRule (r+s) (cut r s g S T) (rotated r s g S T)
      (cut r s g T S)).symbols≤2^49*(2^(r+s))^44*K := by
  have h := PermutationCounting.composeRule_symbols (r+s) (cut r s g S T)
    (rotated r s g S T) (cut r s g T S) (6*K) (by omega)
    (cut_size r s g S T K hK hS hT) (rotated_size r s g S T K hK hS hT)
    (cut_size r s g T S K hK hT hS)
  have hb := Nat.mul_le_mul_right (CountingEquality.transBudget (1+2*(r+s)))
    (Nat.mul_le_mul_right (6*K) (growth_polynomial (r+s)))
  have hp := GlobalConservationBounds.trans_substitution_polynomial (r+s) (6*K)
  have he : 2^46*(2^(r+s))^44*(6*K)=(6*2^46)*(2^(r+s))^44*K := by ac_rfl
  rw [he] at hp
  exact Nat.le_trans h (Nat.le_trans hb (Nat.le_trans hp
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ (by decide : 6*2^46≤2^49)))))

def budgetConstant : Nat := leafBudget+CountingSplit.splitLeafBudget+1

/-- Polynomial actual-tree bound in the total number of graph ports. -/
theorem prove_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S T : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (hT : ∀ i, (T i).size≤K) :
    (prove r s g S T).symbols≤2^170*budgetConstant*(2^(r+s))^86*K := by
  have h := PermutationCounting.applyClosedTwo_symbols_le
    (PermutationCounting.composeRule (r+s) (cut r s g S T) (rotated r s g S T)
      (cut r s g T S)) (localEquality r s g S T) (permutationEquality r s g S T)
  have hl := localEquality_symbols r s g S T K hK hS hT
  have hp := permutationEquality_symbols r s g S T K hK hS hT
  have hc := composeRule_symbols r s g S T K hK hS hT
  have hb1 : (leafBudget+1)*(2^(r+s))^85≤budgetConstant*(2^(r+s))^86 :=
    Nat.mul_le_mul (by unfold budgetConstant; omega)
      (Nat.pow_le_pow_right (Nat.two_pow_pos (r+s)) (by decide))
  have hb2 : CountingSplit.splitLeafBudget+1≤budgetConstant := by unfold budgetConstant; omega
  have hBC : 1≤budgetConstant := by unfold budgetConstant; omega
  have hb3 : (2^(r+s))^44≤budgetConstant*(2^(r+s))^86 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hBC
      (Nat.pow_le_pow_right (Nat.two_pow_pos (r+s)) (by decide : 44≤86))
  have h1 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^160) hb1)
  have h2 := Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((2^(r+s))^86)
    (Nat.mul_le_mul_left (2^165) hb2))
  have h3 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^49) hb3)
  have hcoef := Nat.mul_le_mul_right (budgetConstant*(2^(r+s))^86*K)
    (by decide : 2^160+2^165+6*2^49≤2^170)
  change (prove r s g S T).symbols≤_ at h
  simp only [Nat.mul_assoc,Nat.add_mul] at hl hp hc h1 h2 h3 hcoef ⊢
  omega

end MlkPsim.LK.PortPairCounting
