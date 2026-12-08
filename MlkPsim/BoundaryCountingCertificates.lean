import MlkPsim.PointwiseCountEquality
import MlkPsim.RotationGraph
import MlkPsim.RotationBoundary

/-! Ordinary-LK equality of the two directed sides of an undirected cut.
The rotation map is an actual finite permutation of ports. Only a fixed
two-atom Boolean identity is used at each port; count equality is assembled
by the checked balanced counter and finite-permutation constructions. -/
namespace MlkPsim.LK.BoundaryCountingCertificates
open BalancedCarrySave PermutationCounting GlobalSumConservation
open Expander Network

def encode (r s : Nat) (p : Fin (2^r) × Fin (2^s)) : Fin (2^(r+s)) :=
  Fin.cast (Nat.pow_add 2 r s).symm (Grid.pair p.1 p.2)

def decode (r s : Nat) (i : Fin (2^(r+s))) : Fin (2^r) × Fin (2^s) :=
  let j := Fin.cast (Nat.pow_add 2 r s) i
  (Grid.row (Nat.two_pow_pos s) j,Grid.col (Nat.two_pow_pos s) j)

@[simp] theorem decode_encode (r s : Nat) (p : Fin (2^r) × Fin (2^s)) :
    decode r s (encode r s p)=p := by
  rcases p with ⟨v,a⟩
  simp [decode,encode]

@[simp] theorem encode_decode (r s : Nat) (i : Fin (2^(r+s))) :
    encode r s (decode r s i)=i := by
  simp [decode,encode]

def rotateIndex (r s : Nat) (g : RotationGraph (2^r) (2^s))
    (i : Fin (2^(r+s))) : Fin (2^(r+s)) := encode r s (g.rotate (decode r s i))

@[simp] theorem rotateIndex_twice (r s : Nat) (g : RotationGraph (2^r) (2^s))
    (i : Fin (2^(r+s))) : rotateIndex r s g (rotateIndex r s g i)=i := by
  simp [rotateIndex,g.involutive]

def rotationPermutation (r s : Nat) (g : RotationGraph (2^r) (2^s)) : Perm (2^(r+s)) where
  toFun := rotateIndex r s g
  invFun := rotateIndex r s g
  left_inv := rotateIndex_twice r s g
  right_inv := rotateIndex_twice r s g

def cut (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Family (r+s) :=
  fun i => .conj (S (decode r s i).1) (.neg (S (g.rotate (decode r s i)).1))

private theorem sum_cast {n m : Nat} (h : n=m) (f : Fin m → Nat) :
    Counting.sum (fun i : Fin n => f (Fin.cast h i))=Counting.sum f := by
  cases h
  rfl

theorem cut_count (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Nat → Bool) : Counting.count (fun i => (cut r s g S i).beval v)=
      g.boundary (fun i => (S i).beval v) := by
  let F : Fin (2^r*2^s) → Nat := fun i => Counting.bit
    ((S (Grid.row (Nat.two_pow_pos s) i)).beval v &&
      !((S (g.rotate (Grid.row (Nat.two_pow_pos s) i,Grid.col (Nat.two_pow_pos s) i)).1).beval v))
  change Counting.sum (fun i => F (Fin.cast (Nat.pow_add 2 r s) i))=_
  rw [sum_cast,RotationGraph.sum_grid (Nat.two_pow_pos s)]
  simp only [F,Grid.row_pair,Grid.col_pair]
  rfl

theorem counter_value (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Nat → Bool) : pairValue v (counter (r+s) (cut r s g S))=
      g.boundary (fun i => (S i).beval v) := by
  rw [FiniteCounting.counter_value,cut_count]

def complement (r : Nat) (S : Family r) : Family r := fun i => .neg (S i)

def rotatedComplement (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Family (r+s) :=
  fun i => cut r s g (complement r S) (rotateIndex r s g i)

theorem rotatedComplement_eq (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (i : Fin (2^(r+s))) : rotatedComplement r s g S i =
      .conj (.neg (S (g.rotate (decode r s i)).1)) (.neg (.neg (S (decode r s i).1))) := by
  simp [rotatedComplement,cut,complement,rotateIndex,g.involutive]

def leafFormula (A B : Formula) : Formula :=
  leafEquation .bot (.conj A (.neg B)) .bot (.conj (.neg B) (.neg (.neg A)))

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

def pointwise (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (i : Fin (2^(r+s))) :
    Proof [] [leafEquation .bot (cut r s g S i) .bot (rotatedComplement r s g S i)] :=
  DAG.castProof rfl (by rw [rotatedComplement_eq]; rfl)
    (leafProof (S (decode r s i).1) (S (g.rotate (decode r s i)).1))

def localEquality (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [PermutationCounting.formula (r+s) (cut r s g S) (rotatedComplement r s g S)] :=
  PointwiseCountEquality.prove (r+s) _ _ (pointwise r s g S)

def permutationEquality (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [PermutationCounting.formula (r+s) (rotatedComplement r s g S) (cut r s g (complement r S))] :=
  DAG.castProof rfl (by
    change [PermutationCounting.formula (r+s) (rotatedComplement r s g S)
      (fun i => cut r s g (complement r S) (rotateIndex r s g (rotateIndex r s g i)))]=_
    simp only [rotateIndex_twice])
    (PermutationCounting.permutation (r+s) (rotationPermutation r s g) (rotatedComplement r s g S))

/-- Both directed cut counts are equal, for arbitrary input formulas. -/
def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  PermutationCounting.formula (r+s) (cut r s g S) (cut r s g (complement r S))

theorem formula_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Nat → Bool) : (formula r s g S).beval v=true ↔
      g.boundary (fun i => (S i).beval v)=g.boundary (fun i => !((S i).beval v)) := by
  rw [formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
    (counter_width _ _) (counter_width _ _),counter_value,counter_value]
  rfl

/-- No expansion or global count equality premise is needed. -/
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [PermutationCounting.formula (r+s) (cut r s g S) (cut r s g (complement r S))] :=
  (PermutationCounting.composeRule (r+s) (cut r s g S) (rotatedComplement r s g S)
    (cut r s g (complement r S))).applyClosedTwo
      (localEquality r s g S) (permutationEquality r s g S)

theorem cut_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (i : Fin (2^(r+s))) :
    (cut r s g S i).size≤6*K := by
  have h1 := hS (decode r s i).1
  have h2 := hS (g.rotate (decode r s i)).1
  simp only [cut,Formula.size]
  omega

theorem complementCut_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (i : Fin (2^(r+s))) :
    (cut r s g (complement r S) i).size≤6*K := by
  have h1 := hS (decode r s i).1
  have h2 := hS (g.rotate (decode r s i)).1
  simp only [cut,complement,Formula.size]
  omega

theorem rotatedComplement_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) (i : Fin (2^(r+s))) :
    (rotatedComplement r s g S i).size≤6*K :=
  complementCut_size r s g S K hK hS (rotateIndex r s g i)

theorem localEquality_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (localEquality r s g S).symbols≤2^160*(leafBudget+1)*(2^(r+s))^85*K := by
  have h := PointwiseCountEquality.prove_symbols (r+s) (cut r s g S) (rotatedComplement r s g S)
    (pointwise r s g S) (6*K) (K*leafBudget) (by omega)
    (cut_size r s g S K hK hS) (rotatedComplement_size r s g S K hK hS)
    (fun i => by
      simp only [pointwise,DAG.castProof_symbols]
      exact leafProof_symbols _ _ K hK (hS _) (hS _))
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

theorem permutationEquality_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (permutationEquality r s g S).symbols≤
      2^165*(CountingSplit.splitLeafBudget+1)*(2^(r+s))^86*K := by
  have h := PermutationCounting.permutation_symbols_polynomial (r+s)
    (rotationPermutation r s g) (rotatedComplement r s g S) (6*K) (by omega)
    (rotatedComplement_size r s g S K hK hS)
  simp only [permutationEquality,DAG.castProof_symbols]
  have he (L N K : Nat) : 2^162*(L+1)*N^86*(6*K)=(6*2^162)*(L+1)*N^86*K := by ac_rfl
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 6*2^162≤2^165))))

theorem composeRule_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (PermutationCounting.composeRule (r+s) (cut r s g S) (rotatedComplement r s g S)
      (cut r s g (complement r S))).symbols≤2^49*(2^(r+s))^44*K := by
  have h := PermutationCounting.composeRule_symbols (r+s) (cut r s g S)
    (rotatedComplement r s g S) (cut r s g (complement r S)) (6*K) (by omega)
    (cut_size r s g S K hK hS) (rotatedComplement_size r s g S K hK hS)
    (complementCut_size r s g S K hK hS)
  have hb := Nat.mul_le_mul_right (CountingEquality.transBudget (1+2*(r+s)))
    (Nat.mul_le_mul_right (6*K) (growth_polynomial (r+s)))
  have hp := GlobalConservationBounds.trans_substitution_polynomial (r+s) (6*K)
  have he : 2^46*(2^(r+s))^44*(6*K)=(6*2^46)*(2^(r+s))^44*K := by ac_rfl
  rw [he] at hp
  exact Nat.le_trans h (Nat.le_trans hb (Nat.le_trans hp
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ (by decide : 6*2^46≤2^49)))))

def budgetConstant : Nat := leafBudget+CountingSplit.splitLeafBudget+1

/-- Polynomial actual-tree bound in the total number of graph ports. -/
theorem prove_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (prove r s g S).symbols≤2^170*budgetConstant*(2^(r+s))^86*K := by
  have h := PermutationCounting.applyClosedTwo_symbols_le
    (PermutationCounting.composeRule (r+s) (cut r s g S) (rotatedComplement r s g S)
      (cut r s g (complement r S))) (localEquality r s g S) (permutationEquality r s g S)
  have hl := localEquality_symbols r s g S K hK hS
  have hp := permutationEquality_symbols r s g S K hK hS
  have hc := composeRule_symbols r s g S K hK hS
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
  change (prove r s g S).symbols≤_ at h
  simp only [Nat.mul_assoc,Nat.add_mul] at hl hp hc h1 h2 h3 hcoef ⊢
  omega

end MlkPsim.LK.BoundaryCountingCertificates
