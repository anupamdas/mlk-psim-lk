import MlkPsim.BoundaryCountingCertificates

/-! The two Boolean parts of a selected set sum to its original counter.
The only truth table has two atoms; global counters use balanced LK proofs. -/
namespace MlkPsim.LK.CountPartitionCertificates
open CarrySave BalancedCarrySave PermutationCounting GlobalSumConservation
open Network

def outside {r : Nat} (S H : Family r) : Family r := fun i => .conj (S i) (.neg (H i))
def inside {r : Nat} (S H : Family r) : Family r := fun i => .conj (S i) (H i)
def zero (r : Nat) : Family r := fun _ => .bot

def leafFormula (A B : Formula) : Formula :=
  leafEquation (.conj A (.neg B)) (.conj A B) A .bot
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

theorem leafTemplate_eval (b : Nat → Bool) : leafTemplate.beval b=true := by
  rw [leafTemplate,leafFormula,leafEquation_eval]
  simp only [Formula.beval]
  cases b 0 <;> cases b 1 <;> decide

def leafTemplateProof : Proof [] [leafTemplate] :=
  CountingEquality.tautology _ 2 leafTemplate_atoms leafTemplate_eval
def leafBudget : Nat := CountingEquality.truthBudget 2 (leafSize*4)

theorem leafTemplateProof_symbols : leafTemplateProof.symbols≤leafBudget := by
  apply CountingEquality.tautology_symbols _ _ _ leafTemplate_atoms leafTemplate_eval
  exact leafEquation_size _ _ _ _ 4 (by decide) (by decide) (by decide) (by decide) (by decide)

def leafProof (A B : Formula) : Proof [] [leafFormula A B] :=
  DAG.castProof rfl (by simp [leafTemplate,leafFormula,leafEquation_subst,Formula.subst])
    (leafTemplateProof.subst (fun i => if i=0 then A else B))

theorem leafProof_symbols (A B : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) : (leafProof A B).symbols≤K*leafBudget := by
  simp only [leafProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by intro i; split <;> assumption) _)
    (Nat.mul_le_mul_left K leafTemplateProof_symbols)

def formula (r : Nat) (S H : Family r) : Formula :=
  BalancedSumCertificates.sumEq (1+2*r)
    (counter r (outside S H)) (counter r (inside S H)) (counter r S) (counter r (zero r))

def pointwise (r : Nat) (S H : Family r) (i : Nat) (hi : i<2^r) :
    Proof [] [leafEquation (extend (outside S H) i) (extend (inside S H) i)
      (extend S i) (extend (zero r) i)] :=
  DAG.castProof rfl (by simp only [extend_below _ i hi]; rfl)
    (leafProof (S ⟨i,hi⟩) (H ⟨i,hi⟩))

theorem pointwise_symbols (r K : Nat) (S H : Family r) (hK : 1≤K)
    (hS : ∀i, (S i).size≤K) (hH : ∀i, (H i).size≤K) (i : Nat) (hi : i<2^r) :
    (pointwise r S H i hi).symbols≤K*leafBudget := by
  simp only [pointwise,DAG.castProof_symbols]
  exact leafProof_symbols _ _ K hK (hS _) (hH _)

def prove (r : Nat) (S H : Family r) : Proof [] [formula r S H] :=
  GlobalSumConservation.prove r (extend (outside S H)) (extend (inside S H))
    (extend S) (extend (zero r)) (pointwise r S H)

theorem outside_size (r K : Nat) (S H : Family r) (hK : 1≤K)
    (hS : ∀i, (S i).size≤K) (hH : ∀i, (H i).size≤K) (i : Fin (2^r)) :
    (outside S H i).size≤4*K := by
  have h1 := hS i
  have h2 := hH i
  simp only [outside,Formula.size]
  omega

theorem inside_size (r K : Nat) (S H : Family r) (hK : 1≤K)
    (hS : ∀i, (S i).size≤K) (hH : ∀i, (H i).size≤K) (i : Fin (2^r)) :
    (inside S H i).size≤4*K := by
  have h1 := hS i
  have h2 := hH i
  simp only [inside,Formula.size]
  omega

theorem prove_symbols_raw (r K : Nat) (S H : Family r) (hK : 1≤K)
    (hS : ∀i, (S i).size≤K) (hH : ∀i, (H i).size≤K) :
    (prove r S H).symbols≤GlobalSumConservation.budget r (4*K) (K*leafBudget) 0 := by
  exact GlobalSumConservation.prove_symbols r (extend (outside S H)) (extend (inside S H))
    (extend S) (extend (zero r))
    (pointwise r S H) (4*K) (K*leafBudget) (by omega)
    (fun i _ => extend_bounded _ _ (by omega) (outside_size r K S H hK hS hH) i)
    (fun i _ => extend_bounded _ _ (by omega) (inside_size r K S H hK hS hH) i)
    (fun i _ => extend_bounded _ _ (by omega) (fun i => by have := hS i; omega) i)
    (fun i _ => extend_bounded _ _ (by omega) (fun _ => by simp [zero,Formula.size]; omega) i)
    (pointwise_symbols r K S H hK hS hH)

theorem partition_budget_polynomial (r K B : Nat) (hK : 1≤K) :
    GlobalSumConservation.budget r (4*K) (K*B) 0≤2^156*(B+1)*(2^r)^85*K := by
  have hp := GlobalConservationBounds.budget_polynomial r (4*K) (K*B) 0
  have hk : 4*K+K*B+1≤16*(B+1)*K := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm K B,Nat.mul_assoc]
    omega
  have hm := Nat.mul_le_mul_left (2^152*(2^r)^85) hk
  have he : (2^152*(2^r)^85)*(16*(B+1)*K)=2^156*(B+1)*(2^r)^85*K := by
    rw [show (2^156:Nat)=2^152*16 by decide]
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans (by simpa only [Nat.add_zero] using hp) hm

theorem prove_symbols (r K : Nat) (S H : Family r) (hK : 1≤K)
    (hS : ∀i, (S i).size≤K) (hH : ∀i, (H i).size≤K) :
    (prove r S H).symbols≤2^156*(leafBudget+1)*(2^r)^85*K :=
  Nat.le_trans (prove_symbols_raw r K S H hK hS hH) (partition_budget_polynomial r K leafBudget hK)

theorem formula_eval (r : Nat) (S H : Family r) (b : Nat → Bool) :
    (formula r S H).beval b=true ↔
      Counting.count (fun i => (S i).beval b && !((H i).beval b))+
        Counting.count (fun i => (S i).beval b && (H i).beval b)=
          Counting.count (fun i => (S i).beval b) := by
  rw [formula,BalancedSumCertificates.sumEq_eval _ _ _ _ _ b
    (counter_width _ _) (counter_width _ _) (counter_width _ _) (counter_width _ _)]
  simp [FiniteCounting.counter_value,outside,inside,zero,Formula.beval,
    Counting.count,Counting.bit,Counting.sum_zero]

end MlkPsim.LK.CountPartitionCertificates
