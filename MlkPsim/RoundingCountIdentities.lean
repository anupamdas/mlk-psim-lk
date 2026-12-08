import MlkPsim.ColumnRoundingCertificates
import MlkPsim.CountPartitionCertificates

/-! Exact mass/disagreement identities on the original finite counters. -/
namespace MlkPsim.LK.RoundingCountIdentities
open CarrySave BalancedCarrySave PermutationCounting GlobalSumConservation

def part (k : Nat) (H S : Formula) : Formula :=
  if k=0 then S else if k=1 then H else if k=2 then .conj H (.neg S)
  else if k=3 then .conj (.neg H) S else if k=4 then LocalBoundaryRounding.mismatch H S
  else if k=5 then .neg S else if k=6 then .neg H else .bot
def slot (j k : Nat) : Nat :=
  if j=0 then (if k=0 then 0 else if k=1 then 2 else if k=2 then 1 else 3)
  else if j=1 then (if k=0 then 5 else if k=1 then 3 else if k=2 then 6 else 2)
  else (if k=0 then 2 else if k=1 then 3 else if k=2 then 4 else 7)
def leaf (j : Nat) (H S : Formula) : Formula :=
  leafEquation (part (slot j 0) H S) (part (slot j 1) H S)
    (part (slot j 2) H S) (part (slot j 3) H S)
def template (j : Nat) := leaf j (.atom 0) (.atom 1)

theorem template_atoms (j : Nat) : (template j).AllAtoms (fun i => i<2) := by
  apply BalancedSumCertificates.sumEq_atoms
  all_goals constructor
  all_goals intro F hF
  all_goals simp only [base,List.mem_singleton] at hF
  all_goals subst F
  all_goals by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> simp [part,slot,LocalBoundaryRounding.mismatch,Formula.AllAtoms,h0,h1]

theorem template_eval (j : Nat) (v : Nat → Bool) : (template j).beval v=true := by
  rw [template,leaf,leafEquation_eval]
  by_cases h0 : j=0 <;> by_cases h1 : j=1 <;>
    cases hA : v 0 <;> cases hB : v 1 <;>
    simp [part,slot,LocalBoundaryRounding.mismatch,Formula.beval,h0,h1,hA,hB,BinaryAdder.bit]

def templateProof (j : Nat) : Proof [] [template j] :=
  CountingEquality.tautology _ 2 (template_atoms j) (template_eval j)
def leafBudget := CountingEquality.truthBudget 2 (leafSize*9)

theorem part_size (k : Nat) (H S : Formula) (K : Nat) (hK : 1≤K)
    (hH : H.size≤K) (hS : S.size≤K) : (part k H S).size≤9*K := by
  unfold part
  split <;> try omega
  split <;> try omega
  split <;> try (simp only [Formula.size]; omega)
  split <;> try (simp only [Formula.size]; omega)
  split <;> try (simp only [LocalBoundaryRounding.mismatch,Formula.size]; omega)
  split <;> try (simp only [Formula.size]; omega)
  split <;> simp only [Formula.size] <;> omega

theorem templateProof_symbols (j : Nat) : (templateProof j).symbols≤leafBudget := by
  apply CountingEquality.tautology_symbols _ _ _ (template_atoms j) (template_eval j)
  apply leafEquation_size _ _ _ _ 9 (by decide)
  all_goals exact part_size _ _ _ 1 (by decide) (by decide) (by decide)

theorem part_subst (σ : Nat → Formula) (k : Nat) (H S : Formula) :
    (part k H S).subst σ=part k (H.subst σ) (S.subst σ) := by
  simp only [part,LocalBoundaryRounding.mismatch]; split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

def localProof (j : Nat) (H S : Formula) : Proof [] [leaf j H S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,template,leaf,leafEquation_subst,part_subst,Formula.subst]; rfl)
    ((templateProof j).subst (fun i => if i=0 then H else S))

theorem localProof_symbols (j : Nat) (H S : Formula) (K : Nat) (hK : 1≤K)
    (hH : H.size≤K) (hS : S.size≤K) : (localProof j H S).symbols≤K*leafBudget := by
  simp only [localProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by intro i; split <;> assumption) _)
    (Nat.mul_le_mul_left K (templateProof_symbols j))

def family (r k : Nat) (H S : Family r) : Family r := fun i => part k (H i) (S i)
def formula (r j : Nat) (H S : Family r) :=
  BalancedSumCertificates.sumEq (1+2*r) (counter r (family r (slot j 0) H S))
    (counter r (family r (slot j 1) H S)) (counter r (family r (slot j 2) H S))
    (counter r (family r (slot j 3) H S))
def pointwise (r j : Nat) (H S : Family r) (i : Nat) (hi : i<2^r) :
    Proof [] [leafEquation (extend (family r (slot j 0) H S) i) (extend (family r (slot j 1) H S) i)
      (extend (family r (slot j 2) H S) i) (extend (family r (slot j 3) H S) i)] :=
  DAG.castProof rfl (by simp only [extend_below _ i hi]; rfl) (localProof j (H ⟨i,hi⟩) (S ⟨i,hi⟩))
def prove (r j : Nat) (H S : Family r) : Proof [] [formula r j H S] :=
  GlobalSumConservation.prove r (extend (family r (slot j 0) H S)) (extend (family r (slot j 1) H S))
    (extend (family r (slot j 2) H S)) (extend (family r (slot j 3) H S)) (pointwise r j H S)

private theorem budget_bound (r K B : Nat) (hK : 1≤K) :
    GlobalSumConservation.budget r (9*K) (K*B) 0≤2^156*(B+1)*(2^r)^85*K := by
  have h := GlobalConservationBounds.budget_polynomial r (9*K) (K*B) 0
  have hk : 9*K+K*B+0+1≤16*(B+1)*K := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm K B,Nat.mul_assoc]
    omega
  have hm := Nat.mul_le_mul_left (2^152*(2^r)^85) hk
  have he : 2^152*(2^r)^85*(16*(B+1)*K)=2^156*(B+1)*(2^r)^85*K := by
    rw [show (2^156:Nat)=2^152*16 by decide]; ac_rfl
  exact Nat.le_trans h (Nat.le_trans hm (Nat.le_of_eq he))

theorem prove_symbols (r j K : Nat) (H S : Family r) (hK : 1≤K)
    (hH : ∀i, (H i).size≤K) (hS : ∀i, (S i).size≤K) :
    (prove r j H S).symbols≤2^156*(leafBudget+1)*(2^r)^85*K := by
  have hf (k i : Nat) : (extend (family r k H S) i).size≤9*K :=
    extend_bounded _ (9*K) (by omega) (fun v => part_size k (H v) (S v) K hK (hH v) (hS v)) i
  have hp (i : Nat) (hi : i<2^r) : (pointwise r j H S i hi).symbols≤K*leafBudget := by
    simp only [pointwise,DAG.castProof_symbols]
    exact localProof_symbols j _ _ K hK (hH _) (hS _)
  exact Nat.le_trans (GlobalSumConservation.prove_symbols r _ _ _ _ (pointwise r j H S)
    (9*K) (K*leafBudget) (by omega) (fun i _ => hf _ i) (fun i _ => hf _ i)
    (fun i _ => hf _ i) (fun i _ => hf _ i) hp) (budget_bound r K leafBudget hK)

end MlkPsim.LK.RoundingCountIdentities
