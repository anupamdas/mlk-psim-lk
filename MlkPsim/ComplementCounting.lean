import MlkPsim.GlobalConservationBounds
import MlkPsim.FiniteCounting

/-! A proof-producing count identity for complements. Every coordinate
contributes one to A+not A, so two arrays have equal total counts after
adjoining their complements. The only leaf truth table has two atoms. -/
namespace MlkPsim.LK.ComplementCounting
open BalancedCarrySave GlobalSumConservation PermutationCounting

def complement {m : Nat} (f : Fin m → Formula) : Fin m → Formula :=
  fun i => .neg (f i)

def leafFormula (A B : Formula) : Formula :=
  leafEquation A (.neg A) B (.neg B)

def leafTemplate : Formula := leafFormula (.atom 0) (.atom 1)

private theorem base_atoms (P : Nat → Prop) (A : Formula) (hA : A.AllAtoms P) :
    PairAtoms P (base A) := by
  constructor
  · intro F hF
    simp only [base,List.mem_singleton] at hF
    subst F
    exact hA
  · intro F hF
    simp only [base,List.mem_singleton] at hF
    subst F
    trivial

theorem leafTemplate_atoms : leafTemplate.AllAtoms (fun i => i<2) := by
  apply BalancedSumCertificates.sumEq_atoms
  all_goals apply base_atoms
  all_goals simp [Formula.AllAtoms]

theorem leafTemplate_eval (v : Nat → Bool) : leafTemplate.beval v=true := by
  rw [leafTemplate,leafFormula,leafEquation_eval]
  cases h0 : v 0 <;> cases h1 : v 1 <;> simp [Formula.beval,BinaryAdder.bit,h0,h1]

def leafTemplateProof : Proof [] [leafTemplate] :=
  TruthTable.prove _ 2 leafTemplate_atoms
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact leafTemplate_eval v)

def leafBudget : Nat := leafTemplateProof.symbols

def leafProof (A B : Formula) : Proof [] [leafFormula A B] :=
  DAG.castProof rfl (by simp [leafTemplate,leafFormula,leafEquation_subst,Formula.subst])
    (leafTemplateProof.subst (fun i => if i=0 then A else B))

theorem leafProof_symbols (A B : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) :
    (leafProof A B).symbols≤K*leafBudget := by
  simp only [leafProof,DAG.castProof_symbols,leafBudget]
  apply Proof.subst_symbols_le _ K hK
  intro i
  split <;> assumption

def formula (r : Nat) (f g : Family r) : Formula :=
  BalancedSumCertificates.sumEq (1+2*r)
    (counter r f) (counter r (complement f)) (counter r g) (counter r (complement g))

def localProof (r : Nat) (f g : Family r) (i : Nat) (hi : i<2^r) :
    Proof [] [leafEquation (extend f i) (extend (complement f) i)
      (extend g i) (extend (complement g) i)] :=
  DAG.castProof rfl (by simp only [extend_below _ i hi,complement,leafFormula])
    (leafProof (f ⟨i,hi⟩) (g ⟨i,hi⟩))

def prove (r : Nat) (f g : Family r) : Proof [] [formula r f g] :=
  GlobalSumConservation.prove r (extend f) (extend (complement f))
    (extend g) (extend (complement g)) (localProof r f g)

theorem complement_bounded {m : Nat} (f : Fin m → Formula) (K : Nat)
    (hK : 1≤K) (hf : ∀ i, (f i).size≤K) : ∀ i, (complement f i).size≤2*K := by
  intro i
  have h := hf i
  change (f i).size+1≤2*K
  omega

theorem prove_symbols (r : Nat) (f g : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K) :
    (prove r f g).symbols≤GlobalSumConservation.budget r (2*K) (K*leafBudget) 0 := by
  apply GlobalSumConservation.prove_symbols r (extend f) (extend (complement f))
    (extend g) (extend (complement g)) (localProof r f g) (2*K) (K*leafBudget) (by omega)
  · intro i _
    have h := extend_bounded f K hK hf i
    omega
  · intro i _
    exact extend_bounded _ (2*K) (by omega) (complement_bounded f K hK hf) i
  · intro i _
    have h := extend_bounded g K hK hg i
    omega
  · intro i _
    exact extend_bounded _ (2*K) (by omega) (complement_bounded g K hK hg) i
  · intro i hi
    simp only [localProof,DAG.castProof_symbols]
    exact leafProof_symbols _ _ K hK (hf ⟨i,hi⟩) (hg ⟨i,hi⟩)

theorem prove_symbols_polynomial (r : Nat) (f g : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K) :
    (prove r f g).symbols≤2^154*(leafBudget+1)*(2^r)^85*K := by
  have hb := GlobalConservationBounds.budget_polynomial r (2*K) (K*leafBudget) 0
  have hs : 2*K+K*leafBudget+0+1≤4*(leafBudget+1)*K := by
    have he : 4*(leafBudget+1)*K=4*(K*leafBudget)+4*K := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      ac_rfl
    rw [he]
    omega
  have h := Nat.mul_le_mul_left (2^152*(2^r)^85) hs
  have he : 2^152*(2^r)^85*(4*(leafBudget+1)*K)=
      2^154*(leafBudget+1)*(2^r)^85*K := by
    rw [show (2^154:Nat)=2^152*4 by decide]
    ac_rfl
  rw [he] at h
  exact Nat.le_trans (prove_symbols r f g K hK hf hg) (Nat.le_trans hb h)

theorem formula_eval (r : Nat) (f g : Family r) (v : Nat → Bool) :
    (formula r f g).beval v=true ↔
      Network.Counting.count (fun i => (f i).beval v)+
        Network.Counting.count (fun i => !((f i).beval v))=
      Network.Counting.count (fun i => (g i).beval v)+
        Network.Counting.count (fun i => !((g i).beval v)) := by
  rw [formula,BalancedSumCertificates.sumEq_eval _ _ _ _ _ v
    (counter_width r _) (counter_width r _) (counter_width r _) (counter_width r _)]
  simp only [FiniteCounting.counter_value,complement,Formula.beval]

end MlkPsim.LK.ComplementCounting
