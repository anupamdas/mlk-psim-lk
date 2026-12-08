import MlkPsim.ComplementCounting
import MlkPsim.FinitePaddedCounting
import MlkPsim.RotationBoundary

/-! Complement partition at arbitrary finite length, with false padding on
both sides. In particular, the total is the finite length, not the counter's
dyadic capacity. -/
namespace MlkPsim.LK.FiniteComplementCertificates
open BalancedCarrySave PermutationCounting GlobalSumConservation ComplementCounting

def zeroFormula : Formula := leafEquation .bot .bot .bot .bot

theorem zeroFormula_atoms : zeroFormula.AllAtoms (fun i => i<0) := by
  apply BalancedSumCertificates.sumEq_atoms
  all_goals constructor
  all_goals intro F hF
  all_goals simp only [base,List.mem_singleton] at hF
  all_goals subst F
  all_goals trivial

theorem zeroFormula_eval (v : Nat → Bool) : zeroFormula.beval v=true := by
  rw [zeroFormula,leafEquation_eval]

def zeroProof : Proof [] [zeroFormula] :=
  CountingEquality.tautology _ 0 zeroFormula_atoms zeroFormula_eval

def leafBudget : Nat := ComplementCounting.leafBudget+zeroProof.symbols

def localProof {m : Nat} (f g : Fin m → Formula) (i : Nat) :
    Proof [] [leafEquation (extend f i) (extend (complement f) i)
      (extend g i) (extend (complement g) i)] :=
  if hi : i<m then
    DAG.castProof rfl (by simp only [extend_below _ i hi,complement,leafFormula])
      (leafProof (f ⟨i,hi⟩) (g ⟨i,hi⟩))
  else
    DAG.castProof rfl (by simp [extend,hi,zeroFormula]) zeroProof

def formula (r : Nat) {m : Nat} (f g : Fin m → Formula) : Formula :=
  equation r (extend f) (extend (complement f)) (extend g) (extend (complement g))

def prove (r : Nat) {m : Nat} (f g : Fin m → Formula) : Proof [] [formula r f g] :=
  GlobalSumConservation.prove r (extend f) (extend (complement f))
    (extend g) (extend (complement g)) (fun i _ => localProof f g i)

theorem localProof_symbols {m : Nat} (f g : Fin m → Formula) (K : Nat) (hK : 1≤K)
    (hf : ∀i, (f i).size≤K) (hg : ∀i, (g i).size≤K) (i : Nat) :
    (localProof f g i).symbols≤K*leafBudget := by
  unfold localProof
  split
  · simp only [DAG.castProof_symbols]
    exact Nat.le_trans (leafProof_symbols _ _ K hK (hf _) (hg _))
      (Nat.mul_le_mul_left K (by unfold leafBudget; omega))
  · simp only [DAG.castProof_symbols]
    have h := Nat.mul_le_mul_right leafBudget hK
    simp only [Nat.one_mul] at h
    exact Nat.le_trans (by unfold leafBudget; omega) h

theorem prove_symbols (r : Nat) {m : Nat} (f g : Fin m → Formula)
    (K : Nat) (hK : 1≤K) (hf : ∀i, (f i).size≤K) (hg : ∀i, (g i).size≤K) :
    (prove r f g).symbols≤2^154*(leafBudget+1)*(2^r)^85*K := by
  have h := GlobalSumConservation.prove_symbols r (extend f) (extend (complement f))
    (extend g) (extend (complement g)) (fun i _ => localProof f g i)
    (2*K) (K*leafBudget) (by omega)
    (fun i _ => Nat.le_trans (extend_bounded f K hK hf i) (by omega))
    (fun i _ => extend_bounded _ (2*K) (by omega) (complement_bounded f K hK hf) i)
    (fun i _ => Nat.le_trans (extend_bounded g K hK hg i) (by omega))
    (fun i _ => extend_bounded _ (2*K) (by omega) (complement_bounded g K hK hg) i)
    (fun i _ => localProof_symbols f g K hK hf hg i)
  have hb := GlobalConservationBounds.budget_polynomial r (2*K) (K*leafBudget) 0
  have hs : 2*K+K*leafBudget+0+1≤4*(leafBudget+1)*K := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
      Nat.mul_comm K leafBudget,Nat.mul_assoc]
    omega
  have hh := Nat.mul_le_mul_left (2^152*(2^r)^85) hs
  have he : 2^152*(2^r)^85*(4*(leafBudget+1)*K)=
      2^154*(leafBudget+1)*(2^r)^85*K := by
    rw [show (2^154:Nat)=2^152*4 by decide]
    ac_rfl
  rw [he] at hh
  exact Nat.le_trans h (Nat.le_trans hb hh)

theorem formula_eval (r : Nat) {m : Nat} (hm : m≤2^r) (f g : Fin m → Formula)
    (v : Nat → Bool) : (formula r f g).beval v=true ↔
      Network.Counting.count (fun i => (f i).beval v)+
        Network.Counting.count (fun i => !((f i).beval v))=
      Network.Counting.count (fun i => (g i).beval v)+
        Network.Counting.count (fun i => !((g i).beval v)) := by
  rw [formula,equation_eval]
  simp only [FinitePaddedCounting.sumRange_extend m (2^r) hm,complement,Formula.beval]

def partition (r : Nat) {m : Nat} (f : Fin m → Formula) : Formula :=
  formula r f (fun _ => .top)

def partitionProof (r : Nat) {m : Nat} (f : Fin m → Formula) : Proof [] [partition r f] :=
  prove r f (fun _ => .top)

theorem partition_eval (r : Nat) {m : Nat} (hm : m≤2^r) (f : Fin m → Formula)
    (v : Nat → Bool) : (partition r f).beval v=true ↔
      Network.Counting.count (fun i => (f i).beval v)+
        Network.Counting.count (fun i => !((f i).beval v))=m := by
  rw [partition,formula_eval r hm]
  rw [Expander.RotationGraph.count_complement (fun _ : Fin m => Formula.top.beval v)]

theorem partitionProof_symbols (r : Nat) {m : Nat} (f : Fin m → Formula)
    (K : Nat) (hK : 1≤K) (hf : ∀i, (f i).size≤K) :
    (partitionProof r f).symbols≤2^154*(leafBudget+1)*(2^r)^85*K :=
  prove_symbols r f (fun _ => .top) K hK hf (fun _ => hK)

end MlkPsim.LK.FiniteComplementCertificates
