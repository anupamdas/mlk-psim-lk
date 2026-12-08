import MlkPsim.WeightedMonotonicity
import MlkPsim.EdgeExpansionEncoding

/-! Four-atom local boundary rounding, lifted later over actual graph ports. -/
namespace MlkPsim.LK.LocalBoundaryRounding
open CarrySave BalancedCarrySave BalancedCountingCertificates PermutationCounting CountingEquality

def mismatch (A B : Formula) := Formula.disj (.conj A (.neg B)) (.conj (.neg A) B)
def left (A B : Formula) : Family 2 := fun i => if i.val=0 then .conj A (.neg B) else .bot
def right (A B C D : Formula) : Family 2 := fun i =>
  if i.val=0 then .conj C (.neg D) else if i.val=1 then mismatch A C else if i.val=2 then mismatch B D else .bot

def formula (A B C D : Formula) := pairLe 5 (counter 2 (left A B)) (counter 2 (right A B C D))
def template := formula (.atom 0) (.atom 1) (.atom 2) (.atom 3)

theorem left_value (A B : Formula) (v : Nat → Bool) :
    pairValue v (counter 2 (left A B))=Network.Counting.bit (A.beval v && !B.beval v) := by
  rw [FiniteCounting.counter_value]
  simp [left,Network.Counting.count,Network.Counting.sum,Formula.beval,Network.Counting.bit]
  rfl

theorem right_value (A B C D : Formula) (v : Nat → Bool) :
    pairValue v (counter 2 (right A B C D))=Network.Counting.bit (C.beval v && !D.beval v)+
      Network.Counting.bit ((mismatch A C).beval v)+Network.Counting.bit ((mismatch B D).beval v) := by
  rw [FiniteCounting.counter_value]
  simp [right,Network.Counting.count,Network.Counting.sum,Formula.beval,Network.Counting.bit,Nat.add_assoc]
  rfl

theorem template_eval (v : Nat → Bool) : template.beval v=true := by
  rw [template,formula,BalancedCountingCertificates.pairLe_eval 5 _ _ v (counter_width 2 _) (counter_width 2 _),left_value,right_value]
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    simp [mismatch,Formula.beval,h0,h1,h2,h3,Network.Counting.bit]

theorem template_atoms : template.AllAtoms (fun i => i<4) := by
  apply pairLe_atoms
  · apply EdgeExpansionEncoding.counter_atoms
    intro i
    unfold left
    split <;> simp [Formula.AllAtoms]
  · apply EdgeExpansionEncoding.counter_atoms
    intro i
    unfold right
    split
    · simp [Formula.AllAtoms]
    · split
      · simp [mismatch,Formula.AllAtoms]
      · split <;> simp [mismatch,Formula.AllAtoms]

def templateProof : Proof [] [template] := tautology template 4 template_atoms template_eval
def leafBudget := templateProof.symbols

def σ (A B C D : Formula) (i : Nat) := if i=0 then A else if i=1 then B else if i=2 then C else D

theorem left_subst (τ : Nat → Formula) (A B : Formula) :
    (fun i => (left A B i).subst τ)=left (A.subst τ) (B.subst τ) := by
  funext i; unfold left; split <;> rfl

theorem right_subst (τ : Nat → Formula) (A B C D : Formula) :
    (fun i => (right A B C D i).subst τ)=right (A.subst τ) (B.subst τ) (C.subst τ) (D.subst τ) := by
  funext i; unfold right; split
  · rfl
  · split
    · rfl
    · split <;> rfl

def prove (A B C D : Formula) : Proof [] [formula A B C D] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,formula,pairLe_subst,EdgeExpansionEncoding.counter_subst,left_subst,right_subst]
    simp [Formula.subst,σ]) (templateProof.subst (σ A B C D))

theorem prove_symbols (A B C D : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) (hC : C.size≤K) (hD : D.size≤K) :
    (prove A B C D).symbols≤K*leafBudget := by
  simp only [prove,DAG.castProof_symbols]
  exact Proof.subst_symbols_le _ K hK (by intro i; unfold σ; split; exact hA; split; exact hB; split <;> assumption) _

theorem left_size (A B : Formula) (K : Nat) (hK : 1≤K) (hA : A.size≤K) (hB : B.size≤K) (i) :
    (left A B i).size≤9*K := by unfold left; split <;> simp only [Formula.size] <;> omega

theorem right_size (A B C D : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) (hC : C.size≤K) (hD : D.size≤K) (i) :
    (right A B C D i).size≤9*K := by
  unfold right
  split
  · simp only [Formula.size]; omega
  · split
    · simp only [mismatch,Formula.size]; omega
    · split <;> simp only [mismatch,Formula.size] <;> omega

-- Keep elaboration from evaluating the fixed complete local proof tree.
attribute [irreducible] leafBudget

end MlkPsim.LK.LocalBoundaryRounding
