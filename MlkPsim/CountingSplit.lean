import MlkPsim.CountingMasks
import MlkPsim.GlobalSumConservation

/-!
Actual ordinary-LK decomposition of a patched array into its two selected
positions and their complement. The only leaf truth tables use one atom.
The global assembly is the balanced four-counter conservation construction.
-/
namespace MlkPsim.LK.CountingSplit
open BalancedCarrySave GlobalSumConservation CountingMasks

/-- At a selected position the value belongs to the inside; elsewhere it
belongs to the outside. Both identities use precisely one arbitrary formula. -/
def leafFormula (selected : Bool) (X : Formula) : Formula :=
  if selected then leafEquation X .bot .bot X else leafEquation X .bot X .bot

def leafTemplate (selected : Bool) : Formula := leafFormula selected (.atom 0)

private theorem base_atoms (P : Nat → Prop) (X : Formula) (hX : X.AllAtoms P) :
    PairAtoms P (base X) := by
  constructor
  · intro F hF
    simp only [base,List.mem_singleton] at hF
    subst F
    exact hX
  · intro F hF
    simp only [base,List.mem_singleton] at hF
    subst F
    trivial

private theorem leafEquation_atoms (P : Nat → Prop) (A B C D : Formula)
    (hA : A.AllAtoms P) (hB : B.AllAtoms P) (hC : C.AllAtoms P) (hD : D.AllAtoms P) :
    (leafEquation A B C D).AllAtoms P :=
  BalancedSumCertificates.sumEq_atoms P 1 _ _ _ _
    (base_atoms P A hA) (base_atoms P B hB) (base_atoms P C hC) (base_atoms P D hD)

theorem leafTemplate_atoms (selected : Bool) :
    (leafTemplate selected).AllAtoms (fun i => i<1) := by
  cases selected <;> apply leafEquation_atoms <;> simp [Formula.AllAtoms]

theorem leafTemplate_eval (selected : Bool) (v : Nat → Bool) :
    (leafTemplate selected).beval v=true := by
  cases selected <;> simp only [leafTemplate,leafFormula,Bool.false_eq_true,↓reduceIte]
  · rw [leafEquation_eval]
  · rw [leafEquation_eval]
    simp [Formula.beval,BinaryAdder.bit]

/-- A concrete one-atom ordinary-LK proof, before formula substitution. -/
def leafTemplateProof (selected : Bool) : Proof [] [leafTemplate selected] :=
  TruthTable.prove _ 1 (leafTemplate_atoms selected)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact leafTemplate_eval selected v)

/-- A closed natural constant, independent of input arity and formula size. -/
def splitLeafBudget : Nat := (leafTemplateProof false).symbols+(leafTemplateProof true).symbols

theorem leafTemplateProof_symbols (selected : Bool) :
    (leafTemplateProof selected).symbols≤splitLeafBudget := by
  cases selected <;> unfold splitLeafBudget <;> omega

theorem leafFormula_subst (selected : Bool) (X : Formula) (σ : Nat → Formula) :
    (leafFormula selected X).subst σ=leafFormula selected (X.subst σ) := by
  cases selected <;> simp only [leafFormula,Bool.false_eq_true,↓reduceIte,
    leafEquation_subst,Formula.subst]

/-- Substitute an arbitrary formula into a proof whose alphabet has one atom. -/
def leafProof (selected : Bool) (X : Formula) : Proof [] [leafFormula selected X] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,leafTemplate,
    leafFormula_subst,Formula.subst])
    ((leafTemplateProof selected).subst (fun _ => X))

theorem leafProof_symbols (selected : Bool) (X : Formula) (K : Nat)
    (hK : 1≤K) (hX : X.size≤K) :
    (leafProof selected X).symbols≤K*splitLeafBudget := by
  simp only [leafProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (fun _ => hX) _)
    (Nat.mul_le_mul_left K (leafTemplateProof_symbols selected))

/-- The pointwise partition identity, respecting the priority of the first index
when the two indices coincide. -/
def localProof (i j : Nat) (f : Nat → Formula) (A B : Formula) (k : Nat) :
    Proof [] [leafEquation (patch i j f A B k) .bot (outside i j f k) (inside i j A B k)] :=
  if hi : k=i then
    DAG.castProof rfl (by simp [patch,outside,inside,hi,leafFormula]) (leafProof true A)
  else if hj : k=j then
    DAG.castProof rfl (by simp_all [patch,outside,inside,leafFormula]) (leafProof true B)
  else
    DAG.castProof rfl (by simp [patch,outside,inside,hi,hj,leafFormula]) (leafProof false (f k))

theorem localProof_symbols (i j : Nat) (f : Nat → Formula) (A B : Formula) (k K : Nat)
    (hK : 1≤K) (hf : (f k).size≤K) (hA : A.size≤K) (hB : B.size≤K) :
    (localProof i j f A B k).symbols≤K*splitLeafBudget := by
  unfold localProof
  split
  · simpa only [DAG.castProof_symbols] using leafProof_symbols true A K hK hA
  · split
    · simpa only [DAG.castProof_symbols] using leafProof_symbols true B K hK hB
    · simpa only [DAG.castProof_symbols] using leafProof_symbols false (f k) K hK hf

/-- Complete global count decomposition, with no distinctness or index bounds
required for the selected positions. -/
def split (r i j : Nat) (f : Nat → Formula) (A B : Formula) :
    Proof [] [equation r (patch i j f A B) (fun _ => .bot)
      (outside i j f) (inside i j A B)] :=
  GlobalSumConservation.prove r (patch i j f A B) (fun _ => .bot)
    (outside i j f) (inside i j A B) (fun k _ => localProof i j f A B k)

theorem split_symbols (r i j : Nat) (f : Nat → Formula) (A B : Formula)
    (K : Nat) (hK : 1≤K) (hf : ∀ k, k<2^r → (f k).size≤K)
    (hA : A.size≤K) (hB : B.size≤K) :
    (split r i j f A B).symbols≤GlobalSumConservation.budget r K (K*splitLeafBudget) 0 := by
  apply GlobalSumConservation.prove_symbols r (patch i j f A B) (fun _ => .bot)
    (outside i j f) (inside i j A B) (fun k _ => localProof i j f A B k) K (K*splitLeafBudget) hK
  · exact patch_bounded i j (2^r) f A B K hf hA hB
  · exact fun _ _ => hK
  · exact outside_bounded i j (2^r) f K hK hf
  · exact fun k _ => inside_bounded i j A B K hK hA hB k
  · exact fun k hk => localProof_symbols i j f A B k K hK (hf k hk) hA hB

end MlkPsim.LK.CountingSplit
