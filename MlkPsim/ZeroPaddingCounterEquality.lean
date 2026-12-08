import MlkPsim.FiniteRotationPadding
import MlkPsim.CounterPointwiseEquality
import MlkPsim.DyadicGrowthAutomation

/-! Actual counter equality when false padding is an arbitrary closed
atom-free false formula. Atomic instantiation keeps input size linear. -/

namespace MlkPsim.LK.ZeroPaddingCounter
open CarrySave BalancedCarrySave CountingEquality PermutationCounting
def padded (r : Nat) {n : Nat} (S : Fin n → Formula) (C : Formula) : Family r :=
  fun i => if hi : i.val<n then S ⟨i.val,hi⟩ else C
def atoms (n : Nat) (i : Fin n) : Formula := .atom i.val
def template (C : Formula) (reverse : Bool) :=
  if reverse then MlkPsim.LK.implies .bot C else MlkPsim.LK.implies C .bot
theorem template_atoms (C : Formula) (hC : C.AllAtoms (fun i => i<0)) (reverse : Bool) :
    (template C reverse).AllAtoms (fun i => i<0) := by
  cases reverse
  · exact ⟨hC,True.intro⟩
  · exact ⟨True.intro,hC⟩
theorem template_eval (C : Formula) (hC : ∀v,C.beval v=false) (reverse : Bool) (v) :
    (template C reverse).beval v=true := by
  cases reverse <;> simp [template,MlkPsim.LK.implies,Formula.beval,hC]
def offProof (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false) (reverse : Bool) :
    Proof [] [template C reverse] := tautology _ 0 (template_atoms C hA reverse) (template_eval C hC reverse)
theorem offProof_symbols (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false) (reverse : Bool) :
    (offProof C hA hC reverse).symbols≤truthBudget 0 (C.size+3) := by
  apply tautology_symbols _ _ _ (template_atoms C hA reverse) (template_eval C hC reverse)
  cases reverse <;> simp [template,MlkPsim.LK.implies,Formula.size] <;> omega
def identity (A : Formula) : Proof [] [MlkPsim.LK.implies A A] :=
  (Proof.ax A (by simp) (by simp)).closeImplication
theorem identity_atom_symbols (i : Nat) : (identity (.atom i)).symbols≤18 := by
  apply Nat.le_trans (GlobalCounting.closeImplication_symbols_le _)
  simp only [Proof.symbols,ctxSize_cons,Formula.size,show ctxSize []=0 from rfl]
  decide
def point (r : Nat) {n : Nat} (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false)
    (reverse : Bool) (i : Nat) (hi : i<2^r) :
    Proof [] [if reverse then MlkPsim.LK.implies (extend (padded r (atoms n) .bot) i) (extend (padded r (atoms n) C) i)
      else MlkPsim.LK.implies (extend (padded r (atoms n) C) i) (extend (padded r (atoms n) .bot) i)] :=
  if hv : i<n then
    DAG.castProof rfl (by simp only [extend_below _ i hi,padded,hv,↓reduceDIte,atoms]; cases reverse <;> rfl) (identity (.atom i))
  else
    DAG.castProof rfl (by simp only [extend_below _ i hi,padded,hv,↓reduceDIte]; cases reverse <;> rfl) (offProof C hA hC reverse)
theorem point_symbols (r : Nat) {n : Nat} (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false)
    (reverse : Bool) (i : Nat) (hi : i<2^r) :
    (@point r n C hA hC reverse i hi).symbols≤18+truthBudget 0 (C.size+3) := by
  unfold point; split
  · simp only [DAG.castProof_symbols]
    exact Nat.le_trans (identity_atom_symbols i) (Nat.le_add_right _ _)
  · simp only [DAG.castProof_symbols]
    exact Nat.le_trans (offProof_symbols C hA hC reverse) (Nat.le_add_left _ _)
def atomicProof (r n : Nat) (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false) :
    Proof [] [PermutationCounting.formula r (padded r (atoms n) C) (padded r (atoms n) .bot)] :=
  CounterPointwiseEquality.prove r _ _ (point r C hA hC false) (point r C hA hC true)
theorem padded_atomic_size (r n : Nat) (C : Formula) (i) : (padded r (atoms n) C i).size≤C.size+1 := by
  unfold padded; split
  · simp only [atoms,Formula.size]; omega
  · omega
theorem atomicProof_symbols (r n : Nat) (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false) :
    (atomicProof r n C hA hC).symbols≤CounterPointwiseEquality.budget r (C.size+1) (18+truthBudget 0 (C.size+3)) := by
  apply CounterPointwiseEquality.prove_symbols r _ _ _ _ _ _ (by omega) (padded_atomic_size r n C)
    (fun i => ?_) (point_symbols r C hA hC false) (point_symbols r C hA hC true)
  unfold padded; split <;> simp only [atoms,Formula.size] <;> omega

theorem constant_subst (C : Formula) (hC : C.AllAtoms (fun i => i<0)) (σ : Nat → Formula) : C.subst σ=C := by
  induction C with
  | atom i => change i<0 at hC; omega
  | bot | top => rfl
  | neg A ih => exact congrArg Formula.neg (ih hC)
  | conj A B ia ib => simp only [Formula.subst,ia hC.1,ib hC.2]
  | disj A B ia ib => simp only [Formula.subst,ia hC.1,ib hC.2]
def substitution {n : Nat} (S : Fin n → Formula) (i : Nat) :=
  if hi : i<n then S ⟨i,hi⟩ else Formula.bot
theorem padded_subst (r : Nat) {n : Nat} (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (S : Fin n → Formula) :
    (fun i => (padded r (atoms n) C i).subst (substitution S))=padded r S C := by
  funext i
  unfold padded; split
  · rename_i hi
    simp only [atoms,Formula.subst,substitution,hi,↓reduceDIte]
  · exact constant_subst C hA _
theorem formula_subst (r : Nat) {n : Nat} (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (S : Fin n → Formula) :
    (PermutationCounting.formula r (padded r (atoms n) C) (padded r (atoms n) .bot)).subst (substitution S)=
      PermutationCounting.formula r (padded r S C) (padded r S .bot) := by
  simp only [PermutationCounting.formula,CountingEquality.pairEq_subst,EdgeExpansionEncoding.counter_subst,
    padded_subst r C hA S,padded_subst r .bot True.intro S]
def prove (r : Nat) {n : Nat} (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false) (S : Fin n → Formula) :
    Proof [] [PermutationCounting.formula r (padded r S C) (padded r S .bot)] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,formula_subst r C hA S])
    ((atomicProof r n C hA hC).subst (substitution S))
theorem prove_symbols (r K : Nat) {n : Nat} (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false)
    (S : Fin n → Formula) (hK : 1≤K) (hS : ∀i,(S i).size≤K) :
    (prove r C hA hC S).symbols≤K*CounterPointwiseEquality.budget r (C.size+1) (18+truthBudget 0 (C.size+3)) := by
  simp only [prove,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i; unfold substitution; split; exact hS _; exact hK) _)
  exact Nat.mul_le_mul_left K (atomicProof_symbols r n C hA hC)
theorem polynomial (C : Formula) (hA : C.AllAtoms (fun i => i<0)) (hC : ∀v,C.beval v=false) : ∃A d : Nat, 1≤A ∧
    ∀r n K (S : Fin n → Formula), 1≤K → (∀i,(S i).size≤K) → (prove r C hA hC S).symbols≤A*(2^r)^d*K := by
  have hp : DyadicGrowth.Bound (fun r _ => CounterPointwiseEquality.budget r (C.size+1) (18+truthBudget 0 (C.size+3))) := by dyadic_growth
  obtain ⟨A,d,hA,h⟩ := DyadicGrowth.polynomial hp
  refine ⟨A,d,hA,?_⟩; intro r n K S hK hS
  have hh := Nat.mul_le_mul_left K (h r 0)
  simp only [Nat.add_zero] at hh
  exact Nat.le_trans (prove_symbols r K C _ hC S hK hS) (by simpa only [Nat.mul_comm K] using hh)
end MlkPsim.LK.ZeroPaddingCounter
