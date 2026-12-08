import MlkPsim.OccurrenceTailStepCertificates
import MlkPsim.PrefixCounterUpdate

namespace MlkPsim.LK.OccurrenceTailCertificates
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates
open OccurrenceTailInvariant OccurrenceTailStepSyntax
variable {n : Nat}

def family (r k : Nat) (F : Fin n → Formula) (i : Fin n) :=
  selected (1+2*r) k (PrefixCounterUpdate.counter r i.val F) (F i)
def formula (r k : Nat) (F : Fin n → Formula) (i : Nat) :=
  invariant (1+2*r) k (PrefixCounterUpdate.counter r i F) (PrefixCounterUpdate.counter r i (family r k F))

theorem counter_zero (r : Nat) (F : Fin n → Formula) : PrefixCounterUpdate.counter r 0 F=FiniteMaskPartition.zero r := by
  unfold PrefixCounterUpdate.counter FinitePaddedCounting.counter
  have h : PermutationCounting.extend (PrefixCounterUpdate.initial 0 F)=(fun _ => Formula.bot) := by
    funext j
    unfold PermutationCounting.extend
    split
    · simp only [PrefixCounterUpdate.initial,Nat.not_lt_zero,↓reduceIte]
    · rfl
  rw [h]
  rfl

def initialFormula (r k : Nat) := invariant (1+2*r) k (FiniteMaskPartition.zero r) (FiniteMaskPartition.zero r)
theorem initialFormula_atoms (r k : Nat) : (initialFormula r k).AllAtoms (fun i => i<0) :=
  invariant_atoms _ _ _ _ _ (build_atoms _ _ _ (by intro _ _; exact True.intro))
    (build_atoms _ _ _ (by intro _ _; exact True.intro))
theorem initialFormula_eval (r k : Nat) (hk : k<2^(1+2*r)) (v : Nat → Bool) : (initialFormula r k).beval v=true := by
  apply (invariant_eval (1+2*r) k _ _ v hk (build_width _ _) (build_width _ _)).mpr
  have h : pairValue v (build r (fun _ => .bot))=0 := CounterPaddingStructure.zero_value r v
  rw [h,Nat.min_zero]

def initialProof (r k : Nat) (hk : k<2^(1+2*r)) : Proof [] [initialFormula r k] :=
  tautology _ 0 (initialFormula_atoms r k) (initialFormula_eval r k hk)
def baseProof (r k : Nat) (hk : k<2^(1+2*r)) (F : Fin n → Formula) : Proof [] [formula r k F 0] :=
  DAG.castProof rfl (by rw [formula,counter_zero,counter_zero]; rfl) (initialProof r k hk)

def transitionRule (r k : Nat) (hk : k<2^(1+2*r)) (i : Fin n) (F : Fin n → Formula) :
    Proof [formula r k F i.val,
      update (1+2*r) (PrefixCounterUpdate.counter r i.val F) (PrefixCounterUpdate.counter r (i.val+1) F) (FiniteMaskPartition.zero r) (F i),
      update (1+2*r) (PrefixCounterUpdate.counter r i.val (family r k F)) (PrefixCounterUpdate.counter r (i.val+1) (family r k F))
        (FiniteMaskPartition.zero r) (family r k F i)] [formula r k F (i.val+1)] :=
  OccurrenceTailStepCertificates.rule (1+2*r) k (by omega) hk _ _ _ _ _ (F i)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (build_width _ _)

def prove (r k : Nat) (hn : n≤2^r) (hk : k<2^(1+2*r)) (F : Fin n → Formula) :
    (i : Nat) → i≤n → Proof [] [formula r k F i]
  | 0,_ => baseProof r k hk F
  | i+1,hi =>
    let a : Fin n := ⟨i,by omega⟩
    (transitionRule r k hk a F).applyClosedThree
      (prove r k hn hk F i (by omega)) (PrefixCounterUpdate.prove r hn a F) (PrefixCounterUpdate.prove r hn a (family r k F))

theorem counter_full (r : Nat) (F : Fin n → Formula) : PrefixCounterUpdate.counter r n F=FinitePaddedCounting.counter r F := by
  unfold PrefixCounterUpdate.counter
  have h : PrefixCounterUpdate.initial n F=F := by
    funext j
    exact if_pos j.isLt
  rw [h]

def total (r k : Nat) (hn : n≤2^r) (hk : k<2^(1+2*r)) (F : Fin n → Formula) :
    Proof [] [invariant (1+2*r) k (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter r (family r k F))] :=
  DAG.castProof rfl (by rw [formula,counter_full,counter_full]) (prove r k hn hk F n (Nat.le_refl _))
end MlkPsim.LK.OccurrenceTailCertificates
