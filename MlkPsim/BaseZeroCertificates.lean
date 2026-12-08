import MlkPsim.SingletonCounterCertificates
import MlkPsim.RankCutLowerCase

namespace MlkPsim.LK.BaseZeroCertificates
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedUpperCertificates OccurrenceTailInvariant

theorem value (A : Formula) (v : Nat → Bool) : pairValue v (base A)=BinaryAdder.bit (A.beval v) := by
  simp [base,pairValue,CarrySave.value,Formula.beval,BinaryAdder.bit]

def template (W : Nat) := BalancedCountingCertificates.implies (pairUpper W 0 (base (.atom 0))) (.neg (.atom 0))

theorem template_eval (W : Nat) (hW : 1≤W) (v : Nat → Bool) : (template W).beval v=true := by
  have step (h : (pairUpper W 0 (base (.atom 0))).beval v=true) : (Formula.neg (.atom 0)).beval v=true := by
    have hu := (pairUpper_eval W 0 (base (.atom 0)) v (SingletonCounterCertificates.base_width W hW _)).mp h
    rw [value] at hu
    cases hv : v 0
    · simp only [Formula.beval,hv,Bool.not_false]
    · simp only [Formula.beval,hv,BinaryAdder.bit] at hu
      contradiction
  cases h : (pairUpper W 0 (base (.atom 0))).beval v
  · simp only [template,BalancedCountingCertificates.implies,Formula.beval,h,Bool.not_false,Bool.true_or]
  · change (!(pairUpper W 0 (base (.atom 0))).beval v || (Formula.neg (.atom 0)).beval v)=true
    rw [h,step h]
    rfl

theorem template_atoms (W : Nat) : (template W).AllAtoms (fun i => i<1) := by
  have ha : (Formula.atom 0).AllAtoms (fun i => i<1) := by change 0<1; decide
  exact ⟨pairUpper_atoms _ W 0 (base (.atom 0)) (OccurrenceTailStepSyntax.base_atoms _ _ ha),ha⟩

def formulaBudget (W : Nat) := thresholdBudget W+10
def proofBudget (W : Nat) := truthBudget 1 (formulaBudget W)+12*formulaBudget W

theorem template_size (W : Nat) : (template W).size≤formulaBudget W := by
  have hs := pairUpper_size W 0 1 (base (.atom 0)) (by decide)
    (SingletonCounterCertificates.base_bounded 1 (by decide) (.atom 0) (Nat.le_refl _))
  simp only [Nat.mul_one] at hs
  simp only [template,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  dsimp only [thresholdBudget]
  omega

def templateProof (W : Nat) (hW : 1≤W) := tautology _ 1 (template_atoms W) (template_eval W hW)
def atomicRule (W : Nat) (hW : 1≤W) := useImp _ _ (templateProof W hW)

theorem atomicRule_symbols (W : Nat) (hW : 1≤W) : (atomicRule W hW).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W) (template_eval W hW) (template_size W)
  have hr := useImp_symbols _ _ (templateProof W hW)
  change (templateProof W hW).symbols≤_ at hp
  change (atomicRule W hW).symbols≤_ at hr
  have hs := template_size W
  change (pairUpper W 0 (base (.atom 0))).size+(Formula.neg (.atom 0)).size+2≤formulaBudget W at hs
  unfold proofBudget
  omega

def substitution (A : Formula) (j : Nat) := if j=0 then A else .bot

def rule (W : Nat) (hW : 1≤W) (A : Formula) : Proof [pairUpper W 0 (base A)] [.neg A] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairUpper_subst,substPair,base,List.map_cons,List.map_nil,Formula.subst,substitution,↓reduceIte])
    (by simp only [List.map_cons,List.map_nil,Formula.subst,substitution,↓reduceIte])
    ((atomicRule W hW).subst (substitution A))

theorem rule_symbols (W K : Nat) (hW : 1≤W) (A : Formula) (hK : 1≤K) (hA : A.size≤K) :
    (rule W hW A).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (by intro j; unfold substitution; split; exact hA; exact hK) _)
  exact Nat.mul_le_mul_left K (atomicRule_symbols W hW)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,thresholdBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.BaseZeroCertificates
