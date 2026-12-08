import MlkPsim.ContextFormulaMonotonicity
import MlkPsim.RankCutLowerCounting

namespace MlkPsim.LK.MirroredRankIntervalLeaf
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates

def inside (A B : Formula) : Formula := .conj A (.neg B)
def leaf (A B : Formula) := GlobalSumConservation.leafEquation (inside A B) (.neg A) (.neg B) .bot

def template := BalancedCountingCertificates.implies (BalancedCountingCertificates.implies (.atom 1) (.atom 0)) (leaf (.atom 0) (.atom 1))
theorem template_eval (v : Nat → Bool) : template.beval v=true := by
  have step : (BalancedCountingCertificates.implies (.atom 1) (.atom 0)).beval v=true →
      (leaf (.atom 0) (.atom 1)).beval v=true := by
    intro h
    apply (GlobalSumConservation.leafEquation_eval _ _ _ _ v).mpr
    cases h0 : v 0 <;> cases h1 : v 1 <;>
      simp_all [BalancedCountingCertificates.implies,inside,Formula.beval,BinaryAdder.bit]
  cases h : (BalancedCountingCertificates.implies (.atom 1) (.atom 0)).beval v
  · change (!(BalancedCountingCertificates.implies (.atom 1) (.atom 0)).beval v || (leaf (.atom 0) (.atom 1)).beval v)=true
    rw [h]
    rfl
  · change (!(BalancedCountingCertificates.implies (.atom 1) (.atom 0)).beval v || (leaf (.atom 0) (.atom 1)).beval v)=true
    rw [h,step h]
    rfl

theorem template_atoms : template.AllAtoms (fun i => i<2) := by
  have h0 : (Formula.atom 0).AllAtoms (fun i => i<2) := by change 0<2; decide
  have h1 : (Formula.atom 1).AllAtoms (fun i => i<2) := by change 1<2; decide
  exact ⟨⟨h1,h0⟩,BalancedSumCertificates.sumEq_atoms _ 1 _ _ _ _
    (OccurrenceTailStepSyntax.base_atoms _ _ (And.intro h0 h1))
    (OccurrenceTailStepSyntax.base_atoms _ _ h0) (OccurrenceTailStepSyntax.base_atoms _ _ h1)
    (OccurrenceTailStepSyntax.base_atoms _ .bot True.intro)⟩

def formulaBudget := 4*GlobalSumConservation.leafSize+6
def proofBudget := truthBudget 2 formulaBudget+12*formulaBudget

theorem template_size : template.size≤formulaBudget := by
  have h := GlobalSumConservation.leafEquation_size (inside (.atom 0) (.atom 1)) (.neg (.atom 0)) (.neg (.atom 1)) .bot 4
    (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide)
  change (leaf (.atom 0) (.atom 1)).size≤_ at h
  simp only [template,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def templateProof := tautology template 2 template_atoms template_eval
def atomicRule := useImp _ _ templateProof

theorem atomicRule_symbols : atomicRule.symbols≤proofBudget := by
  have hp := tautology_symbols _ _ _ template_atoms template_eval template_size
  have hu := useImp_symbols _ _ templateProof
  change templateProof.symbols≤_ at hp
  change atomicRule.symbols≤_ at hu
  have hs := template_size
  change (BalancedCountingCertificates.implies (.atom 1) (.atom 0)).size+(leaf (.atom 0) (.atom 1)).size+2≤formulaBudget at hs
  unfold proofBudget
  omega

def substitution (A B : Formula) (j : Nat) := if j=0 then A else if j=1 then B else .bot

def rule (A B : Formula) : Proof [BalancedCountingCertificates.implies B A] [leaf A B] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,BalancedCountingCertificates.implies,Formula.subst,substitution,show (1:Nat)≠0 by decide,↓reduceIte])
    (by simp only [List.map_cons,List.map_nil,leaf,GlobalSumConservation.leafEquation_subst,inside,Formula.subst,substitution,show (1:Nat)≠0 by decide,↓reduceIte])
    (atomicRule.subst (substitution A B))

theorem rule_symbols (A B : Formula) (M : Nat) (hM : 1≤M) (hA : A.size≤M) (hB : B.size≤M) : (rule A B).symbols≤M*proofBudget := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ M hM (by intro j; unfold substitution; split; exact hA; split; exact hB; exact hM) _)
  exact Nat.mul_le_mul_left M atomicRule_symbols

def prove (A B : Formula) (p : Proof [B] [A]) : Proof [] [leaf A B] := (rule A B).applyUnder p.closeImplication

def coefficient := 6+4*proofBudget

theorem prove_symbols (A B : Formula) (p : Proof [B] [A]) : (prove A B p).symbols≤coefficient*p.symbols := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp
  have hr := rule_symbols A B p.symbols (by omega) (by omega) (by omega)
  have hc := GlobalCounting.closeImplication_symbols_le p
  have hs := GlobalCounting.applyUnder_symbols_le (rule A B) p.closeImplication
  change (prove A B p).symbols≤_ at hs
  simp only [show ctxSize []=0 from rfl,Nat.mul_zero,Nat.add_zero] at hs
  dsimp only [coefficient]
  simp only [Nat.add_mul]
  have he : 4*(p.symbols*proofBudget)=4*proofBudget*p.symbols := by ac_rfl
  omega
end MlkPsim.LK.MirroredRankIntervalLeaf
