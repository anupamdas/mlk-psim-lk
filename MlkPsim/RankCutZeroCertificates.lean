import MlkPsim.WordZeroThreshold
import MlkPsim.NetworkFormulaRun

namespace MlkPsim.LK.RankCutZeroCertificates
open Network CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedSumCertificates
open RankCutSyntax
variable {n : Nat}

def join (A B C : Formula) := Formula.disj (.conj (.neg A) B) (.conj A C)
def template := implies2 (.atom 1) (.atom 2) (join (.atom 0) (.atom 1) (.atom 2))
theorem template_atoms : template.AllAtoms (fun i => i<3) := by
  have h0 : (Formula.atom 0).AllAtoms (fun i => i<3) := by change 0<3; decide
  have h1 : (Formula.atom 1).AllAtoms (fun i => i<3) := by change 1<3; decide
  have h2 : (Formula.atom 2).AllAtoms (fun i => i<3) := by change 2<3; decide
  exact ⟨⟨h1,h2⟩,⟨⟨h0,h1⟩,⟨h0,h2⟩⟩⟩
theorem template_eval (v : Nat → Bool) : template.beval v=true := by
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [template,join,implies2,BalancedCountingCertificates.implies,Formula.beval,h0,h1,h2]
def templateProof := tautology template 3 template_atoms template_eval
def atomicRule := useImp2 _ _ _ templateProof
def joinBudget := atomicRule.symbols
attribute [local irreducible] joinBudget

def substitution (A B C : Formula) (j : Nat) := if j=0 then A else if j=1 then B else C

def rule (A B C : Formula) : Proof [B,C] [join A B C] :=
  DAG.castProof (by simp [Formula.subst,substitution]) (by simp [join,Formula.subst,substitution]) (atomicRule.subst (substitution A B C))
theorem rule_symbols (A B C : Formula) (M : Nat) (hM : 1≤M) (hA : A.size≤M) (hB : B.size≤M) (hC : C.size≤M) :
    (rule A B C).symbols≤M*joinBudget := by
  simp only [rule,DAG.castProof_symbols]
  unfold joinBudget
  change _≤M*atomicRule.symbols
  exact Proof.subst_symbols_le _ M hM (by intro j; unfold substitution; split; exact hA; split; exact hB; exact hC) _

def zeroProof (r : Nat) (F : FormulaWires n) (i : Fin n) : Proof [] [zeroThreshold r 0 F i] :=
  WordZeroThreshold.prove ((1+2*r)+1) (add (1+2*r) (zeroPrefix r i.val F).1 (zeroPrefix r i.val F).2)
def oneProof (r : Nat) (F : FormulaWires n) (i : Fin n) : Proof [] [oneThreshold r 0 F i] :=
  WordZeroThreshold.prove ((1+2*r)+2) (sumWord (1+2*r) (totalZero r F) (PrefixCounterUpdate.counter r i.val F))
def prove (r : Nat) (F : FormulaWires n) (i : Fin n) : Proof [] [family r 0 F i] :=
  (rule (F i) (zeroThreshold r 0 F i) (oneThreshold r 0 F i)).applyClosedTwo (zeroProof r F i) (oneProof r F i)

def zeroFactor (r : Nat) := 2*(2^r)^10*26^((1+2*r)+1)*WordZeroThreshold.proofBudget ((1+2*r)+1)
def oneFactor (r : Nat) := 2*(2^r)^10*26^(2*(1+2*r)+3)*WordZeroThreshold.proofBudget ((1+2*r)+2)
def coefficient (r : Nat) := zeroFactor r+oneFactor r+6*RankCutSyntax.coefficient r*joinBudget

theorem thresholdProof_symbols (r K : Nat) (F : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i : Fin n) :
    (zeroProof r F i).symbols≤zeroFactor r*K ∧ (oneProof r F i).symbols≤oneFactor r*K := by
  let M := (2^r)^10*(2*K)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) (by omega)
  have hz := zeroPrefix_bounded r i.val K F hK hF
  have h0 := WordZeroThreshold.prove_symbols ((1+2*r)+1) (26^((1+2*r)+1)*M) _
    (Nat.mul_pos (Nat.pow_pos (by decide)) hM) (add_bounded (1+2*r) _ _ M hM hz.1 hz.2)
  have h1 := WordZeroThreshold.prove_symbols ((1+2*r)+2) (26^(2*(1+2*r)+3)*M) _
    (Nat.mul_pos (Nat.pow_pos (by decide)) hM)
    (sumWord_bounded (1+2*r) M _ _ hM (totalZero_bounded r K F hK hF) (onePrefix_bounded r i.val K F hK hF))
  change (zeroProof r F i).symbols≤_ at h0
  change (oneProof r F i).symbols≤_ at h1
  constructor
  · apply Nat.le_trans h0
    exact Nat.le_of_eq (by dsimp only [M,zeroFactor]; ac_rfl)
  · apply Nat.le_trans h1
    exact Nat.le_of_eq (by dsimp only [M,oneFactor]; ac_rfl)

theorem prove_symbols (r K : Nat) (F : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i : Fin n) :
    (prove r F i).symbols≤coefficient r*K := by
  have hC : 1≤RankCutSyntax.coefficient r := by unfold RankCutSyntax.coefficient; omega
  let S := RankCutSyntax.coefficient r*K
  have hS : 1≤S := Nat.mul_pos hC hK
  have hKS : K≤S := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K hC
  have hz := zeroThreshold_size r 0 K F hK hF i
  have ho := oneThreshold_size r 0 K F hK hF i
  have hZ : (zeroThreshold r 0 F i).size≤S := Nat.le_trans hz (Nat.mul_le_mul_right K (by unfold RankCutSyntax.coefficient; omega))
  have hO : (oneThreshold r 0 F i).size≤S := Nat.le_trans ho (Nat.mul_le_mul_right K (by unfold RankCutSyntax.coefficient; omega))
  have hRule := rule_symbols (F i) _ _ S hS (Nat.le_trans (hF i) hKS) hZ hO
  have hThreshold := thresholdProof_symbols r K F hK hF i
  have hs := PermutationCounting.applyClosedTwo_symbols_le (rule (F i) (zeroThreshold r 0 F i) (oneThreshold r 0 F i)) (zeroProof r F i) (oneProof r F i)
  change (prove r F i).symbols≤_ at hs
  dsimp only [S,coefficient] at *
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm K joinBudget] at hRule ⊢
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n K (F : FormulaWires n),1≤K → (∀i,(F i).size≤K) →
    ∀i,(prove r F i).symbols≤C*(2^r)^d*K := by
  have hg : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,zeroFactor,oneFactor,RankCutSyntax.coefficient,RankCutSyntax.zeroCoefficient,
      RankCutSyntax.oneCoefficient,OccurrenceTailInvariant.thresholdBudget,WordZeroThreshold.proofBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n K F hK hF i
  exact Nat.le_trans (prove_symbols r K F hK hF i)
    (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.RankCutZeroCertificates
