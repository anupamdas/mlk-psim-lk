import MlkPsim.RankCutProjection

namespace MlkPsim.LK.ContextEquivalenceElimination
open RankCutProjectionRow (equivalence)

def implicationRule (A B : Formula) : Proof [BalancedCountingCertificates.implies A B,A] [B] :=
  .orL (.neg A) B (.negL A (.ax A (by simp) (by simp))) (.ax B (by simp) (by simp))
def forwardRule (A B : Formula) : Proof [equivalence A B,A] [B] :=
  .andL (BalancedCountingCertificates.implies A B) (BalancedCountingCertificates.implies B A)
    (.orL (.neg A) B (.negL A (.ax A (by simp) (by simp))) (.ax B (by simp) (by simp)))
def backwardRule (A B : Formula) : Proof [equivalence A B,B] [A] :=
  .andL (BalancedCountingCertificates.implies A B) (BalancedCountingCertificates.implies B A)
    (.weak (implicationRule B A) (by intro F hF; exact List.mem_cons_of_mem _ hF) (fun _ h => h))

theorem forwardRule_symbols (A B : Formula) : (forwardRule A B).symbols≤30*(A.size+B.size+1) := by
  simp only [forwardRule,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,equivalence,BalancedCountingCertificates.implies,Formula.size]
  omega
theorem backwardRule_symbols (A B : Formula) : (backwardRule A B).symbols≤30*(A.size+B.size+1) := by
  simp only [backwardRule,implicationRule,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,equivalence,BalancedCountingCertificates.implies,Formula.size]
  omega

variable {Γ : Context} {A B : Formula}
def under (X : Formula) (p : Proof Γ [equivalence A B]) : Proof (X::Γ) [equivalence A B] :=
  .weak p (by intro F hF; exact List.mem_cons_of_mem _ hF) (fun _ h => h)
def identity (X : Formula) : Proof (X::Γ) [X] := .ax X (by simp) (by simp)
def forward (p : Proof Γ [equivalence A B]) : Proof (A::Γ) [B] :=
  (forwardRule A B).applyUnderTwo (under A p) (identity A)
def backward (p : Proof Γ [equivalence A B]) : Proof (B::Γ) [A] :=
  (backwardRule A B).applyUnderTwo (under B p) (identity B)

theorem forward_symbols (p : Proof Γ [equivalence A B]) : (forward p).symbols≤100*p.symbols := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,equivalence,BalancedCountingCertificates.implies,Formula.size] at hp
  have hr := forwardRule_symbols A B
  have hs := GlobalCounting.applyUnderTwo_symbols_le (forwardRule A B) (under A p) (identity (Γ:=Γ) A)
  change (forward p).symbols≤_ at hs
  simp only [under,identity,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,equivalence,BalancedCountingCertificates.implies,Formula.size] at hs
  omega

theorem backward_symbols (p : Proof Γ [equivalence A B]) : (backward p).symbols≤100*p.symbols := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,equivalence,BalancedCountingCertificates.implies,Formula.size] at hp
  have hr := backwardRule_symbols A B
  have hs := GlobalCounting.applyUnderTwo_symbols_le (backwardRule A B) (under B p) (identity (Γ:=Γ) B)
  change (backward p).symbols≤_ at hs
  simp only [under,identity,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,equivalence,BalancedCountingCertificates.implies,Formula.size] at hs
  omega
end MlkPsim.LK.ContextEquivalenceElimination
