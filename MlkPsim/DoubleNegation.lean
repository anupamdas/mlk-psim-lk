import MlkPsim.PatersonRootBagPointBounds

namespace MlkPsim.LK

def doubleNegRule (A : Formula) : Proof [.neg (.neg A)] [A] :=
  .negL (.neg A) (.negR A (.ax A (by simp) (by simp)))

def doubleNegElim {Γ : Context} {A : Formula} (p : Proof Γ [.neg (.neg A)]) : Proof Γ [A] :=
  (doubleNegRule A).applyUnder p

theorem doubleNegRule_symbols (A : Formula) : (doubleNegRule A).symbols≤10*(A.size+1) := by
  simp only [doubleNegRule,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
  omega

theorem doubleNegElim_symbols {Γ : Context} {A : Formula} (p : Proof Γ [.neg (.neg A)]) :
    (doubleNegElim p).symbols≤50*p.symbols := by
  have hp := p.endSize_le_symbols
  have hR := doubleNegRule_symbols A
  have hs := GlobalCounting.applyUnder_symbols_le (doubleNegRule A) p
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size] at hp
  change (doubleNegElim p).symbols≤_ at hs
  omega
end MlkPsim.LK
