import MlkPsim.GlobalCounting

namespace MlkPsim.LK.ContextImplicationEnds
open BalancedCountingCertificates
variable {Γ : Context} {A B : Formula}

def fromPositive (A : Formula) (p : Proof Γ [B]) : Proof Γ [implies A B] :=
  .orR (.neg A) B (.weak p (fun _ h => h) (by intro F h; simp only [List.mem_singleton] at h; subst F; simp))

def fromNegative (B : Formula) (p : Proof Γ [.neg A]) : Proof Γ [implies A B] :=
  .orR (.neg A) B (.weak p (fun _ h => h) (by intro F h; simp only [List.mem_singleton] at h; subst F; simp))

theorem fromPositive_symbols (A : Formula) (p : Proof Γ [B]) :
    (fromPositive A p).symbols≤20*(p.symbols+A.size+B.size+1) := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp
  simp only [fromPositive,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,implies,Formula.size]
  omega

theorem fromNegative_symbols (B : Formula) (p : Proof Γ [.neg A]) :
    (fromNegative B p).symbols≤20*(p.symbols+A.size+B.size+1) := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size] at hp
  simp only [fromNegative,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,implies,Formula.size]
  omega
theorem useImp_bound (A B : Formula) (p : Proof [] [implies A B]) :
    (useImp A B p).symbols≤20*p.symbols := by
  have he := p.endSize_le_symbols
  have hs := useImp_symbols A B p
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,implies,Formula.size] at he
  omega
end MlkPsim.LK.ContextImplicationEnds
