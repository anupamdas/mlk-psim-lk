import MlkPsim.RankCutLowerCase

namespace MlkPsim.LK.ContextUnaryClosure

def positive {Γ : Context} {A : Formula} (p : Proof Γ [A]) : Proof (.top::Γ) [A] :=
  .weak p (by intro F h; exact List.mem_cons_of_mem .top h) (fun _ h => h)

def refute {Γ : Context} {A : Formula} (p : Proof Γ [.neg A]) : Proof (A::Γ) [] :=
  .cut (.neg A) (.weak p (by intro F h; exact List.mem_cons_of_mem A h) (fun _ h => h))
    (.negL A (.ax A (by simp) (by simp)))

def negative {Γ : Context} {A : Formula} (p : Proof Γ [.neg A]) : Proof (A::Γ) [.bot] :=
  .weak (refute p) (fun _ h => h) (by intro F h; cases h)

def cutClosedHead {Γ : Context} {A B : Formula} (e : Proof [] [A]) (q : Proof (A::Γ) [B]) : Proof Γ [B] :=
  .cut A (.weak e (by intro F h; cases h) (by intro F h; simp only [List.mem_singleton] at h; subst F; simp)) q

def negateClosedTail {Γ : Context} {A B : Formula} (e : Proof [] [.neg B]) (q : Proof (A::Γ) [B]) : Proof Γ [.neg A] :=
  .negR A (.cut B q (.weak (refute e)
    (by intro F h; simp only [List.mem_singleton] at h; subst F; simp) (by intro F h; cases h)))

theorem positive_symbols {Γ : Context} {A : Formula} (p : Proof Γ [A]) : (positive p).symbols≤4*p.symbols := by
  have h := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at h
  simp only [positive,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
  omega

theorem refute_symbols {Γ : Context} {A : Formula} (p : Proof Γ [.neg A]) : (refute p).symbols≤10*p.symbols := by
  have h := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size] at h
  simp only [refute,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
  omega

theorem negative_symbols {Γ : Context} {A : Formula} (p : Proof Γ [.neg A]) : (negative p).symbols≤20*p.symbols := by
  have h := p.endSize_le_symbols
  have hr := refute_symbols p
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size] at h
  simp only [negative,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
  omega

theorem cutClosedHead_symbols {Γ : Context} {A B : Formula} (e : Proof [] [A]) (q : Proof (A::Γ) [B]) :
    (cutClosedHead e q).symbols≤10*(e.symbols+q.symbols) := by
  have he := e.endSize_le_symbols
  have hq := q.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size] at he hq
  simp only [cutClosedHead,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
  omega

theorem negateClosedTail_symbols {Γ : Context} {A B : Formula} (e : Proof [] [.neg B]) (q : Proof (A::Γ) [B]) :
    (negateClosedTail e q).symbols≤100*(e.symbols+q.symbols) := by
  have he := e.endSize_le_symbols
  have hq := q.endSize_le_symbols
  have hr := refute_symbols e
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size] at he hq
  simp only [negateClosedTail,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
  omega
end MlkPsim.LK.ContextUnaryClosure
