import MlkPsim.LKSubstitution

/-! Cut composition that uses each supplied closed proof exactly once.
The exact additive cost avoids exponential accounting along an iteration. -/
namespace MlkPsim.LK

def implies (A B : Formula) : Formula := .disj (.neg A) B

def Proof.closeImplication {A B : Formula} (p : Proof [A] [B]) :
    Proof [] [implies A B] := .orR (.neg A) B (.negR A p)

theorem Proof.closeImplication_symbols {A B : Formula} (p : Proof [A] [B]) :
    p.closeImplication.symbols = p.symbols+2*A.size+2*B.size+5 := by
  simp only [closeImplication,Proof.symbols,ctxSize,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Formula.size,implies]
  omega

def Proof.openImplication {A B : Formula} (p : Proof [] [implies A B]) :
    Proof [A] [B] :=
  .cut (implies A B)
    (.weak p (by simp) (by intro x hx; simp_all))
    (.orL (.neg A) B
      (.negL A (.ax A (by simp) (by simp)))
      (.ax B (by simp) (by simp)))

theorem Proof.openImplication_symbols {A B : Formula} (p : Proof [] [implies A B]) :
    p.openImplication.symbols = p.symbols+10*A.size+9*B.size+11 := by
  simp only [openImplication,Proof.symbols,ctxSize,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,implies,Formula.size]
  omega

def Proof.applyClosed {A C : Formula} (rule : Proof [A] [C])
    (p : Proof [] [A]) : Proof [] [C] :=
  .cut A
    (.weak p (by simp) (by intro x hx; simp_all))
    rule

theorem Proof.applyClosed_symbols {A C : Formula} (rule : Proof [A] [C])
    (p : Proof [] [A]) :
    (rule.applyClosed p).symbols = p.symbols+rule.symbols+A.size+2*C.size+2 := by
  simp only [applyClosed,Proof.symbols,ctxSize,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

def Proof.applyClosedTwo {A B C : Formula} (rule : Proof [A,B] [C])
    (p : Proof [] [A]) (q : Proof [] [B]) : Proof [] [C] :=
  .cut A
    (.weak p (by simp) (by intro x hx; simp_all))
    (.cut B
      (.weak q (by simp) (by intro x hx; simp_all))
      (.weak rule (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
        exact hx.elim Or.inr Or.inl) (fun _ hx => hx)))

theorem Proof.applyClosedTwo_symbols {A B C : Formula} (rule : Proof [A,B] [C])
    (p : Proof [] [A]) (q : Proof [] [B]) :
    (rule.applyClosedTwo p q).symbols =
      p.symbols+q.symbols+rule.symbols+4*A.size+2*B.size+5*C.size+5 := by
  simp only [applyClosedTwo,Proof.symbols,ctxSize,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

def Proof.applyUnder {Γ : Context} {A C : Formula} (rule : Proof [A] [C])
    (p : Proof Γ [A]) : Proof Γ [C] :=
  .cut A
    (.weak p (fun _ hx => hx) (by intro x hx; simp_all))
    (.weak rule (by intro x hx; simp_all) (fun _ hx => hx))

theorem Proof.applyUnder_symbols {Γ : Context} {A C : Formula} (rule : Proof [A] [C])
    (p : Proof Γ [A]) :
    (rule.applyUnder p).symbols = p.symbols+rule.symbols+3*ctxSize Γ+2*A.size+3*C.size+3 := by
  simp only [applyUnder,Proof.symbols,ctxSize_cons,ctxSize,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

def Proof.applyUnderTwo {Γ : Context} {A B C : Formula} (rule : Proof [A,B] [C])
    (p : Proof Γ [A]) (q : Proof Γ [B]) : Proof Γ [C] :=
  .cut A
    (.weak p (fun _ hx => hx) (by intro x hx; simp_all))
    (.cut B
      (.weak q (by intro x hx; simp [hx]) (by intro x hx; simp_all))
      (.weak rule (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> simp) (fun _ hx => hx)))

theorem Proof.applyUnderTwo_symbols {Γ : Context} {A B C : Formula}
    (rule : Proof [A,B] [C]) (p : Proof Γ [A]) (q : Proof Γ [B]) :
    (rule.applyUnderTwo p q).symbols = p.symbols+q.symbols+rule.symbols+
      5*ctxSize Γ+4*A.size+2*B.size+5*C.size+5 := by
  simp only [applyUnderTwo,Proof.symbols,ctxSize_cons,ctxSize,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

end MlkPsim.LK
