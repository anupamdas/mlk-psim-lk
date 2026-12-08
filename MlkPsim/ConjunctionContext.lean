import MlkPsim.ContextConjunction
import MlkPsim.RankCutMonotonicity

namespace MlkPsim.LK.ConjunctionContext

def left {A C : Formula} (B : Formula) (p : Proof [A] [C]) : Proof [Formula.conj A B] [C] :=
  .andL _ _ (.weak p (by intro a ha; simp only [List.mem_cons,List.mem_nil_iff,false_or,or_false] at ha ⊢; exact Or.inl ha)
    (fun _ ha => ha))
def right {B C : Formula} (A : Formula) (p : Proof [B] [C]) : Proof [Formula.conj A B] [C] :=
  .andL _ _ (.weak p (by intro a ha; simp only [List.mem_cons,List.mem_nil_iff,false_or,or_false] at ha ⊢; exact Or.inr ha)
    (fun _ ha => ha))

theorem left_symbols {A C : Formula} (B : Formula) (p : Proof [A] [C]) :
    (left B p).symbols≤p.symbols+2*((Formula.conj A B).size+C.size+1) := by
  simp only [left,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
  omega

theorem right_symbols {B C : Formula} (A : Formula) (p : Proof [B] [C]) :
    (right A p).symbols≤p.symbols+2*((Formula.conj A B).size+C.size+1) := by
  simp only [right,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
  omega

def first (A B : Formula) : Proof [Formula.conj A B] [A] := left B (RankCutMonotonicity.identity A)
def second (A B : Formula) : Proof [Formula.conj A B] [B] := right A (RankCutMonotonicity.identity B)

theorem first_symbols (A B : Formula) : (first A B).symbols≤6*((Formula.conj A B).size+1) := by
  have h := left_symbols B (RankCutMonotonicity.identity A)
  simp only [first,RankCutMonotonicity.identity_symbols,Formula.size] at h ⊢
  omega

theorem second_symbols (A B : Formula) : (second A B).symbols≤6*((Formula.conj A B).size+1) := by
  have h := right_symbols A (RankCutMonotonicity.identity B)
  simp only [second,RankCutMonotonicity.identity_symbols,Formula.size] at h ⊢
  omega
end MlkPsim.LK.ConjunctionContext
