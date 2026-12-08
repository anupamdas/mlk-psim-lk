import MlkPsim.LKClosedComposition

/-! Apply a three-premise arithmetic rule, preserving each supplied tree once. -/
namespace MlkPsim.LK

def Proof.applyClosedThree {A B C D : Formula} (rule : Proof [A,B,C] [D])
    (p : Proof [] [A]) (q : Proof [] [B]) (s : Proof [] [C]) : Proof [] [D] :=
  (Proof.andL A B rule).applyClosedTwo (.andR A B p q) s

theorem Proof.applyClosedThree_symbols {A B C D : Formula} (rule : Proof [A,B,C] [D])
    (p : Proof [] [A]) (q : Proof [] [B]) (s : Proof [] [C]) :
    (rule.applyClosedThree p q s).symbols=
      p.symbols+q.symbols+s.symbols+rule.symbols+
        6*A.size+6*B.size+3*C.size+6*D.size+13 := by
  simp only [applyClosedThree,applyClosedTwo_symbols,Proof.symbols,ctxSize,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Formula.size]
  omega

theorem Proof.applyClosedThree_symbols_le {A B C D : Formula} (rule : Proof [A,B,C] [D])
    (p : Proof [] [A]) (q : Proof [] [B]) (s : Proof [] [C]) :
    (rule.applyClosedThree p q s).symbols≤p.symbols+q.symbols+s.symbols+14*rule.symbols := by
  have h := rule.endSize_le_symbols
  simp only [ctxSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  rw [applyClosedThree_symbols]
  omega

end MlkPsim.LK
