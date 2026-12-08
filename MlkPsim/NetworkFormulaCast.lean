import MlkPsim.PatersonSeparatorParameters
import MlkPsim.NetworkFormulaUpper

namespace MlkPsim.LK.NetworkFormulaCast
open Network Network.Paterson NetworkFormulaUpper

def pull {m n : Nat} (h : m=n) (F : FormulaWires n) : FormulaWires m := fun i => F (Fin.cast h i)
def pushMask {m n : Nat} (h : m=n) (mask : Fin m → Bool) : Fin n → Bool := fun i => mask (Fin.cast h.symm i)

theorem pull_size {m n : Nat} (h : m=n) (F : FormulaWires n) (K : Nat) (hF : ∀i,(F i).size≤K) :
    ∀i,(pull h F i).size≤K := fun i => hF (Fin.cast h i)

theorem upper_pull {m n : Nat} (h : m=n) (c : Bool) (R k : Nat) (F : FormulaWires n) :
    upper c R k (pull h F)=upper c R k F := by cases h; rfl

theorem masked_run_pull {m n : Nat} (h : m=n) (H : Net m) (c : Bool) (R k : Nat) (mask : Fin m → Bool) (F : FormulaWires n) :
    maskedUpper c R k mask (H.runFormula (pull h F))=
      maskedUpper c R k (pushMask h mask) ((castNet h H).runFormula F) := by cases h; rfl

def lift {m n : Nat} (h : m=n) (H : Net m) (c : Bool) (R k l : Nat) (mask : Fin m → Bool) (F : FormulaWires n)
    (p : Proof [upper c R k (pull h F)] [maskedUpper c R l mask (H.runFormula (pull h F))]) :
    Proof [upper c R k F] [maskedUpper c R l (pushMask h mask) ((castNet h H).runFormula F)] :=
  DAG.castProof (by rw [upper_pull]) (by rw [masked_run_pull]) p

theorem lift_symbols {m n : Nat} (h : m=n) (H : Net m) (c : Bool) (R k l : Nat) (mask : Fin m → Bool) (F : FormulaWires n)
    (p : Proof [upper c R k (pull h F)] [maskedUpper c R l mask (H.runFormula (pull h F))]) :
    (lift h H c R k l mask F p).symbols=p.symbols := by rw [lift,DAG.castProof_symbols]

end MlkPsim.LK.NetworkFormulaCast
