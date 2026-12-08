import MlkPsim.NetworkFormulaRun
import MlkPsim.PatersonStageIteration

namespace MlkPsim.Network

theorem Net.run_toLK_subst {n : Nat} (H : Net n) (U : Wires n) (σ : Nat → LK.Formula) :
    (fun i => ((H.run U i).toLK).subst σ)=H.runFormula (fun i => ((U i).toLK).subst σ) := by
  have h := H.runFormula_subst (fun i => (U i).toLK) σ
  rw [←H.toLK_run U] at h
  exact h

theorem Net.point_runFormula {n m : Nat} (H : Net n) (K : Net m) (i : Fin n) (j : Fin m)
    (g : Fin m → Fin n) (h : ∀U : Wires n,H.run U i=K.run (fun k => U (g k)) j) (F : FormulaWires n) :
    H.runFormula F i=K.runFormula (fun k => F (g k)) j := by
  have he := congrArg (fun A : Form => A.toLK.subst (formulaSubstitution F)) (h (LK.NetworkChopCertificates.atoms n))
  dsimp only at he
  rw [H.atomic_runFormula_subst F i] at he
  have hk := congrFun (K.run_toLK_subst (fun k => LK.NetworkChopCertificates.atoms n (g k)) (formulaSubstitution F)) j
  have hi : (fun k : Fin m => ((LK.NetworkChopCertificates.atoms n (g k)).toLK).subst (formulaSubstitution F))=
      (fun k => F (g k)) := by
    funext k
    simp only [LK.NetworkChopCertificates.atoms,Form.toLK,LK.Formula.subst,formulaSubstitution,(g k).isLt,↓reduceDIte]
  rw [hi] at hk
  exact he.trans hk

theorem Net.then_runFormula {n : Nat} (H K : Net n) (F : FormulaWires n) :
    (H.then K).runFormula F=K.runFormula (H.runFormula F) := by
  induction H generalizing F with
  | nil => rfl
  | layer l H ih => exact ih (l.runFormula F)
  | perm p H ih => exact ih (fun i => F (p.toFun i))

namespace Paterson
open DependentParallel

theorem operationNetwork_runFormula (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (i : Fin (operationWidths r hr t ht b)) :
    (operationNetwork r hr t ht).runFormula F ((operationLayout r hr t ht).place b i)=
      (localOperation r hr t ht b).runFormula (fun j => F ((operationLayout r hr t ht).place b j)) i :=
  Net.point_runFormula _ _ _ _ _ (fun U => operationNetwork_run r hr t ht U b i) F

theorem stageNetwork_local_runFormula (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (i : Fin (routingLength r t f)) :
    (stageNetwork r hr t ht).runFormula F ((routingTargetLayout r hr t ht).place f i)=
      (localOperation r hr t ht ((routingFragments r t).read f).1).runFormula
        (fun j => F ((operationLayout r hr t ht).place ((routingFragments r t).read f).1 j))
        ((rowLayout r hr t ht ((routingFragments r t).read f).1).place ((routingFragments r t).read f).2 ⟨i.val,i.isLt⟩) :=
  Net.point_runFormula _ _ _ _ _ (fun U => stageNetwork_local_run r hr t ht U f i) F

theorem stageIteration_succ_runFormula (r : Nat) (hr : 8≤r) (t : Nat) (ht : t+1≤meetingTime r) (F : FormulaWires (2^r)) :
    (stageIteration r hr (t+1) ht).runFormula F=
      (stageNetwork r hr t (by omega)).runFormula ((stageIteration r hr t (by omega)).runFormula F) :=
  Net.then_runFormula _ _ F
end Paterson
end MlkPsim.Network
