import MlkPsim.PatersonStageFormula
import MlkPsim.NetworkFormulaCast

namespace MlkPsim.Network.DependentParallel

theorem Layout.merging_fixed_place {B N : Nat} {w : Fin B → Nat} (l : Layout w N) (L : Layer B)
    (b : Fin B) (hb : L.partner b=b) (i : Fin (mergedWidth L w b)) :
    (l.retag (mergingIso L w)).place b i=l.place b ⟨i.val,by
      have h := i.isLt
      simpa only [mergedWidth,if_pos hb] using h⟩ := by
  change l.join (mergeBackward L w ⟨b,i⟩)=l.join _
  unfold mergeBackward
  dsimp only
  rw [dif_pos hb]
end MlkPsim.Network.DependentParallel

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem operationPairing_fixed (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1)) :
    (operationPairing r hr t ht).partner b=b := by
  unfold operationPairing
  split
  · rename_i h
    apply (stageEnumeration r t).read_injective
    rw [rootPairLayer_read]
    simp only [rootPairTag,dif_neg h0,dif_neg (fun he => hR ⟨h,he⟩)]
  · rfl

theorem stageWidths_bag (r t : Nat) (b : Fin (stageEnumeration r t).values.length)
    (h0 : tagLevel ((stageEnumeration r t).read b)≠0) :
    stageWidths r t b=content r t (tagLevel ((stageEnumeration r t).read b)-1) := by
  simp only [stageWidths,tagWidth,if_neg h0]

theorem operationLayout_bag_place (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1))
    (i : Fin (operationWidths r hr t ht b)) :
    (operationLayout r hr t ht).place b i=(stateLayout r hr t (Nat.le_of_lt ht)).place b ⟨i.val,by
      have hi := i.isLt
      have ho := operationWidths_bag r hr t ht b h0 hR
      have hs := stageWidths_bag r t b h0
      omega⟩ :=
  Layout.merging_fixed_place _ _ b (operationPairing_fixed r hr t ht b h0 hR) i

theorem castNet_runFormula {m n : Nat} (h : m=n) (H : Net m) (F : FormulaWires n) (i : Fin n) :
    (castNet h H).runFormula F i=H.runFormula (LK.NetworkFormulaCast.pull h F) (Fin.cast h.symm i) := by
  cases h
  rfl

def stateBagFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (F : FormulaWires (2^r)) : FormulaWires (content r t (tagLevel ((stageEnumeration r t).read b)-1)) :=
  fun i => F ((stateLayout r hr t (Nat.le_of_lt ht)).place b (Fin.cast (stageWidths_bag r t b h0).symm i))

theorem localOperation_bag_runFormula (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1))
    (hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1)) (F : FormulaWires (2^r))
    (i : Fin (operationWidths r hr t ht b)) :
    (localOperation r hr t ht b).runFormula (fun j => F ((operationLayout r hr t ht).place b j)) i=
      (bagSeparator r hr t ht (tagLevel ((stageEnumeration r t).read b)-1)
        (tag_active ((stageEnumeration r t).read b) h0).1 hNext).runFormula (stateBagFamily r hr t ht b h0 F)
        (Fin.cast (operationWidths_bag r hr t ht b h0 hR) i) := by
  rw [localOperation,dif_neg h0,dif_neg hR,dif_pos hNext,castNet_runFormula]
  congr 1
  funext j
  unfold LK.NetworkFormulaCast.pull stateBagFamily
  dsimp only
  rw [operationLayout_bag_place r hr t ht b h0 hR]
  rfl
end MlkPsim.Network.Paterson
