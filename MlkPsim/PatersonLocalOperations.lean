import MlkPsim.PatersonOperationLayout
import MlkPsim.SelectionSorterCertificates

set_option maxRecDepth 100000

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem operationWidths_bag (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1)) :
    operationWidths r hr t ht b=content r t (tagLevel ((stageEnumeration r t).read b)-1) := by
  by_cases h : root r t<root r (t+1)
  · rw [operationWidths_advance r hr t ht h b,if_neg h0,if_neg (fun he => hR ⟨h,he⟩)]
    exact if_neg h0
  · rw [operationWidths_stable r hr t ht h b]
    exact if_neg h0

def localOperation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) : Net (operationWidths r hr t ht b) :=
  if h0 : tagLevel ((stageEnumeration r t).read b)=0 then
    if _h : root r t<root r (t+1) then SelectionSorter.net _ else .nil
  else if hR : root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read b)=root r t+1 then .nil
  else if hNext : tagLevel ((stageEnumeration r t).read b)-1<bottom (t+1) then
    castNet (operationWidths_bag r hr t ht b h0 hR).symm
      (bagSeparator r hr t ht (tagLevel ((stageEnumeration r t).read b)-1)
        (tag_active ((stageEnumeration r t).read b) h0).1 hNext)
  else .nil

def localDepth (ratio : Nat) := 168*168+SeparatorNetwork.depthBound 4 ratio

theorem localOperation_depth_bound (D : Nat) (hSort : 168*168≤D) (hSep : SeparatorNetwork.depthBound 4 600≤D) (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) : (localOperation r hr t ht b).depth≤D := by
  unfold localOperation
  split
  · rename_i h0
    split
    · rename_i h
      have hw : operationWidths r hr t ht b≤168 := by
        rw [operationWidths_advance r hr t ht h b,if_pos h0]
        have hm := (root_advance_merge r hr t ht h).2
        omega
      exact Nat.le_trans (SelectionSorter.net_depth _) (Nat.le_trans (Nat.mul_le_mul hw hw) hSort)
    · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · split
      · rw [castNet_depth]
        exact Nat.le_trans (bagSeparator_depth r hr t ht _ _ _) hSep
      · exact Nat.zero_le _

theorem localDepth_sorter (ratio : Nat) : 168*168≤localDepth ratio :=
  Nat.le_add_right _ _
theorem localDepth_separator (ratio : Nat) : SeparatorNetwork.depthBound 4 ratio≤localDepth ratio :=
  Nat.le_add_left _ _
theorem localOperation_depth (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) : (localOperation r hr t ht b).depth≤localDepth 600 :=
  localOperation_depth_bound (localDepth 600) (localDepth_sorter 600) (localDepth_separator 600) r hr t ht b

def operationNetwork (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : Net (2^r) :=
  network (operationLayout r hr t ht) (localDepth 600) (localOperation r hr t ht)
theorem operationNetwork_depth (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) :
    (operationNetwork r hr t ht).depth=2*localDepth 600 :=
  network_depth _ _ _
theorem operationNetwork_run (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (U : Wires (2^r))
    (b : Fin (stageEnumeration r t).values.length) (i : Fin (operationWidths r hr t ht b)) :
    (operationNetwork r hr t ht).run U ((operationLayout r hr t ht).place b i)=
      (localOperation r hr t ht b).run (fun j => U ((operationLayout r hr t ht).place b j)) i :=
  network_run _ _ _ (localOperation_depth r hr t ht) U b i
end MlkPsim.Network.Paterson
