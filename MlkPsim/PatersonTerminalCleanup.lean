import MlkPsim.PatersonStageIteration

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem terminal_root_active (r : Nat) (hr : 8≤r) : active r (meetingTime r) (root r (meetingTime r)) := by
  have h := bottom_active r hr (meetingTime r) (Nat.le_refl _)
  rw [←meetingTime_levels r hr] at h
  exact h

theorem terminal_tag_cases (r : Nat) (hr : 8≤r) (p : StageTag r (meetingTime r)) :
    tagLevel p=0 ∨ tagLevel p=root r (meetingTime r)+1 := by
  by_cases h0 : tagLevel p=0
  · exact Or.inl h0
  · have ha := (tag_active p h0).1
    have he := meetingTime_levels r hr
    exact Or.inr (by have h0' := ha.1; have h1' := ha.2.1; omega)

theorem terminal_root_total (r : Nat) (hr : 8≤r) :
    coldSize r (meetingTime r)+content r (meetingTime r) (root r (meetingTime r))=treeSize r (root r (meetingTime r)) := by
  have ha := terminal_root_active r hr
  have hw := active_width r hr (meetingTime r) (Nat.le_refl _) (root r (meetingTime r)) ha
  have hl := loss_lt_tree r (meetingTime r) (root r (meetingTime r)) (by omega) (active_bottomThreshold _ _ _ ha)
  rw [coldSize,if_pos ha.2.2,content_active r (meetingTime r) _ ha,if_pos (meetingTime_levels r hr),subtree]
  omega

def terminalWidths (r : Nat) (hr : 8≤r) :=
  mergedWidth (rootPairLayer r (meetingTime r) (terminal_root_active r hr)) (stageWidths r (meetingTime r))
def terminalLayout (r : Nat) (hr : 8≤r) : Layout (terminalWidths r hr) (2^r) :=
  (stateLayout r hr (meetingTime r) (Nat.le_refl _)).retag
    (mergingIso (rootPairLayer r (meetingTime r) (terminal_root_active r hr)) (stageWidths r (meetingTime r)))

theorem terminalWidths_bound (r : Nat) (hr : 8≤r) (b : Fin (stageEnumeration r (meetingTime r)).values.length) : terminalWidths r hr b≤450 := by
  rw [terminalWidths,rootPairLayer_mergedWidth]
  let p := (stageEnumeration r (meetingTime r)).read b
  by_cases h0 : tagLevel p=0
  · rw [if_pos h0,terminal_root_total r hr]
    exact Nat.le_of_lt (final_tree_bound r hr)
  · have hR := (terminal_tag_cases r hr p).resolve_left h0
    rw [if_neg h0,if_pos hR]
    exact Nat.zero_le _

def terminalLocal (r : Nat) (hr : 8≤r) (b : Fin (stageEnumeration r (meetingTime r)).values.length) := SelectionSorter.net (terminalWidths r hr b)
theorem terminalLocal_depth (r : Nat) (hr : 8≤r) (b : Fin (stageEnumeration r (meetingTime r)).values.length) :
    (terminalLocal r hr b).depth≤450*450 :=
  Nat.le_trans (SelectionSorter.net_depth _) (Nat.mul_le_mul (terminalWidths_bound r hr b) (terminalWidths_bound r hr b))

def terminalNetwork (r : Nat) (hr : 8≤r) : Net (2^r) := network (terminalLayout r hr) (450*450) (terminalLocal r hr)
theorem terminalNetwork_depth (r : Nat) (hr : 8≤r) : (terminalNetwork r hr).depth=2*(450*450) := network_depth _ _ _
theorem terminalNetwork_run (r : Nat) (hr : 8≤r) (U : Wires (2^r)) (b : Fin (stageEnumeration r (meetingTime r)).values.length) (i : Fin (terminalWidths r hr b)) :
    (terminalNetwork r hr).run U ((terminalLayout r hr).place b i)=
      (terminalLocal r hr b).run (fun j => U ((terminalLayout r hr).place b j)) i :=
  network_run _ _ _ (terminalLocal_depth r hr) U b i
end MlkPsim.Network.Paterson
