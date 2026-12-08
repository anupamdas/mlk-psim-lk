import MlkPsim.PatersonLocalOperations
import MlkPsim.FiniteFiberMass

namespace MlkPsim.Network.Paterson
open DependentParallel

def quad (a b c d : Nat) (s : Fin 4) := if s.val=0 then a else if s.val=1 then b else if s.val=2 then c else d
theorem quad_mass (a b c d : Nat) : ((List.finRange 4).map (quad a b c d)).sum=a+b+c+d := by
  change a+(b+(c+(d+0)))=a+b+c+d
  omega

def outgoingSize {r t : Nat} (p : StageTag r t) (s : Fin 4) :=
  if tagLevel p=0 then
    if root r t<root r (t+1) then
      quad (coldSize r (t+1)) (incomingSize r t (root r (t+1)))
        (coldSize r (t+1)) (incomingSize r t (root r (t+1))) s
    else if (root r t)%2=t%2 then quad (coldSize r t) 0 0 0 s
    else quad (incomingSize r t (root r t)) (coldSize r (t+1)) 0 0 s
  else if root r t<root r (t+1) ∧ tagLevel p=root r t+1 then 0
  else if bottom (t+1)≤tagLevel p-1 then quad (tagWidth p) 0 0 0 s
  else quad (farSize r t (tagLevel p-1)/2) (aboveMass r t (tagLevel p))
    (aboveMass r t (tagLevel p)) (farSize r t (tagLevel p-1)/2) s

theorem content_outgoing (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hNext : d<bottom (t+1)) :
    farSize r t d+2*aboveMass r t (d+1)=content r t d := by
  have hw := active_width r hr t (Nat.le_of_lt ht) d ha
  by_cases hBottom : d=bottom t
  · have hc := child_active r hr t ht d ha hNext
    have hwc := active_width r hr (t+1) (by omega) (d+1) hc
    have hL0 := Nat.le_of_lt (loss_lt_tree r t d (by omega) (active_bottomThreshold r t d ha))
    have hL1 := Nat.le_of_lt (loss_lt_tree r (t+1) (d+1) (by omega) (active_bottomThreshold r (t+1) (d+1) hc))
    rw [aboveMass,if_pos (show bottom t<d+1 by omega),content_active r t d ha,if_pos hBottom]
    exact (far_subtree r t d (by omega) hL0 hL1).symm
  · rw [aboveMass,if_neg (show ¬bottom t<d+1 by have := ha.2.1; omega),content_active r t d ha,if_neg hBottom]
    exact (bag_to_centers r (large_width r hr) t d ha.1).symm

theorem outgoingSize_mass (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) :
    ((List.finRange 4).map (outgoingSize ((stageEnumeration r t).read b))).sum=operationWidths r hr t ht b := by
  let p := (stageEnumeration r t).read b
  change ((List.finRange 4).map (outgoingSize p)).sum=_
  by_cases h0 : tagLevel p=0
  · unfold outgoingSize
    simp only [if_pos h0]
    by_cases h : root r t<root r (t+1)
    · simp only [if_pos h]
      rw [quad_mass,operationWidths_advance r hr t ht h b,if_pos h0]
      have hm := (root_advance_merge r hr t ht h).1
      have hh := root_merge_halves r t (root r t)
      have hs := root_advance_split r hr t h
      omega
    · simp only [if_neg h]
      rw [operationWidths_stable r hr t ht h b]
      change _=tagWidth p
      rw [tagWidth,if_pos h0]
      have hRoot : root r (t+1)=root r t := by have := root_step r (large_width r hr) t; omega
      by_cases hp : (root r t)%2=t%2
      · simp only [if_pos hp]
        rw [quad_mass]
        omega
      · simp only [if_neg hp]
        rw [quad_mass]
        have hs := cold_stable_inactive r hr t hRoot hp
        omega
  · unfold outgoingSize
    simp only [if_neg h0]
    by_cases hR : root r t<root r (t+1) ∧ tagLevel p=root r t+1
    · simp only [if_pos hR]
      rw [operationWidths_advance r hr t ht hR.1 b,if_neg h0,if_pos hR.2]
      change (0+(0+(0+(0+0))))=0
      rfl
    · simp only [if_neg hR]
      rw [operationWidths_bag r hr t ht b h0 hR]
      have ha := (tag_active p h0).1
      by_cases hNext : bottom (t+1)≤tagLevel p-1
      · simp only [if_pos hNext]
        rw [quad_mass]
        change tagWidth p+0+0+0=content r t (tagLevel p-1)
        rw [tagWidth,if_neg h0]
        omega
      · simp only [if_neg hNext]
        rw [quad_mass]
        have hs := content_outgoing r hr t ht (tagLevel p-1) ha (by omega)
        have he := even_double_half (farSize r t (tagLevel p-1)) (farSize_even r t (tagLevel p-1))
        have hp : tagLevel p-1+1=tagLevel p := by omega
        rw [hp] at hs
        change _=content r t (tagLevel p-1)
        omega
end MlkPsim.Network.Paterson
