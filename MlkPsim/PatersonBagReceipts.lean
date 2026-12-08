import MlkPsim.PatersonStableColdColumns
import MlkPsim.PatersonKeyMass

namespace MlkPsim.Network.Paterson

def belowBlock (r t d : Nat) := if d<bottom t then
  if bottom (t+1)≤d+1 then content r t (d+1) else farSize r t (d+1) else 0

theorem old_child_active (r : Nat) (hr : 8≤r) (t : Nat) (d : Nat) (ha : active r (t+1) d) (h : d<bottom t) :
    active r t (d+1) := by
  have hR := root_step r (large_width r hr) t
  exact ⟨by have := ha.1; omega,by omega,by have := ha.2.2; omega⟩

theorem twice_belowBlock (r : Nat) (hr : 8≤r) (t d : Nat) (ha : active r (t+1) d) :
    2*belowBlock r t d=belowMass r t d := by
  have hStep := bottom_step t
  have hOldParity := (bottom_bounds t).2.2
  have hNewParity := ha.2.2
  have hD := ha.2.1
  by_cases h : d<bottom t
  · have hc := old_child_active r hr t d ha h
    by_cases hLast : d=bottom (t+1)
    · have hRetreat : bottom (t+1)<bottom t := by omega
      have hChild : d+1=bottom t := by rcases hStep with hStep | hStep <;> omega
      rw [belowBlock,if_pos h,if_pos (show bottom (t+1)≤d+1 by omega),belowMass,if_pos hLast,if_pos hRetreat,
        content_active r t (d+1) hc,if_pos hChild]
    · have hNext : ¬bottom (t+1)≤d+1 := by have := (bottom_bounds (t+1)).2.2; omega
      rw [belowBlock,if_pos h,if_neg hNext,belowMass,if_neg hLast]
  · have hLast : d=bottom (t+1) := by rcases hStep with hStep | hStep <;> omega
    have hGrow : ¬bottom (t+1)<bottom t := by omega
    rw [belowBlock,if_neg h,belowMass,if_pos hLast,if_neg hGrow,Nat.mul_zero]

def aboveKey (r t d i : Nat) : Nat × Nat := if d=root r (t+1) then
  if root r t<root r (t+1) then (0,i/2) else (0,i) else (d,i/2)

theorem next_root_le_old_bottom (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : root r (t+1)≤bottom t := by
  by_cases h : root r t<root r (t+1)
  · have hi := root_advance_internal r hr t ht h
    have hs := (root_advance_active r hr t h).1
    omega
  · rw [stable_root r hr t h]
    exact levels_coherent r hr t (Nat.le_of_lt ht)

theorem aboveMass_root (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) :
    aboveMass r t (root r (t+1))=incomingSize r t (root r (t+1)) := by
  exact if_neg (by have := next_root_le_old_bottom r hr t ht; omega)

theorem aboveKey_valid (r : Nat) (hr : 8≤r) (t : Nat) (d i : Nat) (ha : active r (t+1) d) (hi : i<2^d) :
    tagValid r t (aboveKey r t d i) := by
  by_cases hd : d=root r (t+1)
  · by_cases h : root r t<root r (t+1)
    · have he := (root_advance_active r hr t h).1
      have hPow : 2^d=2^(root r t)*2 := by rw [hd,he,Nat.pow_succ]
      have hb : i/2<2^(root r t) := by omega
      simp only [aboveKey,if_pos hd,if_pos h,tagValid,↓reduceIte]
      exact hb
    · have he := stable_root r hr t h
      have hb : i<2^(root r t) := by simpa only [hd,he] using hi
      simpa only [aboveKey,if_pos hd,if_neg h,tagValid,↓reduceIte] using hb
  · have hR := root_step r (large_width r hr) t
    have hStep := bottom_step t
    have hd0 : d≠0 := by have := ha.1; omega
    have hp : active r t (d-1) := ⟨by have := ha.1; omega,by have := ha.2.1; rcases hStep with hs | hs <;> omega,by have := ha.2.2; omega⟩
    have hb : i/2<2^(d-1) := parent_position (by omega) hi
    simpa only [aboveKey,if_neg hd,tagValid,if_neg hd0] using And.intro hp hb

theorem belowKey_valid (r : Nat) (hr : 8≤r) (t d i : Nat) (ha : active r (t+1) d) (hi : i<2^d) (h : d<bottom t) (right : Bool) :
    tagValid r t (d+2,2*i+(if right then 1 else 0)) := by
  have hp := old_child_active r hr t d ha h
  have hb : 2*i+(if right then 1 else 0)<2^(d+1) := by rw [Nat.pow_succ]; cases right <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  have hn : d+2≠0 := by omega
  have he : d+2-1=d+1 := by omega
  simp only [tagValid,if_neg hn,he]
  exact ⟨hp,hb⟩
end MlkPsim.Network.Paterson
