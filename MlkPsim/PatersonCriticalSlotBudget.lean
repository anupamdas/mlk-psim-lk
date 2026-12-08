import MlkPsim.PatersonCriticalFragmentAddress
import MlkPsim.PatersonContentCriticalBudget
import MlkPsim.FiniteUnionUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def criticalSlotAllowance (r t a : Nat) (b : Fin 5) :=
  if b.val=0 then parentOverflowAllowance r t (a-1) else StrangerBudget.budget r t (a+1) 2

theorem criticalAllowance_slot (r t a : Nat) (f : Fin (routingFragments r t).values.length) :
    criticalAllowance r t a f=criticalSlotAllowance r t a (routingCode r t a f) := by
  by_cases h : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=a
  · simp only [criticalAllowance,if_pos h,criticalSlotAllowance,routingCode,sourceCode,if_pos h,Fin.val_zero,↓reduceIte]
  · have hCode : (routingCode r t a f).val≠0 := by
      simp only [routingCode,sourceCode,if_neg h]
      omega
    simp only [criticalAllowance,if_neg h,criticalSlotAllowance,if_neg hCode]

def criticalSlotSum (r t a : Nat) := FiniteUnionUpper.bound (criticalSlotAllowance r t a) (List.finRange 5)

set_option maxRecDepth 4096 in
theorem criticalSlotSum_value (r t a : Nat) : criticalSlotSum r t a=
    parentOverflowAllowance r t (a-1)+4*StrangerBudget.budget r t (a+1) 2 := by
  change _+(_+(_+(_+(_+0))))=_
  simp only [criticalSlotAllowance,show (0:Fin 5).val=0 from rfl,show (1:Fin 5).val=1 from rfl,
    show (2:Fin 5).val=2 from rfl,show (3:Fin 5).val=3 from rfl,show (4:Fin 5).val=4 from rfl,
    show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (3:Nat)≠0 by decide,show (4:Nat)≠0 by decide,↓reduceIte]
  omega

theorem critical_parent_active (r : Nat) (hr : 8≤r) (t a : Nat) (haNext : active r (t+1) a)
    (hDeep : root r (t+1)<a) : active r t (a-1) := by
  have hR := (root_step r (large_width r hr) t).1
  have hB := bottom_step t
  have hp := haNext.2.2
  have hb := haNext.2.1
  exact ⟨by omega,by rcases hB with h | h <;> omega,by omega⟩

theorem criticalSlotSum_le_next (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (a : Nat)
    (haNext : active r (t+1) a) (hDeep : root r (t+1)<a) : criticalSlotSum r t a≤StrangerBudget.budget r (t+1) a 1 := by
  have h := StrangerBudget.critical_content_recurrence r hr t (Nat.le_of_lt ht) (a-1) (critical_parent_active r hr t a haNext hDeep)
  rw [show a-1+2=a+1 by omega,show a-1+1=a by omega] at h
  rw [criticalSlotSum_value]
  unfold parentOverflowAllowance
  omega
end MlkPsim.LK.PatersonRankInvariant
