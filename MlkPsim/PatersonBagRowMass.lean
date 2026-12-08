import MlkPsim.PatersonBagRowCold
import MlkPsim.PatersonBagRowOther

namespace MlkPsim.Network.Paterson

theorem key_ne_of_level {r t : Nat} (p : StageTag r t) (key : Nat × Nat) (h : tagLevel p≠key.1) : p.val≠key :=
  fun he => h (congrArg Prod.fst he)

theorem rowMass_bag (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (p : StageTag r t) (i : Nat) :
    rowMass r t p (d+1,i)=(if p.val=aboveKey r t d i then aboveMass r t d else 0)+
      (if p.val=(d+2,2*i) then belowBlock r t d else 0)+(if p.val=(d+2,2*i+1) then belowBlock r t d else 0) := by
  by_cases h0 : tagLevel p=0
  · have hB := key_ne_of_level p (d+2,2*i) (by change tagLevel p≠d+2; omega)
    have hC := key_ne_of_level p (d+2,2*i+1) (by change tagLevel p≠d+2; omega)
    rw [rowMass_cold_into_bag r hr t ht d ha p h0 i,if_neg hB,if_neg hC,Nat.add_zero]
  · by_cases hL : tagLevel p=d+2
    · have hAbove : p.val≠aboveKey r t d i := by
        apply key_ne_of_level
        have hk := aboveKey_level r t d i
        rcases hk with hk | hk <;> omega
      rw [rowMass_bag_below r hr t d ha p hL i,if_neg hAbove,Nat.zero_add]
      have hv : p.val=(d+2,tagPosition p) := Prod.ext hL rfl
      simp only [hv,Prod.mk.injEq,true_and]
      exact children_indicator (tagPosition p) i (belowBlock r t d)
    · have hB := key_ne_of_level p (d+2,2*i) hL
      have hC := key_ne_of_level p (d+2,2*i+1) hL
      rw [if_neg hB,if_neg hC,Nat.add_zero]
      by_cases hA : tagLevel p=d
      · by_cases hd : d=root r (t+1)
        · have hAbove : p.val≠aboveKey r t d i := by
            apply key_ne_of_level
            have hk : (aboveKey r t d i).1=0 := by unfold aboveKey; rw [if_pos hd]; split <;> rfl
            omega
          rw [if_neg hAbove]
          have he := rowMass_bag_root_above_zero r hr t p h0 (by omega) i
          simpa only [←hd] using he
        · have hGreater : root r (t+1)<d := by have := ha.1; omega
          have hv : p.val=(d,tagPosition p) := Prod.ext hA rfl
          simpa only [aboveKey,if_neg hd,hv,Prod.mk.injEq,true_and] using rowMass_bag_above r hr t d ha hGreater p hA i
      · have hAbove : p.val≠aboveKey r t d i := by
          apply key_ne_of_level
          have hk := aboveKey_level r t d i
          rcases hk with hk | hk <;> omega
        rw [if_neg hAbove]
        exact rowMass_bag_other p h0 hA hL i
end MlkPsim.Network.Paterson
