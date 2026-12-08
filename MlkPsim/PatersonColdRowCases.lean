import MlkPsim.PatersonFragmentRowMass

namespace MlkPsim.Network.Paterson

theorem rowMass_bag_no_cold {r t : Nat} (p : StageTag r t) (h0 : tagLevel p≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1)) (hD : tagLevel p-1≠root r t) (i : Nat) :
    rowMass r t p (0,i)=0 := by
  have hL : tagLevel p-1≠0 := by have := (tag_active p h0).1.1; omega
  unfold rowMass
  rw [sum_four]
  by_cases hNext : bottom (t+1)≤tagLevel p-1
  all_goals simp only [outgoingKey,outgoingSize,if_neg h0,if_neg hR,hNext,↓reduceIte,parentKey,if_neg hD,
    Prod.mk.injEq,hL,false_and,↓reduceIte,Nat.add_eq_zero_iff,Nat.succ_ne_zero,and_false,quad,
    show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl]
  all_goals simp [hL]

theorem rowMass_cold_stable_inactive {r t : Nat} (h : ¬root r t<root r (t+1)) (hp : ¬(root r t)%2=t%2)
    (p : StageTag r t) (i : Nat) : rowMass r t p (0,i)=if p.val=(0,i) then coldSize r (t+1) else 0 := by
  by_cases h0 : tagLevel p=0
  · have hv : p.val=(0,tagPosition p) := Prod.ext h0 rfl
    unfold rowMass
    rw [sum_four]
    simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,outgoingKey,outgoingSize,h0,h,hp,quad,hv]
  · have hv : p.val≠(0,i) := fun he => h0 (congrArg Prod.fst he)
    rw [if_neg hv]
    have hD : tagLevel p-1≠root r t := by
      intro he
      apply hp
      rw [←he]
      exact (tag_active p h0).1.2.2
    exact rowMass_bag_no_cold p h0 (by simp [h]) hD i

theorem rowMass_cold_stable_active (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (h : ¬root r t<root r (t+1)) (hp : (root r t)%2=t%2) (p : StageTag r t) (i : Nat) :
    rowMass r t p (0,i)=(if p.val=(0,i) then coldSize r t else 0)+
      (if p.val=(root r t+1,i) then farSize r t (root r t) else 0) := by
  by_cases h0 : tagLevel p=0
  · have hv : p.val=(0,tagPosition p) := Prod.ext h0 rfl
    unfold rowMass
    rw [sum_four]
    simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,outgoingKey,outgoingSize,h0,h,hp,quad,hv]
  · have hv : p.val≠(0,i) := fun he => h0 (congrArg Prod.fst he)
    rw [if_neg hv,Nat.zero_add]
    have hR : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1) := by simp [h]
    by_cases hD : tagLevel p-1=root r t
    · have hLev : tagLevel p=root r t+1 := by omega
      have hv' : p.val=(root r t+1,tagPosition p) := Prod.ext hLev rfl
      have hNext : ¬bottom (t+1)≤tagLevel p-1 := by
        have hc := levels_coherent r hr (t+1) (by omega)
        have hb := (bottom_bounds (t+1)).2.2
        have hs := stable_root r hr t h
        omega
      have hNextRoot : ¬bottom (t+1)≤root r t := by omega
      unfold rowMass
      rw [sum_four]
      have he := even_double_half (farSize r t (root r t)) (farSize_even r t (root r t))
      by_cases hi : tagPosition p=i
      all_goals simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,outgoingKey,outgoingSize,h0,h,hR,hNext,hNextRoot,parentKey,hD,quad,hv',hLev,hi]
      omega
    · have hv' : p.val≠(root r t+1,i) := by intro he; have hl := congrArg Prod.fst he; apply hD; change tagLevel p=root r t+1 at hl; omega
      rw [if_neg hv']
      exact rowMass_bag_no_cold p h0 hR hD i
end MlkPsim.Network.Paterson
