import MlkPsim.PatersonBagRowAbove

namespace MlkPsim.Network.Paterson

theorem aboveKey_level (r t d i : Nat) : (aboveKey r t d i).1=0 ∨ (aboveKey r t d i).1=d := by
  unfold aboveKey
  split
  · split <;> exact Or.inl rfl
  · exact Or.inr rfl

theorem rowMass_cold_into_bag (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (p : StageTag r t) (h0 : tagLevel p=0) (i : Nat) :
    rowMass r t p (d+1,i)=if p.val=aboveKey r t d i then aboveMass r t d else 0 := by
  have hv : p.val=(0,tagPosition p) := Prod.ext h0 rfl
  by_cases hd : d=root r (t+1)
  · subst d
    rw [aboveMass_root r hr t ht]
    unfold rowMass
    rw [sum_four]
    by_cases h : root r t<root r (t+1)
    · have hi := split_indicator (tagPosition p) i (incomingSize r t (root r (t+1)))
      simpa [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,
        outgoingKey,outgoingSize,h0,h,quad,hv,aboveKey] using hi
    · have hRoot := stable_root r hr t h
      have hp : ¬(root r t)%2=t%2 := by have := ha.2.2; omega
      simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,
        outgoingKey,outgoingSize,h0,h,hp,hRoot,quad,hv,aboveKey]
  · have hGreater : root r (t+1)<d := by have := ha.1; omega
    have hd0 : d≠0 := by omega
    have hR := root_step r (large_width r hr) t
    have hOld : root r t≠d := by omega
    have hNew : root r (t+1)≠d := by omega
    unfold rowMass
    rw [sum_four]
    simp only [aboveKey,if_neg hd]
    have hPair : p.val≠(d,i/2) := by intro he; have := congrArg Prod.fst he; change tagLevel p=d at this; omega
    rw [if_neg hPair]
    by_cases h : root r t<root r (t+1)
    · simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,
        outgoingKey,outgoingSize,h0,h,quad,hNew,hd0]
    · by_cases hp : (root r t)%2=t%2
      all_goals simp [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,
        outgoingKey,outgoingSize,h0,h,hp,quad,hOld,hd0]
end MlkPsim.Network.Paterson
