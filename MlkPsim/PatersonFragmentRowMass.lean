import MlkPsim.PatersonFragmentKeys
import MlkPsim.FinitePointMass

namespace MlkPsim.Network.Paterson
open DependentParallel

def rowMass (r t : Nat) (p : StageTag r t) (key : Nat × Nat) :=
  ((List.finRange 4).map (fun s => if outgoingKey r t p s=key then outgoingSize p s else 0)).sum

theorem sum_four (f : Fin 4 → Nat) : ((List.finRange 4).map f).sum=f 0+f 1+f 2+f 3 := by
  change f 0+(f 1+(f 2+(f 3+0)))=f 0+f 1+f 2+f 3
  omega

theorem outgoingColumn_rows (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (q : StageTag r (t+1)) :
    outgoingColumn r hr t ht q=((stageEnumeration r t).values.map (fun p => rowMass r t p q.val)).sum := by
  simp only [outgoingColumn,rowMass,outgoingTarget_eq_iff]

theorem split_indicator (p i w : Nat) :
    (if 2*p=i then w else 0)+(if 2*p+1=i then w else 0)=if p=i/2 then w else 0 := by
  by_cases h0 : 2*p=i
  · rw [if_pos h0,if_neg (show ¬2*p+1=i by omega),if_pos (show p=i/2 by omega)]
    omega
  · by_cases h1 : 2*p+1=i
    · rw [if_neg h0,if_pos h1,if_pos (show p=i/2 by omega)]
      omega
    · rw [if_neg h0,if_neg h1,if_neg (show ¬p=i/2 by omega)]

theorem rowMass_cold_advance (r : Nat) (_hr : 8≤r) (t : Nat) (h : root r t<root r (t+1)) (p : StageTag r t) (i : Nat) :
    rowMass r t p (0,i)=if p.val=(0,i/2) then coldSize r (t+1) else 0 := by
  unfold rowMass
  rw [sum_four]
  by_cases h0 : tagLevel p=0
  · have hp : p.val=(0,tagPosition p) := Prod.ext h0 rfl
    simp only [outgoingKey,outgoingSize,h0,↓reduceIte,h,quad,show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl,Prod.mk.injEq,true_and,
      Nat.add_eq_zero_iff,Nat.succ_ne_zero,and_false,false_and,↓reduceIte,hp]
    have hi := split_indicator (tagPosition p) i (coldSize r (t+1))
    simpa using hi
  · have hp : p.val≠(0,i/2) := by intro he; have hl := congrArg Prod.fst he; exact h0 hl
    simp only [if_neg hp]
    by_cases hR : root r t<root r (t+1) ∧ tagLevel p=root r t+1
    · simp only [outgoingSize,if_neg h0,if_pos hR]
      simp
    · have hD : tagLevel p-1≠root r t := by intro he; apply hR; exact ⟨h,by omega⟩
      have hL : tagLevel p-1≠0 := by have := (tag_active p h0).1.1; omega
      by_cases hNext : bottom (t+1)≤tagLevel p-1
      all_goals simp only [outgoingKey,outgoingSize,if_neg h0,if_neg hR,hNext,↓reduceIte,parentKey,if_neg hD,
        Prod.mk.injEq,hL,false_and,↓reduceIte,Nat.add_eq_zero_iff,Nat.succ_ne_zero,and_false,quad,show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl]
      all_goals simp [hL]
end MlkPsim.Network.Paterson
