import MlkPsim.PatersonColdColumns
import MlkPsim.PatersonColdRowCases

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem outgoingColumn_cold_stable_inactive (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (h : ¬root r t<root r (t+1)) (hp : ¬(root r t)%2=t%2) (i : Fin (2^(root r (t+1)))) :
    outgoingColumn r hr t ht (coldTag r (t+1) i)=coldSize r (t+1) := by
  have hPow : 2^(root r (t+1))=2^(root r t) := congrArg (fun d => 2^d) (stable_root r hr t h)
  have hb : i.val<2^(root r t) := by have := i.isLt; omega
  let p := coldTag r t ⟨i.val,hb⟩
  rw [outgoingColumn_rows]
  have hmap : ((stageEnumeration r t).values.map (fun q => rowMass r t q (coldTag r (t+1) i).val))=
      (stageEnumeration r t).values.map (fun q => if q=p then coldSize r (t+1) else 0) := by
    apply List.map_congr_left
    intro q _
    change rowMass r t q (0,i.val)=_
    rw [rowMass_cold_stable_inactive h hp q i.val]
    have he : q=p ↔ q.val=(0,i.val) := by
      constructor
      · intro he; rw [he]; rfl
      · intro he; exact Subtype.ext he
    simp only [←he]
  rw [hmap]
  exact (stageEnumeration r t).point_mass p (coldSize r (t+1))

theorem outgoingColumn_cold_stable_active (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (h : ¬root r t<root r (t+1)) (hp : (root r t)%2=t%2) (i : Fin (2^(root r (t+1)))) :
    outgoingColumn r hr t ht (coldTag r (t+1) i)=coldSize r (t+1) := by
  have hRoot := stable_root r hr t h
  have hPow : 2^(root r (t+1))=2^(root r t) := congrArg (fun d => 2^d) hRoot
  have hb : i.val<2^(root r t) := by have := i.isLt; omega
  have ha : active r t (root r t) := ⟨Nat.le_refl _,levels_coherent r hr t (Nat.le_of_lt ht),hp⟩
  let a := coldTag r t ⟨i.val,hb⟩
  let b := bagTag r t (root r t) ha ⟨i.val,hb⟩
  rw [outgoingColumn_rows]
  have hmap : ((stageEnumeration r t).values.map (fun q => rowMass r t q (coldTag r (t+1) i).val))=
      (stageEnumeration r t).values.map (fun q => (if q=a then coldSize r t else 0)+(if q=b then farSize r t (root r t) else 0)) := by
    apply List.map_congr_left
    intro q _
    change rowMass r t q (0,i.val)=_
    rw [rowMass_cold_stable_active r hr t ht h hp q i.val]
    have heA : q=a ↔ q.val=(0,i.val) := by
      constructor
      · intro he; rw [he]; rfl
      · intro he; exact Subtype.ext he
    have heB : q=b ↔ q.val=(root r t+1,i.val) := by
      constructor
      · intro he; rw [he]; rfl
      · intro he; exact Subtype.ext he
    simp only [←heA,←heB]
  rw [hmap,sum_map_add,(stageEnumeration r t).point_mass a _,(stageEnumeration r t).point_mass b _]
  exact cold_stable_active r hr t hRoot hp

theorem outgoingColumn_cold (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (i : Fin (2^(root r (t+1)))) :
    outgoingColumn r hr t ht (coldTag r (t+1) i)=coldSize r (t+1) := by
  by_cases h : root r t<root r (t+1)
  · exact outgoingColumn_cold_advance r hr t ht h i
  · by_cases hp : (root r t)%2=t%2
    · exact outgoingColumn_cold_stable_active r hr t ht h hp i
    · exact outgoingColumn_cold_stable_inactive r hr t ht h hp i
end MlkPsim.Network.Paterson
