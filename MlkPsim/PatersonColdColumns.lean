import MlkPsim.PatersonFragmentRowMass

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem outgoingColumn_cold_advance (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (h : root r t<root r (t+1)) (i : Fin (2^(root r (t+1)))) :
    outgoingColumn r hr t ht (coldTag r (t+1) i)=coldSize r (t+1) := by
  have hb : i.val/2<2^(root r t) := by
    have hi := i.isLt
    have he : 2^(root r (t+1))=2^(root r t)*2 := by rw [(root_advance_active r hr t h).1,Nat.pow_succ]
    omega
  let p := coldTag r t ⟨i.val/2,hb⟩
  rw [outgoingColumn_rows]
  have hmap : ((stageEnumeration r t).values.map (fun q => rowMass r t q (coldTag r (t+1) i).val))=
      (stageEnumeration r t).values.map (fun q => if q=p then coldSize r (t+1) else 0) := by
    apply List.map_congr_left
    intro q _
    change rowMass r t q (0,i.val)=_
    rw [rowMass_cold_advance r hr t h q i.val]
    have he : q=p ↔ q.val=(0,i.val/2) := by
      constructor
      · intro he; rw [he]; rfl
      · intro he; exact Subtype.ext he
    simp only [←he]
  rw [hmap]
  exact (stageEnumeration r t).point_mass p (coldSize r (t+1))
end MlkPsim.Network.Paterson
