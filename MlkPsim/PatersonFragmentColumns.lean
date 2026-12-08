import MlkPsim.PatersonBagRowMass

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem outgoingColumn_bag (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) :
    outgoingColumn r hr t ht (bagTag r (t+1) d ha i)=content r (t+1) d := by
  rw [outgoingColumn_rows]
  have hmap : ((stageEnumeration r t).values.map (fun p => rowMass r t p (bagTag r (t+1) d ha i).val))=
      (stageEnumeration r t).values.map (fun p => (if p.val=aboveKey r t d i.val then aboveMass r t d else 0)+
        (if p.val=(d+2,2*i.val) then belowBlock r t d else 0)+(if p.val=(d+2,2*i.val+1) then belowBlock r t d else 0)) := by
    apply List.map_congr_left
    intro p _
    exact rowMass_bag r hr t ht d ha p i.val
  rw [hmap,sum_map_add,sum_map_add,stage_key_mass,stage_key_mass,stage_key_mass,
    if_pos (aboveKey_valid r hr t d i.val ha i.isLt)]
  have hb := twice_belowBlock r hr t d ha
  have hm := new_content_receipts r hr t ht d ha
  by_cases h : d<bottom t
  · have hL : tagValid r t (d+2,2*i.val) := by
      simpa only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] using belowKey_valid r hr t d i.val ha i.isLt h false
    have hR : tagValid r t (d+2,2*i.val+1) := by
      simpa only [↓reduceIte] using belowKey_valid r hr t d i.val ha i.isLt h true
    rw [if_pos hL,if_pos hR]
    omega
  · have hz : belowBlock r t d=0 := if_neg h
    simp only [hz,ite_self,Nat.add_zero]
    omega

theorem outgoingColumn_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (q : StageTag r (t+1)) :
    outgoingColumn r hr t ht q=tagWidth q := by
  by_cases h0 : tagLevel q=0
  · let i : Fin (2^(root r (t+1))) := ⟨tagPosition q,tag_cold_bound q h0⟩
    have he : q=coldTag r (t+1) i := tag_ext h0 rfl
    rw [he,coldTag_width]
    exact outgoingColumn_cold r hr t ht i
  · let d := tagLevel q-1
    let ha := (tag_active q h0).1
    let i : Fin (2^d) := ⟨tagPosition q,(tag_active q h0).2⟩
    have he : q=bagTag r (t+1) d ha i := tag_ext (by change tagLevel q=d+1; dsimp only [d]; omega) rfl
    rw [he,bagTag_width]
    exact outgoingColumn_bag r hr t ht d ha i
end MlkPsim.Network.Paterson
