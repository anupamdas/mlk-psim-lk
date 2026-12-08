import MlkPsim.FinitePointMass
import MlkPsim.PatersonStageEnumeration

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem stage_key_mass (r t : Nat) (key : Nat × Nat) (w : Nat) :
    ((stageEnumeration r t).values.map (fun p => if p.val=key then w else 0)).sum=if tagValid r t key then w else 0 := by
  by_cases h : tagValid r t key
  · let q : StageTag r t := ⟨key,h⟩
    rw [if_pos h]
    have hmap : (stageEnumeration r t).values.map (fun p => if p.val=key then w else 0)=
        (stageEnumeration r t).values.map (fun p => if p=q then w else 0) := by
      apply List.map_congr_left
      intro p _
      have he : p=q ↔ p.val=key := ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
      simp only [←he]
    rw [hmap]
    exact (stageEnumeration r t).point_mass q w
  · rw [if_neg h]
    have hz : ((stageEnumeration r t).values.map (fun p => if p.val=key then w else 0)).sum=
        (stageEnumeration r t).values.length*0 := by
      apply sum_map_constant
      intro p _
      have hp : p.val≠key := by intro he; apply h; exact he ▸ p.property
      exact if_neg hp
    simpa only [Nat.mul_zero] using hz

theorem children_indicator (p i w : Nat) :
    (if p/2=i then w else 0)=(if p=2*i then w else 0)+(if p=2*i+1 then w else 0) := by
  by_cases h0 : p=2*i
  · rw [if_pos h0,if_neg (show ¬p=2*i+1 by omega),if_pos (show p/2=i by omega)]
    omega
  · by_cases h1 : p=2*i+1
    · rw [if_pos h1,if_neg h0,if_pos (show p/2=i by omega)]
      omega
    · rw [if_neg h0,if_neg h1,if_neg (show ¬p/2=i by omega)]
end MlkPsim.Network.Paterson
