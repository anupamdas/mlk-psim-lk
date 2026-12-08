import MlkPsim.PatersonStageEnumeration
import MlkPsim.FiniteEnumerationFacts

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem coldTags_mass (r t : Nat) : ((coldTags r t).map tagWidth).sum=2^(root r t)*coldSize r t := by
  unfold coldTags
  rw [List.map_map]
  simpa only [List.length_finRange] using sum_map_constant (List.finRange (2^(root r t)))
    (fun i => tagWidth (coldTag r t i)) (coldSize r t) (fun i _ => coldTag_width r t i)
theorem levelTags_mass (r t d : Nat) (ha : active r t d) : ((levelTags r t d).map tagWidth).sum=2^d*content r t d := by
  rw [levelTags,dif_pos ha,List.map_map]
  simpa only [List.length_finRange] using sum_map_constant (List.finRange (2^d))
    (fun i => tagWidth (bagTag r t d ha i)) (content r t d) (fun i _ => bagTag_width r t d ha i)
theorem tagsBelow_mass (r t k d : Nat)
    (ha : active r t d) (hLast : d+2*k=bottom t) :
    ((tagsBelow r t d k).map tagWidth).sum=2^d*bagMass r t d k := by
  induction k generalizing d with
  | zero => exact levelTags_mass r t d ha
  | succ k ih =>
    have hd : d<bottom t := by omega
    have hg := grandchild_active r t d ha hd
    rw [tagsBelow,List.map_append,LK.BalancedCarrySave.nat_sum_append,levelTags_mass r t d ha,ih (d+2) hg (by omega),bagMass]
    rw [Nat.pow_add 2 d 2]
    change 2^d*content r t d+(2^d*4)*bagMass r t (d+2) k=2^d*(content r t d+4*bagMass r t (d+2) k)
    rw [Nat.mul_add]
    ac_rfl
theorem stageTags_mass (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) : ((stageTags r t).map tagWidth).sum=2^r := by
  have hLevels := levels_coherent r hr t ht
  have hParity := (bottom_bounds t).2.2
  have hTotal := total_mass r hr t ht
  unfold stageTags
  rw [List.map_append,LK.BalancedCarrySave.nat_sum_append,coldTags_mass]
  by_cases hp : (root r t)%2=t%2
  · rw [if_pos hp]
    have ha : active r t (root r t) := ⟨Nat.le_refl _,hLevels,hp⟩
    rw [tagsBelow_mass r t _ _ ha (by omega)]
    simpa only [regularMass,if_pos hp,Nat.mul_add,Nat.add_comm] using hTotal
  · rw [if_neg hp]
    have ha : active r t (root r t+1) := ⟨by omega,by omega,by omega⟩
    rw [tagsBelow_mass r t _ _ ha (by omega)]
    calc
      2^(root r t)*coldSize r t+2^(root r t+1)*bagMass r t (root r t+1) ((bottom t-(root r t+1))/2)=
          2^(root r t)*(2*bagMass r t (root r t+1) ((bottom t-(root r t+1))/2)+coldSize r t) := by
            rw [Nat.pow_succ,Nat.mul_add]
            ac_rfl
      _=2^r := by simpa only [regularMass,if_neg hp] using hTotal

def stageWidths (r t : Nat) : Fin (stageEnumeration r t).values.length → Nat :=
  fun b => tagWidth ((stageEnumeration r t).read b)
theorem stageWidths_total (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) : totalWidth (stageWidths r t)=2^r := by
  exact Eq.trans ((stageEnumeration r t).sum_read tagWidth) (stageTags_mass r hr t ht)
def stateLayout (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) : Layout (stageWidths r t) (2^r) :=
  Layout.castTotal (stageWidths_total r hr t ht) (canonicalLayout (stageWidths r t))
def tagIndex (r t : Nat) (p : StageTag r t) := (stageEnumeration r t).index p
theorem tagIndex_read (r t : Nat) (p : StageTag r t) : (stageEnumeration r t).read (tagIndex r t p)=p :=
  (stageEnumeration r t).read_index p
end MlkPsim.Network.Paterson
