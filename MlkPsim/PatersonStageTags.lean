import MlkPsim.PatersonStageFlows
import MlkPsim.DependentNetworkRouting

namespace MlkPsim.Network.Paterson

def tagValid (r t : Nat) (p : Nat × Nat) : Prop :=
  if p.1=0 then p.2<2^(root r t) else active r t (p.1-1) ∧ p.2<2^(p.1-1)
instance (r t : Nat) (p : Nat × Nat) : Decidable (tagValid r t p) := by unfold tagValid; infer_instance
abbrev StageTag (r t : Nat) := {p : Nat × Nat // tagValid r t p}
def tagLevel {r t : Nat} (p : StageTag r t) := p.val.1
def tagPosition {r t : Nat} (p : StageTag r t) := p.val.2
def tagWidth {r t : Nat} (p : StageTag r t) :=
  if tagLevel p=0 then coldSize r t else content r t (tagLevel p-1)
def coldTag (r t : Nat) (i : Fin (2^(root r t))) : StageTag r t := ⟨(0,i.val),by simpa only [tagValid,↓reduceIte] using i.isLt⟩
def bagTag (r t d : Nat) (ha : active r t d) (i : Fin (2^d)) : StageTag r t :=
  ⟨(d+1,i.val),by
    have hn : d+1≠0 := by omega
    simp only [tagValid,hn,↓reduceIte,Nat.add_sub_cancel]
    exact ⟨ha,i.isLt⟩⟩
def coldTags (r t : Nat) := (List.finRange (2^(root r t))).map (coldTag r t)
def levelTags (r t d : Nat) : List (StageTag r t) :=
  if ha : active r t d then (List.finRange (2^d)).map (bagTag r t d ha) else []
theorem coldTag_level (r t : Nat) (i : Fin (2^(root r t))) : tagLevel (coldTag r t i)=0 := rfl
theorem bagTag_level (r t d : Nat) (ha : active r t d) (i : Fin (2^d)) : tagLevel (bagTag r t d ha i)=d+1 := rfl
theorem coldTag_width (r t : Nat) (i : Fin (2^(root r t))) : tagWidth (coldTag r t i)=coldSize r t := by simp only [tagWidth,coldTag_level,↓reduceIte]
theorem bagTag_width (r t d : Nat) (ha : active r t d) (i : Fin (2^d)) : tagWidth (bagTag r t d ha i)=content r t d := by
  have hn : d+1≠0 := by omega
  simp only [tagWidth,bagTag_level,hn,↓reduceIte,Nat.add_sub_cancel]
theorem coldTags_level (r t : Nat) (p : StageTag r t) (hp : p∈coldTags r t) : tagLevel p=0 := by
  obtain ⟨i,_hi,rfl⟩ := List.mem_map.mp hp
  rfl
theorem levelTags_level (r t d : Nat) (p : StageTag r t) (hp : p∈levelTags r t d) : tagLevel p=d+1 := by
  unfold levelTags at hp
  split at hp
  · obtain ⟨i,_hi,rfl⟩ := List.mem_map.mp hp
    rfl
  · cases hp
theorem coldTags_nodup (r t : Nat) : (coldTags r t).Nodup := by
  apply List.pairwise_map.mpr
  apply (FiniteListPermutation.finRange_nodup _).imp
  intro i j hij he
  exact hij (Fin.ext (congrArg (fun p : StageTag r t => p.val.2) he))
theorem levelTags_nodup (r t d : Nat) : (levelTags r t d).Nodup := by
  unfold levelTags
  split
  · apply List.pairwise_map.mpr
    apply (FiniteListPermutation.finRange_nodup _).imp
    intro i j hij he
    exact hij (Fin.ext (congrArg (fun p : StageTag r t => p.val.2) he))
  · exact List.Pairwise.nil
theorem coldTags_complete (r t : Nat) (p : StageTag r t) (hp : tagLevel p=0) : p∈coldTags r t := by
  change p.val.1=0 at hp
  have hpos : p.val.2<2^(root r t) := by simpa only [tagValid,hp,↓reduceIte] using p.property
  let i : Fin (2^(root r t)) := ⟨p.val.2,hpos⟩
  apply List.mem_map.mpr
  refine ⟨i,FiniteListPermutation.finRange_mem i,?_⟩
  apply Subtype.ext
  exact Prod.ext hp.symm rfl
theorem levelTags_complete (r t d : Nat) (p : StageTag r t) (hp : tagLevel p=d+1) : p∈levelTags r t d := by
  change p.val.1=d+1 at hp
  have hn : d+1≠0 := by omega
  have hprop : active r t d ∧ p.val.2<2^d := by
    simpa only [tagValid,hp,hn,↓reduceIte,Nat.add_sub_cancel] using p.property
  rw [levelTags,dif_pos hprop.1]
  let i : Fin (2^d) := ⟨p.val.2,hprop.2⟩
  apply List.mem_map.mpr
  refine ⟨i,FiniteListPermutation.finRange_mem i,?_⟩
  apply Subtype.ext
  exact Prod.ext hp.symm rfl
end MlkPsim.Network.Paterson
