import MlkPsim.PatersonStageLayout
import MlkPsim.BlockMergingLayout

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem tag_active {r t : Nat} (p : StageTag r t) (h : tagLevel p≠0) :
    active r t (tagLevel p-1) ∧ tagPosition p<2^(tagLevel p-1) := by
  change p.val.1≠0 at h
  simpa only [tagValid,tagLevel,tagPosition,if_neg h] using p.property
theorem tag_cold_bound {r t : Nat} (p : StageTag r t) (h : tagLevel p=0) :
    tagPosition p<2^(root r t) := by
  change p.val.1=0 at h
  simpa only [tagValid,tagLevel,tagPosition,if_pos h] using p.property

def rootPairTag {r t : Nat} (ha : active r t (root r t)) (p : StageTag r t) : StageTag r t :=
  if h0 : tagLevel p=0 then bagTag r t (root r t) ha ⟨tagPosition p,tag_cold_bound p h0⟩
  else if hR : tagLevel p=root r t+1 then
    coldTag r t ⟨tagPosition p,by simpa only [hR,Nat.add_sub_cancel] using (tag_active p h0).2⟩
  else p

theorem rootPairTag_level {r t : Nat} (ha : active r t (root r t)) (p : StageTag r t) :
    tagLevel (rootPairTag ha p) = if tagLevel p=0 then root r t+1 else if tagLevel p=root r t+1 then 0 else tagLevel p := by
  unfold rootPairTag
  split
  · rfl
  · split <;> rfl
theorem rootPairTag_position {r t : Nat} (ha : active r t (root r t)) (p : StageTag r t) :
    tagPosition (rootPairTag ha p)=tagPosition p := by
  unfold rootPairTag
  split
  · rfl
  · split <;> rfl
theorem tag_eq_by_codes {r t : Nat} (p q : StageTag r t) (hl : tagLevel p=tagLevel q) (hi : tagPosition p=tagPosition q) : p=q :=
  Subtype.ext (Prod.ext hl hi)
theorem rootPairTag_involution {r t : Nat} (ha : active r t (root r t)) (p : StageTag r t) :
    rootPairTag ha (rootPairTag ha p)=p := by
  apply tag_eq_by_codes
  · rw [rootPairTag_level,rootPairTag_level]
    by_cases h0 : tagLevel p=0
    · simp only [h0,↓reduceIte,show root r t+1≠0 by omega]
    · by_cases hR : tagLevel p=root r t+1
      · simp only [h0,hR,show root r t+1≠0 by omega,↓reduceIte]
      · simp only [h0,hR,show root r t+1≠0 by omega,↓reduceIte]
  · rw [rootPairTag_position,rootPairTag_position]

def rootPairLayer (r t : Nat) (ha : active r t (root r t)) : Layer (stageEnumeration r t).values.length where
  partner b := tagIndex r t (rootPairTag ha ((stageEnumeration r t).read b))
  partner_partner b := by
    change (stageEnumeration r t).index (rootPairTag ha ((stageEnumeration r t).read
      (tagIndex r t (rootPairTag ha ((stageEnumeration r t).read b)))))=b
    rw [tagIndex_read,rootPairTag_involution]
    exact (stageEnumeration r t).index_read b
  high b := decide (tagLevel ((stageEnumeration r t).read b)=0)
  high_partner b hne := by
    change decide (tagLevel ((stageEnumeration r t).read
      (tagIndex r t (rootPairTag ha ((stageEnumeration r t).read b))))=0) =
        !decide (tagLevel ((stageEnumeration r t).read b)=0)
    rw [tagIndex_read,rootPairTag_level]
    by_cases h0 : tagLevel ((stageEnumeration r t).read b)=0
    · simp [h0,show root r t+1≠0 by omega]
    · by_cases hR : tagLevel ((stageEnumeration r t).read b)=root r t+1
      · simp [h0,hR,show root r t+1≠0 by omega]
      · have hp : rootPairTag ha ((stageEnumeration r t).read b)=(stageEnumeration r t).read b := by
          simp only [rootPairTag,dif_neg h0,dif_neg hR]
        have he : tagIndex r t (rootPairTag ha ((stageEnumeration r t).read b))=b := by
          rw [hp]
          exact (stageEnumeration r t).index_read b
        exact False.elim (hne he)
end MlkPsim.Network.Paterson
