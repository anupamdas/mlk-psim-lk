import MlkPsim.PatersonStageTags

namespace MlkPsim.Network.Paterson
open DependentParallel

def tagsBelow (r t d : Nat) : Nat → List (StageTag r t)
  | 0 => levelTags r t d
  | k+1 => levelTags r t d++tagsBelow r t (d+2) k
theorem tagsBelow_lower (r t k d : Nat) (p : StageTag r t) (hp : p∈tagsBelow r t d k) : d+1≤tagLevel p := by
  induction k generalizing d with
  | zero => have h := levelTags_level r t d p hp; omega
  | succ k ih =>
    rcases List.mem_append.mp hp with h | h
    · have he := levelTags_level r t d p h; omega
    · have he := ih (d+2) h; omega
theorem tagsBelow_nodup (r t k d : Nat) : (tagsBelow r t d k).Nodup := by
  induction k generalizing d with
  | zero => exact levelTags_nodup r t d
  | succ k ih =>
    apply List.pairwise_append.mpr
    refine ⟨levelTags_nodup r t d,ih (d+2),?_⟩
    intro p hp q hq he
    have h0 := levelTags_level r t d p hp
    have h1 := tagsBelow_lower r t k (d+2) q hq
    have h2 := congrArg tagLevel he
    omega
theorem tagsBelow_complete (r t k d j : Nat) (p : StageTag r t) (hj : j≤k) (hp : tagLevel p=d+2*j+1) : p∈tagsBelow r t d k := by
  induction k generalizing d j with
  | zero =>
    exact levelTags_complete r t d p (by omega)
  | succ k ih =>
    apply List.mem_append.mpr
    by_cases h0 : j=0
    · exact Or.inl (levelTags_complete r t d p (by omega))
    · exact Or.inr (ih (d+2) (j-1) (by omega) (by omega))
def stageTags (r t : Nat) := coldTags r t++
  if (root r t)%2=t%2 then tagsBelow r t (root r t) ((bottom t-root r t)/2)
  else tagsBelow r t (root r t+1) ((bottom t-(root r t+1))/2)
theorem stageTags_nodup (r t : Nat) : (stageTags r t).Nodup := by
  unfold stageTags
  split
  all_goals apply List.pairwise_append.mpr
  all_goals refine ⟨coldTags_nodup r t,tagsBelow_nodup r t _ _,?_⟩
  all_goals
    intro p hp q hq he
    have h0 := coldTags_level r t p hp
    have h1 := tagsBelow_lower r t _ _ q hq
    have h2 := congrArg tagLevel he
    omega
theorem stageTags_complete (r t : Nat) (p : StageTag r t) : p∈stageTags r t := by
  apply List.mem_append.mpr
  by_cases h0 : tagLevel p=0
  · exact Or.inl (coldTags_complete r t p h0)
  · apply Or.inr
    have hprop : active r t (tagLevel p-1) := by
      have h := p.property
      change (if tagLevel p=0 then _ else _) at h
      rw [if_neg h0] at h
      exact h.1
    obtain ⟨hRoot,hBottom,hParity⟩ := hprop
    by_cases hp : (root r t)%2=t%2
    · rw [if_pos hp]
      apply tagsBelow_complete r t _ (root r t) ((tagLevel p-1-root r t)/2) p <;> omega
    · rw [if_neg hp]
      apply tagsBelow_complete r t _ (root r t+1) ((tagLevel p-1-(root r t+1))/2) p <;> omega
def stageEnumeration (r t : Nat) : Enumeration (StageTag r t) where
  values := stageTags r t
  nodup := stageTags_nodup r t
  complete := stageTags_complete r t
end MlkPsim.Network.Paterson
