import MlkPsim.PatersonStageLayout

namespace MlkPsim.Network.Paterson

theorem levelTags_length (r t d : Nat) : (levelTags r t d).length≤2^d := by
  unfold levelTags
  split <;> simp only [List.length_map,List.length_finRange,List.length_nil,Nat.zero_le,Nat.le_refl]

theorem tagsBelow_length (r t k d : Nat) (hd : d+2*k≤r) : (tagsBelow r t d k).length≤(k+1)*2^r := by
  induction k generalizing d with
  | zero =>
    simp only [tagsBelow,Nat.zero_add,Nat.one_mul]
    exact Nat.le_trans (levelTags_length r t d) (Nat.pow_le_pow_right (by decide) (by omega))
  | succ k ih =>
    have ht := ih (d+2) (by omega)
    have hh := Nat.le_trans (levelTags_length r t d) (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : d≤r))
    simp only [tagsBelow,List.length_append,Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at ht ⊢
    omega

theorem stageEnumeration_length (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) :
    (stageEnumeration r t).values.length≤(r+2)*2^r := by
  have hR := levels_coherent r hr t ht
  have hB := active_level_bound r hr t ht (bottom t) (Nat.le_refl _)
  have hRoot : root r t≤r := by omega
  have hc : (coldTags r t).length≤2^r := by
    simp only [coldTags,List.length_map,List.length_finRange]
    exact Nat.pow_le_pow_right (by decide) hRoot
  have hg (d : Nat) (hd : d≤bottom t+1) : (tagsBelow r t d ((bottom t-d)/2)).length≤(r+1)*2^r := by
    have hm : d+2*((bottom t-d)/2)≤r := by omega
    have hk : (bottom t-d)/2+1≤r+1 := by omega
    exact Nat.le_trans (tagsBelow_length r t _ d hm) (Nat.mul_le_mul_right _ hk)
  change (stageTags r t).length≤_
  unfold stageTags
  split
  · have hs := hg (root r t) (by omega)
    simp only [List.length_append,Nat.add_mul,Nat.one_mul] at hs ⊢
    omega
  · have hs := hg (root r t+1) (by omega)
    simp only [List.length_append,Nat.add_mul,Nat.one_mul] at hs ⊢
    omega

end MlkPsim.Network.Paterson
