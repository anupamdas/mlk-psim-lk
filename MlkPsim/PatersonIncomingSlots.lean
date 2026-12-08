import MlkPsim.PatersonIncomingSources

namespace MlkPsim.Network.Paterson

theorem incoming_parent_side (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (hDeep : root r (t+1)<d)
    (p : StageTag r t) (s : Fin 4) (hq : outgoingTarget r hr t ht p s=bagTag r (t+1) d ha i) (hL : tagLevel p=d) :
    (s.val=1 ∧ 2*tagPosition p=i.val) ∨ (s.val=2 ∧ 2*tagPosition p+1=i.val) := by
  have hs : s.val=1 ∨ s.val=2 := by
    rcases incoming_bag_sources r hr t ht d ha i hDeep p s hq with hp | hc
    · exact hp.2.2
    · omega
  have h0 : tagLevel p≠0 := by omega
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1) := by omega
  have hNext : ¬bottom (t+1)≤tagLevel p-1 := by have := ha.2.1; omega
  have hk := congrArg Subtype.val hq
  rw [outgoingTarget_val] at hk
  change outgoingKey r t p s=(d+1,i.val) at hk
  unfold outgoingKey at hk
  rw [if_neg h0,if_neg hR,if_neg hNext] at hk
  rcases hs with h1 | h2
  · rw [if_pos h1] at hk
    exact Or.inl ⟨h1,congrArg Prod.snd hk⟩
  · rw [if_neg (by omega : ¬s.val=1),if_pos h2] at hk
    exact Or.inr ⟨h2,congrArg Prod.snd hk⟩

theorem incoming_child_slot (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (hDeep : root r (t+1)<d)
    (p : StageTag r t) (s : Fin 4) (hq : outgoingTarget r hr t ht p s=bagTag r (t+1) d ha i)
    (hL : tagLevel p=d+2) (hPos : 0<outgoingSize p s) : s.val=0 ∨ s.val=3 := by
  have h0 : tagLevel p≠0 := by omega
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1) := by omega
  by_cases hNext : bottom (t+1)≤tagLevel p-1
  · have hS : s.val=0 := by
      by_cases hS : s.val=0
      · exact hS
      · simp only [outgoingSize,if_neg h0,if_neg hR,if_pos hNext,quad,hS,↓reduceIte,ite_self] at hPos
        omega
    exact Or.inl hS
  · have hk := congrArg Subtype.val hq
    rw [outgoingTarget_val] at hk
    change outgoingKey r t p s=(d+1,i.val) at hk
    unfold outgoingKey at hk
    rw [if_neg h0,if_neg hR,if_neg hNext] at hk
    have h1 : s.val≠1 := by
      intro he
      rw [if_pos he] at hk
      have hl := congrArg Prod.fst hk
      dsimp only at hl
      omega
    have h2 : s.val≠2 := by
      intro he
      rw [if_neg h1,if_pos he] at hk
      have hl := congrArg Prod.fst hk
      dsimp only at hl
      omega
    have hS := s.isLt
    omega
end MlkPsim.Network.Paterson
