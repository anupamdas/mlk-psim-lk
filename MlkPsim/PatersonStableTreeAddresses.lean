import MlkPsim.PatersonRankInvariantSyntax
import MlkPsim.PatersonFragmentKeys

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson

def rootCode (R L p : Nat) := if L=0 then p else p/2^(L-1-R)

theorem tagRoot_code (r t : Nat) (p : StageTag r t) :
    (tagRoot r t p).val=rootCode (root r t) (tagLevel p) (tagPosition p) := by
  unfold tagRoot rootCode
  split <;> rfl

theorem rootCode_root (R p : Nat) : rootCode R (R+1) p=p := by
  simp only [rootCode,show R+1≠0 by omega,↓reduceIte,Nat.add_sub_cancel,Nat.sub_self,Nat.pow_zero,Nat.div_one]

theorem rootCode_parent (R L p : Nat) (h0 : L≠0) (hR : R≤L-1) :
    (if L-1=R then rootCode R 0 p else rootCode R (L-1) (p/2))=rootCode R L p := by
  by_cases he : L-1=R
  · rw [if_pos he]
    simp only [rootCode,↓reduceIte,if_neg h0,he,Nat.sub_self,Nat.pow_zero,Nat.div_one]
  · rw [if_neg he]
    have hd : L-1≠0 := by omega
    have hExp : L-1-R=(L-1-1-R)+1 := by omega
    simp only [rootCode,if_neg hd,if_neg h0,Nat.div_div_eq_div_mul,hExp,Nat.pow_succ]
    rw [Nat.mul_comm 2]

theorem rootCode_child (R L p e : Nat) (h0 : L≠0) (hR : R≤L-1) (he : e<2) :
    rootCode R (L+1) (2*p+e)=rootCode R L p := by
  have hExp : L-R=(L-1-R)+1 := by omega
  simp only [rootCode,show L+1≠0 by omega,↓reduceIte,if_neg h0,Nat.add_sub_cancel,hExp,Nat.pow_succ]
  rw [Nat.mul_comm (2^(L-1-R)) 2,←Nat.div_div_eq_div_mul]
  have hDiv : (2*p+e)/2=p := by omega
  rw [hDiv]

theorem outgoing_rootCode_stable (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (p : StageTag r t) (s : Fin 4) :
    rootCode (root r (t+1)) (tagLevel (outgoingTarget r hr t ht p s)) (tagPosition (outgoingTarget r hr t ht p s))=
      rootCode (root r t) (tagLevel p) (tagPosition p) := by
  have hStable := stable_root r hr t hNo
  have hVal := outgoingTarget_val r hr t ht p s
  change rootCode (root r (t+1)) (outgoingTarget r hr t ht p s).val.1 (outgoingTarget r hr t ht p s).val.2=_
  rw [hVal,hStable]
  by_cases h0 : tagLevel p=0
  · simp only [outgoingKey,h0,↓reduceIte,if_neg hNo]
    split
    · rfl
    · split
      · rw [rootCode_root]
        simp only [rootCode,↓reduceIte]
      · rfl
  · have hR := (tag_active p h0).1.1
    simp only [outgoingKey,if_neg h0,show ¬(root r t<root r (t+1) ∧ tagLevel p=root r t+1) from fun h => hNo h.1,↓reduceIte]
    have hParent : rootCode (root r t) (parentKey p).1 (parentKey p).2=rootCode (root r t) (tagLevel p) (tagPosition p) := by
      unfold parentKey
      split
      · rename_i he
        have h := rootCode_parent (root r t) (tagLevel p) (tagPosition p) h0 hR
        simpa only [if_pos he] using h
      · rename_i he
        have h := rootCode_parent (root r t) (tagLevel p) (tagPosition p) h0 hR
        simpa only [if_neg he] using h
    split
    · exact hParent
    · split
      · exact rootCode_child _ _ _ 0 h0 hR (by decide)
      · split
        · exact rootCode_child _ _ _ 1 h0 hR (by decide)
        · exact hParent

theorem outgoing_tagRoot_stable (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hNo : ¬root r t<root r (t+1)) (p : StageTag r t) (s : Fin 4) :
    (tagRoot r (t+1) (outgoingTarget r hr t ht p s)).val=(tagRoot r t p).val := by
  simp only [tagRoot_code]
  exact outgoing_rootCode_stable r hr t ht hNo p s
end MlkPsim.LK.PatersonRankInvariant
