import MlkPsim.PatersonParentChildFragment
import MlkPsim.PatersonHigherFragment

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def incomingParentBound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (a : Nat)
    (haNext : active r (t+1) a) (i : Fin (2^a)) (hDeep : root r (t+1)<a) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length)
    (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) a haNext i)) f)
    (hParent : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=a) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (parentOverflowAllowance r t (a-1))
      (fragmentColumn r hr t ht F f (RankIntervals.address r a i.val 1 c))] := by
  have h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0 := by omega
  let d := tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1
  let ha := (tag_active ((stageEnumeration r t).read ((routingFragments r t).read f).1) h0).1
  let p : Fin (2^d) := ⟨tagPosition ((stageEnumeration r t).read ((routingFragments r t).read f).1),
    (tag_active ((stageEnumeration r t).read ((routingFragments r t).read f).1) h0).2⟩
  let s := ((routingFragments r t).read f).2
  have hDepth : d=a-1 := by dsimp only [d]; omega
  have hNewDepth : d+1=a := by dsimp only [d]; omega
  have hRoot : root r (t+1)≤d := by omega
  have hNext : d<bottom (t+1) := by have h := haNext.2.1; omega
  have hTarget := incomingPositive_target r hr t ht a haNext i f hf
  have hSide := incoming_parent_side r hr t ht a haNext i hDeep _ s hTarget hParent
  have sides : s.val=1 ∨ s.val=2 := by rcases hSide with h | h; exact Or.inl h.1; exact Or.inr h.1
  have hPos : (RankIntervals.portChild d p s sides).val=i.val := by
    change 2*tagPosition ((stageEnumeration r t).read ((routingFragments r t).read f).1)+(s.val-1)=i.val
    rcases hSide with h | h <;> omega
  have hAddr : RankIntervals.address r (d+1) (RankIntervals.portChild d p s sides).val 1 c=
      RankIntervals.address r a i.val 1 c := by rw [hPos,hNewDepth]
  have hAllowance : parentOverflowAllowance r t d=parentOverflowAllowance r t (a-1) := congrArg (parentOverflowAllowance r t) hDepth
  have hFragment : parentFragment r t d ha p s=f := parentFragment_reconstruct r t f h0
  exact DAG.castProof rfl (by rw [hFragment,hAddr,hAllowance])
    (parentChildFragment r hr t ht d ha hRoot hNext p F c s sides)

theorem incomingParentBound_polynomial : ∃C b : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) a
    (haNext : active r (t+1) a) (i : Fin (2^a)) (hDeep : root r (t+1)<a) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀f
      (hf : incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) a haNext i)) f)
      (hParent : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=a) c,
      (incomingParentBound r hr t ht a haNext i hDeep F f hf hParent c).symbols≤C*(2^r)^b*K := by
  obtain ⟨C,b,hC,h⟩ := parentChildFragment_polynomial
  refine ⟨C,b,hC,?_⟩
  intro r hr t ht a haNext i hDeep K F hK hInput f hf hParent c
  unfold incomingParentBound
  dsimp only
  simp only [DAG.castProof_symbols]
  apply h r hr t ht _ _ _ _ _ K F hK hInput c
end MlkPsim.LK.PatersonRankInvariant
