import MlkPsim.PatersonInvariantFine
import MlkPsim.PatersonCenterMasks
import MlkPsim.FormulaProjectionUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def fragmentColumn (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (k : Nat) : FormulaWires (routingLength r t f) :=
  fun i => columns r hr (t+1) (by omega) k F ((routingTargetLayout r hr t ht).place f i)

theorem fragmentColumn_eq (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=root r t+1))
    (hNext : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1)) (k : Nat) :
    fragmentColumn r hr t ht F f k=FormulaProjectionUpper.project
      (contentRowInclusion r hr t ht ((routingFragments r t).read f).1 h0 hR ((routingFragments r t).read f).2)
      ((bagSeparator r hr t ht _ (tag_active _ h0).1 hNext).runFormula
        (stateBagFamily r hr t ht ((routingFragments r t).read f).1 h0 (columns r hr t (Nat.le_of_lt ht) k F))) := by
  funext i
  unfold fragmentColumn columns
  rw [stageIteration_succ_runFormula,stageNetwork_local_runFormula,
    localOperation_bag_runFormula r hr t ht ((routingFragments r t).read f).1 h0 hR hNext]
  unfold FormulaProjectionUpper.project contentRowInclusion
  rw [WireInclusion.castTarget_forward]
  rfl

theorem content_common_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) :
    content r t d≤2^(r+2) :=
  Nat.le_trans (content_le_width r hr t (Nat.le_of_lt ht) d) (Nat.pow_le_pow_right (by decide) (by omega))

def routedFineFromInvariant (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (j : Nat) (h : eligible r t ((routingFragments r t).read f).1 j)
    (hNext : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1))
    (hs : ((routingFragments r t).read f).2.val=1 ∨ ((routingFragments r t).read f).2.val=2) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (5*StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1) j/600)
        (fragmentColumn r hr t ht F f (cutIndex r t ((routingFragments r t).read f).1 j h c))] :=
  DAG.castProof rfl (by rw [fragmentColumn_eq r hr t ht F f h.1 (eligible_unmerged r t _ j h) hNext])
    ((FormulaProjectionUpper.masked (r+2) (content_common_width r hr t ht _)
      (5*StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1) j/600)
      (contentRowInclusion r hr t ht ((routingFragments r t).read f).1 h.1 (eligible_unmerged r t _ j h) ((routingFragments r t).read f).2)
      c (PatersonBagCertificates.farMask r hr t ht _ c)
      ((bagSeparator r hr t ht _ (tag_active _ h.1).1 hNext).runFormula
        (stateBagFamily r hr t ht ((routingFragments r t).read f).1 h.1
          (columns r hr t (Nat.le_of_lt ht) (cutIndex r t ((routingFragments r t).read f).1 j h c) F)))
      (center_farMask r hr t ht ((routingFragments r t).read f).1 h.1 (eligible_unmerged r t _ j h) hNext _ hs c)).applyUnder
        (fineFromInvariant r hr t ht F ((routingFragments r t).read f).1 j h hNext c))
end MlkPsim.LK.PatersonRankInvariant
