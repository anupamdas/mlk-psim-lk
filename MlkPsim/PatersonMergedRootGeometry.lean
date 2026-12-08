import MlkPsim.MergingSources
import MlkPsim.PatersonTreeOperationInput
import MlkPsim.PatersonParentMassBalance
import MlkPsim.LayoutBlockMasks

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def mergedRootIndex (r t : Nat) (p : Fin (2^(root r t))) := tagIndex r t (coldTag r t p)
def mergedRootHalf (r t : Nat) := content r t (root r t)/2+loss r t (root r t)

theorem mergedRoot_source_level (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (p : Fin (2^(root r t))) (i : Fin (operationWidths r hr t ht (mergedRootIndex r t p))) :
    tagLevel ((stageEnumeration r t).read ((stateLayout r hr t (Nat.le_of_lt ht)).split
      ((operationLayout r hr t ht).place (mergedRootIndex r t p) i)).1)≤root r t+1 := by
  have hs := Layout.merging_sources (stateLayout r hr t (Nat.le_of_lt ht)) (operationPairing r hr t ht) (mergedRootIndex r t p) i
  change ((stateLayout r hr t (Nat.le_of_lt ht)).split ((operationLayout r hr t ht).place (mergedRootIndex r t p) i)).1=mergedRootIndex r t p ∨
    ((stateLayout r hr t (Nat.le_of_lt ht)).split ((operationLayout r hr t ht).place (mergedRootIndex r t p) i)).1=(operationPairing r hr t ht).partner (mergedRootIndex r t p) at hs
  rcases hs with h | h
  · rw [h]
    simp only [mergedRootIndex,tagIndex_read,coldTag_level]
    omega
  · rw [h,operationPairing,dif_pos hAdv,rootPairLayer_read,rootPairTag_level]
    simp only [mergedRootIndex,tagIndex_read,coldTag_level,↓reduceIte]
    exact Nat.le_refl _

theorem mergedRoot_prefix_disjoint (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (hAdv : root r t<root r (t+1)) (p : Fin (2^(root r t))) (i : Fin (2^(root r t+1))) (v : Fin (2^r)) :
    ((operationLayout r hr t ht).blockMask (mergedRootIndex r t p) v && prefixMask r hr t (Nat.le_of_lt ht) (root r t+1) i v)=false := by
  by_cases hBlock : ((operationLayout r hr t ht).split v).1=mergedRootIndex r t p
  · have hv := (operationLayout r hr t ht).place_cast_split v (mergedRootIndex r t p) hBlock
    have hLevel := mergedRoot_source_level r hr t ht hAdv p (castIndex hBlock ((operationLayout r hr t ht).split v).2)
    rw [hv] at hLevel
    have hn : ¬underPrefix (root r t+1) i ((stageEnumeration r t).read ((stateLayout r hr t (Nat.le_of_lt ht)).split v).1) := by
      intro h
      have hd := h.2.1
      omega
    simp only [Layout.blockMask,hBlock,decide_true,↓reduceIte,prefixMask,hn,decide_false,Bool.and_false]
  · simp only [Layout.blockMask,hBlock,decide_false,Bool.false_and]

theorem mergedRoot_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (p : Fin (2^(root r t))) : operationWidths r hr t ht (mergedRootIndex r t p)=2*mergedRootHalf r t := by
  rw [operationWidths_advance r hr t ht hAdv]
  simp only [mergedRootIndex,tagIndex_read,coldTag_level,↓reduceIte]
  have hp := (root_advance_active r hr t hAdv).2.1
  have he := even_double_half (content r t (root r t)) (content_even r hr t (Nat.le_of_lt ht) _)
  rw [coldSize,if_pos hp]
  unfold mergedRootHalf
  omega

theorem mergedRoot_width_bound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (p : Fin (2^(root r t))) : operationWidths r hr t ht (mergedRootIndex r t p)≤168 := by
  rw [operationWidths_advance r hr t ht hAdv]
  simp only [mergedRootIndex,tagIndex_read,coldTag_level,↓reduceIte]
  have h := (root_advance_merge r hr t ht hAdv).2
  omega

theorem mergedRoot_half_balance (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (hAdv : root r t<root r (t+1))
    (i : Fin (2^(root r t+1))) :
    treeSize r (root r t+1)=Counting.count (prefixMask r hr t (Nat.le_of_lt ht) (root r t+1) i)+mergedRootHalf r t := by
  have ha : active r t (root r t) := ⟨Nat.le_refl _,levels_coherent r hr t (Nat.le_of_lt ht),(root_advance_active r hr t hAdv).2.1⟩
  simpa only [mergedRootHalf,Nat.add_assoc] using prefixMask_parent_balance r hr t (Nat.le_of_lt ht) (root r t) ha i
end MlkPsim.LK.PatersonRankInvariant
