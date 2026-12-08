import MlkPsim.LayoutMaskCounting
import MlkPsim.PatersonRepresentativeCover
import MlkPsim.PatersonBagProjection
import MlkPsim.PatersonPrefixMass

namespace MlkPsim.Network.DependentParallel
open LK LK.NetworkFormulaUpper
variable {B N : Nat} {w : Fin B → Nat}

def Layout.blockMask (l : Layout w N) (b : Fin B) : Fin N → Bool := fun v => decide ((l.split v).1=b)

theorem Layout.blockMask_at (l : Layout w N) (b d : Fin B) (j : Fin (w d)) :
    l.blockMask b (l.place d j)=decide (d=b) := by
  unfold Layout.blockMask Layout.place
  rw [l.split_join]

theorem Layout.blockMask_mass (l : Layout w N) (b : Fin B) : Counting.count (l.blockMask b)=w b := by
  have h := l.blockMask_count (fun d => decide (d=b))
  simp only [decide_eq_true_eq] at h
  refine h.trans (Eq.trans (Counting.sum_congr ?_) (Counting.sum_single b (w b)))
  intro d
  by_cases hd : d=b <;> simp only [hd,↓reduceIte]

theorem Layout.source_eq_mask (l : Layout w N) (b : Fin B) (c : Bool) (U : FormulaWires N) :
    RoutedSourceUpper.source (l.inclusion b) c (fun _ => true) U=
      FiniteMaskPartition.selected (l.blockMask b) (labels c U) := by
  funext v
  by_cases h : (l.split v).1=b
  · have hLoc : (l.inclusion b).locate v=some (castIndex h (l.split v).2) := by
      simp only [Layout.inclusion,dif_pos h]
    rw [RoutedSourceUpper.source_some (l.inclusion b) c (fun _ => true) U v _ hLoc rfl]
    simp only [FiniteMaskPartition.selected,Layout.blockMask,h,decide_true,↓reduceIte]
  · have hLoc : (l.inclusion b).locate v=none := by
      simp only [Layout.inclusion,dif_neg h]
    rw [RoutedSourceUpper.source_none (l.inclusion b) c (fun _ => true) U v hLoc]
    simp only [FiniteMaskPartition.selected,Layout.blockMask,h,decide_false,Bool.false_eq_true,↓reduceIte]
end MlkPsim.Network.DependentParallel

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem block_prefix_disjoint (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (a : Nat) (ha : 1≤a)
    (i : Fin (2^a)) (b : Fin (stageEnumeration r t).values.length) (hLevel : tagLevel ((stageEnumeration r t).read b)=a)
    (v : Fin (2^r)) :
    ((stateLayout r hr t ht).blockMask b v && prefixMask r hr t ht a i v)=false := by
  by_cases hBlock : ((stateLayout r hr t ht).split v).1=b
  · have hn : ¬underPrefix a i ((stageEnumeration r t).read ((stateLayout r hr t ht).split v).1) := by
      rw [hBlock]
      intro h
      have hd := h.2.1
      rw [hLevel] at hd
      omega
    rw [hBlock] at hn
    simp only [Layout.blockMask,hBlock,decide_true,↓reduceIte,prefixMask,hn,decide_false,Bool.and_false]
  · simp only [Layout.blockMask,hBlock,decide_false,Bool.false_and]
end MlkPsim.Network.Paterson
