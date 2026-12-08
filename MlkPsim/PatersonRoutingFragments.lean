import MlkPsim.PatersonFragmentColumns
import MlkPsim.EnumerationSum

namespace MlkPsim.Network.Paterson
open DependentParallel

def routingFragments (r t : Nat) := portEnumeration (fun _ : Fin (stageEnumeration r t).values.length => 4)
def routingLength (r t : Nat) (f : Fin (routingFragments r t).values.length) :=
  outgoingSize ((stageEnumeration r t).read ((routingFragments r t).read f).1) ((routingFragments r t).read f).2

def routingSource (r t : Nat) (f : Fin (routingFragments r t).values.length) := ((routingFragments r t).read f).1

def routingTarget (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (f : Fin (routingFragments r t).values.length) :=
  tagIndex r (t+1) (outgoingTarget r hr t ht ((stageEnumeration r t).read ((routingFragments r t).read f).1) ((routingFragments r t).read f).2)

theorem routing_sum (r t : Nat) (f : StageTag r t → Fin 4 → Nat) :
    ((List.finRange (routingFragments r t).values.length).map (fun k =>
      f ((stageEnumeration r t).read ((routingFragments r t).read k).1) ((routingFragments r t).read k).2)).sum=
      ((stageEnumeration r t).values.map (fun p => ((List.finRange 4).map (f p)).sum)).sum := by
  rw [(routingFragments r t).sum_map_read (fun p => f ((stageEnumeration r t).read p.1) p.2)]
  unfold routingFragments
  rw [portEnumeration_sum (fun _ : Fin (stageEnumeration r t).values.length => 4) (fun p => f ((stageEnumeration r t).read p.1) p.2)]
  exact (stageEnumeration r t).sum_map_read (fun p => ((List.finRange 4).map (f p)).sum)

theorem routing_source_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (b : Fin (stageEnumeration r t).values.length) :
    fiberWidth (fun p : Port (routingLength r t) => routingSource r t p.1) b=operationWidths r hr t ht b := by
  rw [fiberWidth_mass]
  change ((List.finRange (routingFragments r t).values.length).map (fun f =>
    if ((routingFragments r t).read f).1=b then
      outgoingSize ((stageEnumeration r t).read ((routingFragments r t).read f).1) ((routingFragments r t).read f).2 else 0)).sum=_
  rw [(routingFragments r t).sum_map_read (fun p => if p.1=b then outgoingSize ((stageEnumeration r t).read p.1) p.2 else 0)]
  unfold routingFragments
  rw [portEnumeration_sum (fun _ : Fin (stageEnumeration r t).values.length => 4) (fun p => if p.1=b then outgoingSize ((stageEnumeration r t).read p.1) p.2 else 0)]
  have hmap : ((List.finRange (stageEnumeration r t).values.length).map (fun c =>
      ((List.finRange 4).map (fun s => if c=b then outgoingSize ((stageEnumeration r t).read c) s else 0)).sum))=
      (List.finRange (stageEnumeration r t).values.length).map (fun c => if c=b then operationWidths r hr t ht b else 0) := by
    apply List.map_congr_left
    intro c _
    by_cases hc : c=b
    · subst c
      simp only [↓reduceIte]
      exact outgoingSize_mass r hr t ht b
    · simp only [if_neg hc]
      rw [sum_four]
  rw [hmap,sum_indicator _ (FiniteListPermutation.finRange_nodup _) b,if_pos (FiniteListPermutation.finRange_mem b)]

theorem routing_target_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (b : Fin (stageEnumeration r (t+1)).values.length) :
    fiberWidth (fun p : Port (routingLength r t) => routingTarget r hr t ht p.1) b=stageWidths r (t+1) b := by
  rw [fiberWidth_mass]
  have hmap : ((List.finRange (routingFragments r t).values.length).map (fun f => if routingTarget r hr t ht f=b then routingLength r t f else 0))=
      (List.finRange (routingFragments r t).values.length).map (fun f =>
        if outgoingTarget r hr t ht ((stageEnumeration r t).read ((routingFragments r t).read f).1) ((routingFragments r t).read f).2=
          (stageEnumeration r (t+1)).read b then routingLength r t f else 0) := by
    apply List.map_congr_left
    intro f _
    simp only [routingTarget,tagIndex,Enumeration.index_eq_iff]
  rw [hmap]
  change ((List.finRange (routingFragments r t).values.length).map (fun f =>
    if outgoingTarget r hr t ht ((stageEnumeration r t).read ((routingFragments r t).read f).1) ((routingFragments r t).read f).2=(stageEnumeration r (t+1)).read b then
      outgoingSize ((stageEnumeration r t).read ((routingFragments r t).read f).1) ((routingFragments r t).read f).2 else 0)).sum=_
  rw [routing_sum r t (fun p s => if outgoingTarget r hr t ht p s=(stageEnumeration r (t+1)).read b then outgoingSize p s else 0)]
  exact outgoingColumn_width r hr t ht ((stageEnumeration r (t+1)).read b)
end MlkPsim.Network.Paterson
