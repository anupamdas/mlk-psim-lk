import MlkPsim.PatersonContiguousSource

namespace MlkPsim.Network.Paterson
open DependentParallel

def routingSourceLayout (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : Layout (routingLength r t) (2^r) :=
  contiguousSourceLayout r hr t ht
def routingTargetLayout (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : Layout (routingLength r t) (2^r) :=
  (stateLayout r hr (t+1) (by omega)).retag (sizedFiberIso (fun p : Port (routingLength r t) => routingTarget r hr t ht p.1) (routing_target_width r hr t ht))

def routingPermutation (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : Perm (2^r) :=
  route (routingSourceLayout r hr t ht) (routingTargetLayout r hr t ht)

theorem routingPermutation_run (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (U : Wires (2^r))
    (f : Fin (routingFragments r t).values.length) (i : Fin (routingLength r t f)) :
    (routingPermutation r hr t ht).run U ((routingTargetLayout r hr t ht).place f i)=
      U ((routingSourceLayout r hr t ht).place f i) :=
  route_run (routingSourceLayout r hr t ht) (routingTargetLayout r hr t ht) U f i

def stageNetwork (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : Net (2^r) :=
  (operationNetwork r hr t ht).then (.perm (routingPermutation r hr t ht) .nil)
def stageDepth (ratio : Nat) := 2*localDepth ratio+1

theorem then_permutation_depth {m : Nat} (H : Net m) (p : Perm m) :
    (H.then (.perm p .nil)).depth=H.depth+1 := by rw [Net.then_depth]; rfl

theorem stageDepth_eq (ratio d : Nat) (h : d=2*localDepth ratio) : d+1=stageDepth ratio := by rw [h]; rfl

theorem stageNetwork_depth (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) :
    (stageNetwork r hr t ht).depth=stageDepth 600 :=
  (then_permutation_depth (operationNetwork r hr t ht) (routingPermutation r hr t ht)).trans
    (stageDepth_eq 600 _ (operationNetwork_depth r hr t ht))

theorem stageNetwork_run (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (U : Wires (2^r))
    (f : Fin (routingFragments r t).values.length) (i : Fin (routingLength r t f)) :
    (stageNetwork r hr t ht).run U ((routingTargetLayout r hr t ht).place f i)=
      (operationNetwork r hr t ht).run U ((routingSourceLayout r hr t ht).place f i) := by
  rw [stageNetwork,Net.then_run]
  exact routingPermutation_run r hr t ht ((operationNetwork r hr t ht).run U) f i
theorem stageNetwork_local_run (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (U : Wires (2^r))
    (f : Fin (routingFragments r t).values.length) (i : Fin (routingLength r t f)) :
    (stageNetwork r hr t ht).run U ((routingTargetLayout r hr t ht).place f i)=
      (localOperation r hr t ht ((routingFragments r t).read f).1).run
        (fun j => U ((operationLayout r hr t ht).place ((routingFragments r t).read f).1 j))
        ((rowLayout r hr t ht ((routingFragments r t).read f).1).place ((routingFragments r t).read f).2 ⟨i.val,i.isLt⟩) := by
  rw [stageNetwork_run,routingSourceLayout,contiguousSourceLayout_place,operationNetwork_run]
end MlkPsim.Network.Paterson
