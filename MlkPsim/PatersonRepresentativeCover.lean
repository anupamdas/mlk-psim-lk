import MlkPsim.PatersonSourceRepresentatives
import MlkPsim.RoutedSourceUpper

attribute [local irreducible] MlkPsim.Network.Paterson.routingTarget MlkPsim.Network.Paterson.stateLayout MlkPsim.Network.Paterson.routingTargetLayout

namespace MlkPsim.Network.DependentParallel

theorem Layout.locate_some_block {B N : Nat} {w : Fin B → Nat} (l : Layout w N) (b : Fin B)
    (i : Fin N) (j : Fin (w b)) (h : (l.inclusion b).locate i=some j) : (l.split i).1=b := by
  have hi := (l.inclusion b).forward_locate i j h
  change l.place b j=i at hi
  rw [←hi]
  change (l.split (l.join ⟨b,j⟩)).1=b
  rw [l.split_join]
end MlkPsim.Network.DependentParallel

namespace MlkPsim.LK.RoutedSourceUpper
open Network NetworkFormulaUpper

theorem source_some {m n : Nat} (e : WireInclusion m n) (c : Bool) (mask : Fin m → Bool) (U : FormulaWires n)
    (i : Fin n) (j : Fin m) (h : e.locate i=some j) (hm : mask j=true) : source e c mask U i=labels c U i := by
  have hi := e.forward_locate i j h
  calc
    _=source e c mask U (e.forward j) := congrArg (source e c mask U) hi.symm
    _=labels c U (e.forward j) := source_forward e c mask U j hm
    _=labels c U i := congrArg (labels c U) hi

theorem source_none {m n : Nat} (e : WireInclusion m n) (c : Bool) (mask : Fin m → Bool) (U : FormulaWires n)
    (i : Fin n) (h : e.locate i=none) : source e c mask U i=.bot := by
  unfold source InclusionCounterEquality.filled
  rw [h]
end MlkPsim.LK.RoutedSourceUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def bagFamily (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (q : Fin (stageEnumeration r (t+1)).values.length) (k : Nat) (c : Bool) (F : FormulaWires (2^r)) : FormulaWires (2^r) :=
  RoutedSourceUpper.source ((stateLayout r hr (t+1) (by omega)).inclusion q) c (fun _ => true) (columns r hr (t+1) (by omega) k F)

theorem representative_cover (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (d : Nat) (ha : active r (t+1) d) (i : Fin (2^d)) (hDeep : root r (t+1)<d) (k : Nat) (c : Bool) (F : FormulaWires (2^r)) (v : Fin (2^r)) :
    bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) k c F v=.bot ∨
      ∃b : Fin 5,representativeFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d k c F b v=
        bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) k c F v := by
  let q := tagIndex r (t+1) (bagTag r (t+1) d ha i)
  let l := stateLayout r hr (t+1) (by omega)
  let e := l.inclusion q
  let U := columns r hr (t+1) (by omega) k F
  cases hLocate : e.locate v with
  | none => exact Or.inl (RoutedSourceUpper.source_none e c (fun _ => true) U v hLocate)
  | some j =>
    have hBlock := Layout.locate_some_block l q v j hLocate
    let port := (routingTargetLayout r hr t ht).split v
    let f := port.1
    have hTarget : routingTarget r hr t ht f=q := (routing_target_split r hr t ht v).trans hBlock
    have hPos : 0<routingLength r t f := Nat.lt_of_le_of_lt (Nat.zero_le port.2.val) port.2.isLt
    have hf : incomingPositive r hr t ht q f := ⟨hTarget,hPos⟩
    have hRep := representativeFamily_source r hr t ht d ha i hDeep k c F f hf
    have hAt := fragmentFamily_at r hr t ht F f k c port.2
    have hPlace : (routingTargetLayout r hr t ht).place f port.2=v := (routingTargetLayout r hr t ht).join_split v
    rw [hPlace] at hAt
    have hBag := RoutedSourceUpper.source_some e c (fun _ => true) U v j hLocate rfl
    exact Or.inr ⟨routingCode r t d f,(congrFun hRep v).trans (hAt.trans hBag.symm)⟩
end MlkPsim.LK.PatersonRankInvariant
