import MlkPsim.PatersonFragmentEndpoints

namespace MlkPsim.Network.Paterson
open DependentParallel

def outgoingTarget (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (p : StageTag r t) (s : Fin 4) : StageTag r (t+1) :=
  if h0 : tagLevel p=0 then
    if h : root r t<root r (t+1) then
      if s.val=0 then splitColdTarget r hr t p h0 h false
      else if s.val=1 then splitRootTarget r hr t ht p h0 h false
      else if s.val=2 then splitColdTarget r hr t p h0 h true
      else splitRootTarget r hr t ht p h0 h true
    else if hp : (root r t)%2=t%2 then stableColdTarget r hr t p h0 h
    else if s.val=0 then stableRootTarget r hr t ht p h0 h hp else stableColdTarget r hr t p h0 h
  else if hR : root r t<root r (t+1) ∧ tagLevel p=root r t+1 then
    coldTag r (t+1) ⟨0,Nat.two_pow_pos _⟩
  else if _hNext : bottom (t+1)≤tagLevel p-1 then parentTarget r hr t ht p h0 hR
  else if s.val=1 then nearTarget r hr t ht p h0 (by omega) false
  else if s.val=2 then nearTarget r hr t ht p h0 (by omega) true
  else parentTarget r hr t ht p h0 hR

def fragmentSource (B : Nat) (f : Fin (B*4)) : Fin B := ⟨f.val/4,by have := f.isLt; omega⟩
def fragmentSlot {B : Nat} (f : Fin (B*4)) : Fin 4 := ⟨f.val%4,Nat.mod_lt _ (by decide)⟩
def fragmentLength (r t : Nat) (f : Fin ((stageEnumeration r t).values.length*4)) :=
  outgoingSize ((stageEnumeration r t).read (fragmentSource _ f)) (fragmentSlot f)
def fragmentDestination (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (f : Fin ((stageEnumeration r t).values.length*4)) :=
  tagIndex r (t+1) (outgoingTarget r hr t ht ((stageEnumeration r t).read (fragmentSource _ f)) (fragmentSlot f))

def outgoingColumn (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (q : StageTag r (t+1)) :=
  ((stageEnumeration r t).values.map (fun p => ((List.finRange 4).map
    (fun s => if outgoingTarget r hr t ht p s=q then outgoingSize p s else 0)).sum)).sum

end MlkPsim.Network.Paterson
