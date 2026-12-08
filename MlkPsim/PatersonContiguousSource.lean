import MlkPsim.PatersonRoutingFragments
import MlkPsim.QuadLayout
import MlkPsim.RefinedBlockLayout

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem quad_eta (f : Fin 4 → Nat) (s : Fin 4) : quad (f 0) (f 1) (f 2) (f 3) s=f s := by
  by_cases h0 : s.val=0
  · have he : s=0 := Fin.ext h0; cases he; rfl
  · by_cases h1 : s.val=1
    · have he : s=1 := Fin.ext h1; cases he; rfl
    · by_cases h2 : s.val=2
      · have he : s=2 := Fin.ext h2; cases he; rfl
      · have he : s=3 := Fin.ext (by have := s.isLt; omega); cases he; rfl

def quadLayout (f : Fin 4 → Nat) : Layout f (f 0+f 1+f 2+f 3) :=
  (QuadLayout.layout (f 0) (f 1) (f 2) (f 3)).retag (widthIso (quad_eta f))

theorem quadLayout_place_value (f : Fin 4 → Nat) (s : Fin 4) (j : Fin (f s)) :
    ((quadLayout f).place s j).val=QuadLayout.offset (f 0) (f 1) (f 2) s+j.val := by
  simp only [quadLayout,Layout.place,Layout.retag,widthIso,QuadLayout.layout,QuadLayout.join,Fin.coe_cast]

theorem castTotal_place_value {B N M : Nat} {w : Fin B → Nat} (h : N=M) (l : Layout w N) (b : Fin B) (i : Fin (w b)) :
    ((l.castTotal h).place b i).val=(l.place b i).val := by cases h; rfl

theorem outgoing_four_width (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (b : Fin (stageEnumeration r t).values.length) :
    outgoingSize ((stageEnumeration r t).read b) 0+outgoingSize ((stageEnumeration r t).read b) 1+
      outgoingSize ((stageEnumeration r t).read b) 2+outgoingSize ((stageEnumeration r t).read b) 3=operationWidths r hr t ht b :=
  (sum_four _).symm.trans (outgoingSize_mass r hr t ht b)

def rowLayout (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (b : Fin (stageEnumeration r t).values.length) :
    Layout (outgoingSize ((stageEnumeration r t).read b)) (operationWidths r hr t ht b) :=
  (quadLayout (outgoingSize ((stageEnumeration r t).read b))).castTotal (outgoing_four_width r hr t ht b)

theorem rowLayout_place_value (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (b : Fin (stageEnumeration r t).values.length)
    (s : Fin 4) (i : Fin (outgoingSize ((stageEnumeration r t).read b) s)) :
    ((rowLayout r hr t ht b).place s i).val=QuadLayout.offset
      (outgoingSize ((stageEnumeration r t).read b) 0) (outgoingSize ((stageEnumeration r t).read b) 1)
      (outgoingSize ((stageEnumeration r t).read b) 2) s+i.val := by
  rw [rowLayout,castTotal_place_value]
  exact quadLayout_place_value _ s i

def contiguousIso (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : PortIso (operationWidths r hr t ht) (routingLength r t) :=
  RefinedBlocks.iso (operationWidths r hr t ht) (fun b => outgoingSize ((stageEnumeration r t).read b))
    (routingFragments r t) (rowLayout r hr t ht)

def contiguousSourceLayout (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) : Layout (routingLength r t) (2^r) :=
  RefinedBlocks.layout (operationWidths r hr t ht) (fun b => outgoingSize ((stageEnumeration r t).read b))
    (routingFragments r t) (rowLayout r hr t ht) (operationLayout r hr t ht)

theorem contiguousSourceLayout_place (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (f : Fin (routingFragments r t).values.length) (i : Fin (routingLength r t f)) :
    (contiguousSourceLayout r hr t ht).place f i=(operationLayout r hr t ht).place ((routingFragments r t).read f).1
      ((rowLayout r hr t ht ((routingFragments r t).read f).1).place ((routingFragments r t).read f).2 ⟨i.val,i.isLt⟩) :=
  RefinedBlocks.place_eq (operationWidths r hr t ht) (fun b => outgoingSize ((stageEnumeration r t).read b))
    (routingFragments r t) (rowLayout r hr t ht) (operationLayout r hr t ht) f i
end MlkPsim.Network.Paterson
