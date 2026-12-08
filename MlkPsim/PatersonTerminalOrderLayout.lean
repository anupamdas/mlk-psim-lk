import MlkPsim.RectangularLayout
import MlkPsim.PatersonTerminalCleanup

namespace MlkPsim.Network.Paterson
open DependentParallel

def terminalRootLevel (r : Nat) := root r (meetingTime r)
def terminalTreeWidth (r : Nat) := treeSize r (terminalRootLevel r)
def terminalRowCount (r : Nat) := 2^(terminalRootLevel r)

theorem terminalWidths_eq (r : Nat) (hr : 8≤r) (b : Fin (stageEnumeration r (meetingTime r)).values.length) :
    terminalWidths r hr b=if tagLevel ((stageEnumeration r (meetingTime r)).read b)=0 then terminalTreeWidth r else 0 := by
  rw [terminalWidths,rootPairLayer_mergedWidth]
  by_cases h0 : tagLevel ((stageEnumeration r (meetingTime r)).read b)=0
  · rw [if_pos h0,if_pos h0,terminal_root_total r hr]
    rfl
  · have hR := (terminal_tag_cases r hr ((stageEnumeration r (meetingTime r)).read b)).resolve_left h0
    rw [if_neg h0,if_neg h0,if_pos hR]

def terminalColdIndex (r : Nat) (i : Fin (terminalRowCount r)) := tagIndex r (meetingTime r) (coldTag r (meetingTime r) i)
theorem terminalColdIndex_width (r : Nat) (hr : 8≤r) (i : Fin (terminalRowCount r)) :
    terminalWidths r hr (terminalColdIndex r i)=terminalTreeWidth r := by
  rw [terminalWidths_eq,terminalColdIndex,tagIndex_read]
  rfl

theorem terminalPort_cold (r : Nat) (hr : 8≤r) (p : Port (terminalWidths r hr)) :
    tagLevel ((stageEnumeration r (meetingTime r)).read p.1)=0 := by
  have hi := p.2.isLt
  have hw := terminalWidths_eq r hr p.1
  by_cases h0 : tagLevel ((stageEnumeration r (meetingTime r)).read p.1)=0
  · exact h0
  · rw [if_neg h0] at hw
    omega

def terminalPortForward (r : Nat) (hr : 8≤r) (p : Port (terminalWidths r hr)) :
    Port (fun _ : Fin (terminalRowCount r) => terminalTreeWidth r) :=
  ⟨⟨tagPosition ((stageEnumeration r (meetingTime r)).read p.1),tag_cold_bound _ (terminalPort_cold r hr p)⟩,
    ⟨p.2.val,Nat.lt_of_lt_of_le p.2.isLt (Nat.le_of_eq (by rw [terminalWidths_eq,if_pos (terminalPort_cold r hr p)]))⟩⟩

def terminalPortBackward (r : Nat) (hr : 8≤r) (p : Port (fun _ : Fin (terminalRowCount r) => terminalTreeWidth r)) :
    Port (terminalWidths r hr) :=
  ⟨terminalColdIndex r p.1,⟨p.2.val,by rw [terminalColdIndex_width]; exact p.2.isLt⟩⟩

theorem terminalPort_backward_forward (r : Nat) (hr : 8≤r) (p : Port (terminalWidths r hr)) :
    terminalPortBackward r hr (terminalPortForward r hr p)=p := by
  apply port_eq_by_codes
  · apply (stageEnumeration r (meetingTime r)).read_injective
    change (stageEnumeration r (meetingTime r)).read
      (tagIndex r (meetingTime r) (coldTag r (meetingTime r) ⟨tagPosition ((stageEnumeration r (meetingTime r)).read p.1),_⟩))=
      (stageEnumeration r (meetingTime r)).read p.1
    rw [tagIndex_read]
    apply tag_eq_by_codes
    · exact (terminalPort_cold r hr p).symm
    · rfl
  · rfl

theorem terminalPort_forward_backward (r : Nat) (hr : 8≤r) (p : Port (fun _ : Fin (terminalRowCount r) => terminalTreeWidth r)) :
    terminalPortForward r hr (terminalPortBackward r hr p)=p := by
  apply port_eq_by_codes
  · apply Fin.ext
    change tagPosition ((stageEnumeration r (meetingTime r)).read (tagIndex r (meetingTime r) (coldTag r (meetingTime r) p.1)))=p.1.val
    rw [tagIndex_read]
    rfl
  · rfl

def terminalRootIso (r : Nat) (hr : 8≤r) : PortIso (terminalWidths r hr)
    (fun _ : Fin (terminalRowCount r) => terminalTreeWidth r) where
  forward := terminalPortForward r hr
  backward := terminalPortBackward r hr
  backward_forward := terminalPort_backward_forward r hr
  forward_backward := terminalPort_forward_backward r hr

def terminalRootLayout (r : Nat) (hr : 8≤r) : Layout (fun _ : Fin (terminalRowCount r) => terminalTreeWidth r) (2^r) :=
  (terminalLayout r hr).retag (terminalRootIso r hr)

theorem terminalRootLayout_place (r : Nat) (hr : 8≤r) (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    (terminalRootLayout r hr).place b i=(terminalLayout r hr).place (terminalColdIndex r b)
      ⟨i.val,by rw [terminalColdIndex_width]; exact i.isLt⟩ := rfl

theorem terminalRectangle_size (r : Nat) (hr : 8≤r) : terminalRowCount r*terminalTreeWidth r=2^r :=
  (power_decompose r (terminalRootLevel r) (root_width_bound r hr (meetingTime r) (Nat.le_refl _))).symm

def terminalCanonicalLayout (r : Nat) (hr : 8≤r) : Layout (fun _ : Fin (terminalRowCount r) => terminalTreeWidth r) (2^r) :=
  Layout.castTotal (terminalRectangle_size r hr) (Rectangular.layout _ _ (Nat.two_pow_pos _))

theorem terminalCanonicalLayout_place_value (r : Nat) (hr : 8≤r) (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    ((terminalCanonicalLayout r hr).place b i).val=b.val*terminalTreeWidth r+i.val := by
  rw [terminalCanonicalLayout,castTotal_place_value,Rectangular.place_value]
end MlkPsim.Network.Paterson
