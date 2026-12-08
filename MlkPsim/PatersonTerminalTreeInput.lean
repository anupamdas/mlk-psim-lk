import MlkPsim.PatersonTreeOperationInput
import MlkPsim.PatersonClosedInvariant
import MlkPsim.PatersonCompletedCertificates

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

def terminalInputColumns (r : Nat) (hr : 8≤r) (k : Nat) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r (meetingTime r)).values.length) : FormulaWires (terminalWidths r hr b) :=
  fun i => columns r hr (meetingTime r) (Nat.le_refl _) k F ((terminalLayout r hr).place b i)

theorem wireRoot_terminalInput (r : Nat) (hr : 8≤r) (b : Fin (stageEnumeration r (meetingTime r)).values.length)
    (i : Fin (terminalWidths r hr b)) :
    wireRoot r hr (meetingTime r) (Nat.le_refl _) ((terminalLayout r hr).place b i)=
      tagRoot r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b) :=
  Layout.merging_label (stateLayout r hr (meetingTime r) (Nat.le_refl _))
    (rootPairLayer r (meetingTime r) (terminal_root_active r hr))
    (fun b => tagRoot r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b))
    (fun b => by dsimp only; rw [rootPairLayer_read]; exact rootPairTag_root _ _) b i

theorem treeFormula_terminalInput (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r (meetingTime r)).values.length) (i : Fin (terminalWidths r hr b)) :
    treeFormula r hr (meetingTime r) (Nat.le_refl _) F ((terminalLayout r hr).place b i)=
      .conj (terminalInputColumns r hr (tagLower r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b)) F b i)
        (.neg (terminalInputColumns r hr (tagUpper r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b)) F b i)) := by
  unfold treeFormula
  rw [wireRoot_terminalInput]
  rfl

def terminalRowInputProof (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (stageEnumeration r (meetingTime r)).values.length) (i : Fin (terminalWidths r hr b)) :
    Proof [invariant r hr (meetingTime r) (Nat.le_refl _) F]
      [.conj (terminalInputColumns r hr (tagLower r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b)) F b i)
        (.neg (terminalInputColumns r hr (tagUpper r (meetingTime r) ((stageEnumeration r (meetingTime r)).read b)) F b i))] :=
  DAG.castProof rfl (by rw [treeFormula_terminalInput])
    (treeProjection r hr (meetingTime r) (Nat.le_refl _) F ((terminalLayout r hr).place b i))

theorem terminalRowInputProof_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b i,(terminalRowInputProof r hr F b i).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := treeProjection_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr K F hK hInput b i
  simpa only [terminalRowInputProof,DAG.castProof_symbols] using h r hr _ _ K F hK hInput _
end MlkPsim.LK.PatersonRankInvariant
