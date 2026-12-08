import MlkPsim.PatersonClosedInvariant

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson

noncomputable def terminalProofConstant : Nat := Classical.choose terminalInvariant_polynomial
noncomputable def terminalProofDegree : Nat := Classical.choose (Classical.choose_spec terminalInvariant_polynomial)

theorem terminalProofBound : 1≤terminalProofConstant ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → (terminalInvariant r hr F).symbols≤terminalProofConstant*(2^r)^terminalProofDegree*K :=
  Classical.choose_spec (Classical.choose_spec terminalInvariant_polynomial)

def terminalProofPredicate (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (p : Proof [] [invariant r hr (meetingTime r) (Nat.le_refl _) F]) : Prop :=
  ∀K,1≤K → (∀i,(F i).size≤K) → p.symbols≤terminalProofConstant*(2^r)^terminalProofDegree*K

theorem terminalProofExists (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r)) :
    ∃p,terminalProofPredicate r hr F p :=
  ⟨terminalInvariant r hr F,fun K hK hInput => terminalProofBound.2 r hr K F hK hInput⟩

noncomputable def chosenTerminalInvariant (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r)) :
    Proof [] [invariant r hr (meetingTime r) (Nat.le_refl _) F] :=
  Classical.choose (terminalProofExists r hr F)

theorem chosenTerminalInvariant_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → (chosenTerminalInvariant r hr F).symbols≤C*(2^r)^a*K := by
  refine ⟨terminalProofConstant,terminalProofDegree,terminalProofBound.1,?_⟩
  intro r hr K F hK hInput
  exact Classical.choose_spec (terminalProofExists r hr F) K hK hInput
end MlkPsim.LK.PatersonRankInvariant
