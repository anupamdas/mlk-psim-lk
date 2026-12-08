import MlkPsim.PatersonTerminalTreeRouting
import MlkPsim.PatersonCandidateCertificates

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

noncomputable def completedMembership (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r)) (v : Fin (2^r)) :
    Proof [] [.conj ((completedNetwork r hr).runFormula
      (RankCutNetworkCertificates.inputs r (RankIntervals.lower r (terminalRootLevel r) (terminalRow r hr v)) F) v)
      (.neg ((completedNetwork r hr).runFormula
        (RankCutNetworkCertificates.inputs r (RankIntervals.upper r (terminalRootLevel r) (terminalRow r hr v)) F) v))] :=
  DAG.castProof rfl (by unfold terminalMembershipFormula; rw [terminal_place_parts])
    (terminalMembership r hr F (terminalRow r hr v) (terminalColumn r hr v))

noncomputable def completedLowerProof (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r)) (v : Fin (2^r)) :
    Proof [] [(completedNetwork r hr).runFormula
      (RankCutNetworkCertificates.inputs r (RankIntervals.lower r (terminalRootLevel r) (terminalRow r hr v)) F) v] :=
  (ConjunctionContext.first _ _).applyUnder (completedMembership r hr F v)

noncomputable def completedUpperProof (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r)) (v : Fin (2^r)) :
    Proof [] [.neg ((completedNetwork r hr).runFormula
      (RankCutNetworkCertificates.inputs r (RankIntervals.upper r (terminalRootLevel r) (terminalRow r hr v)) F) v)] :=
  (ConjunctionContext.second _ _).applyUnder (completedMembership r hr F v)

theorem completedBoundary_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀v,
      (completedLowerProof r hr F v).symbols≤C*(2^r)^a*K ∧ (completedUpperProof r hr F v).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := terminalMembership_polynomial
  refine ⟨30*C,a,by omega,?_⟩
  intro r hr K F hK hInput v
  have hp : (completedMembership r hr F v).symbols≤C*(2^r)^a*K := by
    simpa only [completedMembership,DAG.castProof_symbols] using h r hr K F hK hInput _ _
  have hFirst := ConjunctionContext.firstUnder_bound (completedMembership r hr F v)
  have hSecond := ConjunctionContext.secondUnder_bound (completedMembership r hr F v)
  have hm := Nat.mul_le_mul_left 30 hp
  constructor
  · exact Nat.le_trans hFirst (by simpa only [Nat.mul_assoc] using hm)
  · exact Nat.le_trans hSecond (by simpa only [Nat.mul_assoc] using hm)

theorem completedFormula_size_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀v,((completedNetwork r hr).runFormula F v).size≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := Net.formula_size_polynomial (completedDepthConstant 600) 1 0
  refine ⟨C,a,hC,?_⟩
  intro r hr K F hK hInput v
  exact h r _ K (completedNetwork r hr) F (completedNetwork_depth r hr) hK (by simpa only [Nat.pow_zero,Nat.one_mul] using hInput) v
end MlkPsim.LK.PatersonRankInvariant
