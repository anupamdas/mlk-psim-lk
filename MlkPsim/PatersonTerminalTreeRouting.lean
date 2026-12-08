import MlkPsim.PatersonTerminalTreeLocal
import MlkPsim.PatersonTerminalProofSelection
import MlkPsim.BoundedProofExistence

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem arrangedCleanup_local_runFormula (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    (arrangedCleanup r hr).runFormula F ((terminalCanonicalLayout r hr).place b i)=
      (terminalLocal r hr (terminalColdIndex r b)).runFormula
        (fun j => F ((terminalLayout r hr).place (terminalColdIndex r b) j))
        (LK.PatersonCompletedCertificates.localIndex r hr b i) :=
  Net.point_runFormula _ _ _ _ _ (fun U => by
    rw [arrangedCleanup_place_run,terminalRootLayout_place,terminalNetwork_run]
    rfl) F
end MlkPsim.Network.Paterson

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

attribute [local irreducible] closedInvariant terminalInvariant chosenTerminalInvariant

theorem completed_columns_local (r : Nat) (hr : 8≤r) (k : Nat) (F : FormulaWires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    (completedNetwork r hr).runFormula (RankCutNetworkCertificates.inputs r k F) ((terminalCanonicalLayout r hr).place b i)=
      (terminalLocal r hr (terminalColdIndex r b)).runFormula
        (terminalInputColumns r hr k F (terminalColdIndex r b)) (PatersonCompletedCertificates.localIndex r hr b i) := by
  rw [completedNetwork,Net.then_runFormula,arrangedCleanup_local_runFormula]
  rfl

def terminalMembershipUnder (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    Proof [invariant r hr (meetingTime r) (Nat.le_refl _) F]
      [.conj ((completedNetwork r hr).runFormula (RankCutNetworkCertificates.inputs r (RankIntervals.lower r (terminalRootLevel r) b) F)
        ((terminalCanonicalLayout r hr).place b i))
        (.neg ((completedNetwork r hr).runFormula (RankCutNetworkCertificates.inputs r (RankIntervals.upper r (terminalRootLevel r) b) F)
          ((terminalCanonicalLayout r hr).place b i)))] :=
  DAG.castProof rfl (by
    rw [completed_columns_local,completed_columns_local]
    simp only [tagLower,tagUpper,terminalColdIndex,tagIndex_read,tagRoot,coldTag_level,↓reduceDIte]
    rfl)
    (terminalLocalTreeProof r hr F (terminalColdIndex r b) (PatersonCompletedCertificates.localIndex r hr b i))

theorem terminalMembershipUnder_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀b i,(terminalMembershipUnder r hr F b i).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := terminalLocalTreeProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr K F hK hInput b i
  simpa only [terminalMembershipUnder,DAG.castProof_symbols] using h r hr K F hK hInput _ _

def terminalMembershipFormula (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :=
  Formula.conj ((completedNetwork r hr).runFormula (RankCutNetworkCertificates.inputs r (RankIntervals.lower r (terminalRootLevel r) b) F)
      ((terminalCanonicalLayout r hr).place b i))
    (.neg ((completedNetwork r hr).runFormula (RankCutNetworkCertificates.inputs r (RankIntervals.upper r (terminalRootLevel r) b) F)
      ((terminalCanonicalLayout r hr).place b i)))

theorem terminalMembership_existence : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)),
    ∃p : Proof [] [terminalMembershipFormula r hr F b i],∀K,1≤K → (∀v,(F v).size≤K) → p.symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hPoint⟩ := terminalMembershipUnder_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := chosenTerminalInvariant_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CI*(2^r)^dI+4*(CP*(2^r)^dP)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr F b i
  obtain ⟨p,hp⟩ := BoundedProofExistence.compose_uniform (chosenTerminalInvariant r hr F) (terminalMembershipUnder r hr F b i)
    (CI*(2^r)^dI) (CP*(2^r)^dP) (fun K => 1≤K ∧ ∀v,(F v).size≤K)
    (fun K h => hInv r hr K F h.1 h.2) (fun K h => hPoint r hr K F h.1 h.2 b i)
  refine ⟨p,?_⟩
  intro K hK hInput
  exact Nat.le_trans (hp K ⟨hK,hInput⟩) (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))

noncomputable def terminalMembershipConstant : Nat := Classical.choose terminalMembership_existence
noncomputable def terminalMembershipDegree : Nat := Classical.choose (Classical.choose_spec terminalMembership_existence)

theorem terminalMembershipBound : 1≤terminalMembershipConstant ∧ ∀r (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)),
    ∃p : Proof [] [terminalMembershipFormula r hr F b i],∀K,1≤K → (∀v,(F v).size≤K) →
      p.symbols≤terminalMembershipConstant*(2^r)^terminalMembershipDegree*K :=
  Classical.choose_spec (Classical.choose_spec terminalMembership_existence)

noncomputable def terminalMembership (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    Proof [] [terminalMembershipFormula r hr F b i] := Classical.choose (terminalMembershipBound.2 r hr F b i)

theorem terminalMembership_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀v,(F v).size≤K) → ∀b i,(terminalMembership r hr F b i).symbols≤C*(2^r)^a*K := by
  refine ⟨terminalMembershipConstant,terminalMembershipDegree,terminalMembershipBound.1,?_⟩
  intro r hr K F hK hInput b i
  exact Classical.choose_spec (terminalMembershipBound.2 r hr F b i) K hK hInput
end MlkPsim.LK.PatersonRankInvariant
