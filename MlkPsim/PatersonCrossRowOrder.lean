import MlkPsim.PatersonCrossRowCase
import MlkPsim.RankCaseEliminationBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

noncomputable def crossRowImplication (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (i j : Fin (2^r)) (hRows : (terminalRow r hr i).val<(terminalRow r hr j).val) :
    Proof [] [BalancedCountingCertificates.implies ((completedNetwork r hr).runFormula F i) ((completedNetwork r hr).runFormula F j)] :=
  RankCaseElimination.prove (r+2) (Nat.pow_le_pow_right (by decide) (by omega)) F _ (crossRowCase r hr F i j hRows)

noncomputable def crossRowOrder (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (i j : Fin (2^r)) (hRows : (terminalRow r hr i).val<(terminalRow r hr j).val) :
    Proof [(completedNetwork r hr).runFormula F i] [(completedNetwork r hr).runFormula F j] :=
  BalancedCountingCertificates.useImp _ _ (crossRowImplication r hr F i j hRows)

theorem crossRowImplication_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀i j (hRows : (terminalRow r hr i).val<(terminalRow r hr j).val),
      (crossRowImplication r hr F i j hRows).symbols≤C*(2^r)^a*K := by
  obtain ⟨CP,dP,_hCP,hCase⟩ := crossRowCase_polynomial
  obtain ⟨CE,dE,_hCE,hEliminate⟩ := RankCaseElimination.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CE*4^dE*(2^r)^dE*(CP*(2^r)^dP+2)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr K F hK hInput i j hRows
  let P := CP*(2^r)^dP*K
  have hs := hEliminate (r+2) (2^r) (Nat.pow_le_pow_right (by decide) (by omega)) K P F
    (BalancedCountingCertificates.implies ((completedNetwork r hr).runFormula F i) ((completedNetwork r hr).runFormula F j))
    (crossRowCase r hr F i j hRows) hK hInput (hCase r hr K F hK hInput i j hRows)
  change (crossRowImplication r hr F i j hRows).symbols≤_ at hs
  have hInside : K+P+1≤(CP*(2^r)^dP+2)*K := ClosedBoundaryCase.with_one_budget _ K hK
  have hBound := Nat.le_trans hs (Nat.mul_le_mul_left (CE*(2^(r+2))^dE) hInside)
  have hScale : CE*(2^(r+2))^dE*((CP*(2^r)^dP+2)*K)=
      (CE*4^dE*(2^r)^dE*(CP*(2^r)^dP+2))*K := by
    rw [Nat.pow_add,Nat.mul_pow]
    change CE*((2^r)^dE*4^dE)*((CP*(2^r)^dP+2)*K)=_
    ac_rfl
  have hGrowth := Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0)
  exact Nat.le_trans hBound (Nat.le_trans (Nat.le_of_eq hScale) hGrowth)

theorem crossRowOrder_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀i j (hRows : (terminalRow r hr i).val<(terminalRow r hr j).val),
      (crossRowOrder r hr F i j hRows).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := crossRowImplication_polynomial
  refine ⟨20*C,a,by omega,?_⟩
  intro r hr K F hK hInput i j hRows
  have hs := ContextImplicationEnds.useImp_bound _ _ (crossRowImplication r hr F i j hRows)
  change (crossRowOrder r hr F i j hRows).symbols≤_ at hs
  exact Nat.le_trans hs (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 20 (h r hr K F hK hInput i j hRows))
end MlkPsim.LK.PatersonRankInvariant
