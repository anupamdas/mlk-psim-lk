import MlkPsim.PatersonCompletedMembership
import MlkPsim.ClosedBoundaryCase

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem crossRow_boundary (r : Nat) (hr : 8≤r) (i j : Fin (2^r)) (hRows : (terminalRow r hr i).val<(terminalRow r hr j).val) :
    RankIntervals.upper r (terminalRootLevel r) (terminalRow r hr i)≤RankIntervals.lower r (terminalRootLevel r) (terminalRow r hr j) :=
  Nat.mul_le_mul_right (treeSize r (terminalRootLevel r)) (Nat.succ_le_of_lt hRows)

theorem crossRow_before (r : Nat) (hr : 8≤r) (i j : Fin (2^r))
    (hRows : (terminalRow r hr i).val<(terminalRow r hr j).val) (k : Nat)
    (hLater : ¬k≤RankIntervals.lower r (terminalRootLevel r) (terminalRow r hr j)) :
    RankIntervals.upper r (terminalRootLevel r) (terminalRow r hr i)≤k := by
  have h := crossRow_boundary r hr i j hRows
  omega

noncomputable def crossRowCase (r : Nat) (hr : 8≤r) (F : FormulaWires (2^r))
    (i j : Fin (2^r)) (hRows : (terminalRow r hr i).val<(terminalRow r hr j).val) (k : Nat) (hk : k≤2^r) :
    Proof [RankCutNetworkCertificates.zeroCase r k F]
      [BalancedCountingCertificates.implies ((completedNetwork r hr).runFormula F i) ((completedNetwork r hr).runFormula F j)] := by
  by_cases hLater : k≤RankIntervals.lower r (terminalRootLevel r) (terminalRow r hr j)
  · exact ClosedBoundaryCase.fromLower (completedLowerProof r hr F j)
      (RankCutNetworkCertificates.nesting r k _ hLater (completedNetwork r hr) F j)
      (RankCutNetworkCertificates.rankToInput r k (Nat.le_refl _) hk (completedNetwork r hr) F j)
  · exact ClosedBoundaryCase.fromUpper (completedUpperProof r hr F i)
      (RankCutNetworkCertificates.nesting r _ k (crossRow_before r hr i j hRows k hLater) (completedNetwork r hr) F i)
      (RankCutNetworkCertificates.inputToRank r k (Nat.le_refl _) hk (completedNetwork r hr) F i)

theorem crossRowCase_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀i j (hRows : (terminalRow r hr i).val<(terminalRow r hr j).val) k (hk : k≤2^r),
      (crossRowCase r hr F i j hRows k hk).symbols≤C*(2^r)^a*K := by
  obtain ⟨CB,dB,_hCB,hBoundary⟩ := completedBoundary_polynomial
  obtain ⟨CN,dN,_hCN,hNest⟩ := RankCutNetworkCertificates.nesting_polynomial (completedDepthConstant 600)
  obtain ⟨CP,dP,_hCP,hPositive⟩ := RankCutNetworkCertificates.rankToInput_polynomial (completedDepthConstant 600)
  obtain ⟨CQ,dQ,_hCQ,hNegative⟩ := RankCutNetworkCertificates.inputToRank_polynomial (completedDepthConstant 600)
  obtain ⟨CS,dS,_hCS,hSize⟩ := completedFormula_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 200000*(CB*(2^r)^dB+CN*(2^r)^dN+
      CP*(2^r)^dP+CQ*(2^r)^dQ+2*(CS*(2^r)^dS)+1)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr K F hK hInput i j hRows k hk
  have hBi := (hBoundary r hr K F hK hInput i).2
  have hBj := (hBoundary r hr K F hK hInput j).1
  have hSi := hSize r hr K F hK hInput i
  have hSj := hSize r hr K F hK hInput j
  have hP := hPositive r _ (Nat.le_refl _) k hk K (completedNetwork r hr) F (completedNetwork_depth r hr) hK hInput j
  have hQ := hNegative r _ (Nat.le_refl _) k hk K (completedNetwork r hr) F (completedNetwork_depth r hr) hK hInput i
  have hPB := Nat.le_trans hP (Nat.mul_le_mul_right K (Nat.le_add_right (CP*(2^r)^dP) (CQ*(2^r)^dQ)))
  have hQB := Nat.le_trans hQ (Nat.mul_le_mul_right K (Nat.le_add_left (CQ*(2^r)^dQ) (CP*(2^r)^dP)))
  have hFactor := ClosedBoundaryCase.factor_cost 200000 (CB*(2^r)^dB) (CN*(2^r)^dN)
    (CP*(2^r)^dP) (CQ*(2^r)^dQ) (CS*(2^r)^dS) K
  have hb : (crossRowCase r hr F i j hRows k hk).symbols≤
      (200000*(CB*(2^r)^dB+CN*(2^r)^dN+CP*(2^r)^dP+CQ*(2^r)^dQ+2*(CS*(2^r)^dS)+1))*K := by
    unfold crossRowCase
    split
    · rename_i hLater
      have hn := hNest r _ k _ hLater K (completedNetwork r hr) F (completedNetwork_depth r hr) hK hInput j
      have hCost := ClosedBoundaryCase.fromLower_symbols (I:=(completedNetwork r hr).runFormula F i)
        (completedLowerProof r hr F j) (RankCutNetworkCertificates.nesting r k _ hLater (completedNetwork r hr) F j)
        (RankCutNetworkCertificates.rankToInput r k (Nat.le_refl _) hk (completedNetwork r hr) F j)
      have hCombine := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hBj hn) hPB) hSi) hSj) hK
      exact Nat.le_trans hCost (Nat.le_trans (Nat.mul_le_mul_left 200000 hCombine) (Nat.le_of_eq hFactor))
    · rename_i hLater
      have hn := hNest r _ _ k (crossRow_before r hr i j hRows k hLater) K (completedNetwork r hr) F (completedNetwork_depth r hr) hK hInput i
      have hCost := ClosedBoundaryCase.fromUpper_symbols (J:=(completedNetwork r hr).runFormula F j)
        (completedUpperProof r hr F i) (RankCutNetworkCertificates.nesting r _ k (crossRow_before r hr i j hRows k hLater) (completedNetwork r hr) F i)
        (RankCutNetworkCertificates.inputToRank r k (Nat.le_refl _) hk (completedNetwork r hr) F i)
      have hCombine := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hBi hn) hQB) hSi) hSj) hK
      exact Nat.le_trans hCost (Nat.le_trans (Nat.mul_le_mul_left 200000 hCombine) (Nat.le_of_eq hFactor))
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
