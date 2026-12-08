import MlkPsim.PatersonHigherUnion
import MlkPsim.FiniteCoverUpper
import MlkPsim.PatersonBagProjection
import MlkPsim.FiniteUpperMonotonicity

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def higherCoverRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (j : Nat) (hj : 2≤j) (hjd : j≤d-root r (t+1)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [upper false (r+2) (slotSum r t d j) (higherUnionFamily r hr t ht d ha i j c F)]
      [upper false (r+2) (slotSum r t d j) (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c) c F)] :=
  FiniteCoverUpper.prove (r+2) (slotSum r t d j)
    (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c) c F)
    (representativeFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d (RankIntervals.address r d i.val j c) c F)
    (representative_cover r hr t ht d ha i (by omega) (RankIntervals.address r d i.val j c) c F)

def higherMonotoneRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (j : Nat) (hj : 2≤j) (hjd : j≤d-root r (t+1)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [upper false (r+2) (slotSum r t d j) (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c) c F)]
      [upper false (r+2) (StrangerBudget.budget r (t+1) d j)
        (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c) c F)] :=
  FiniteUpperMonotonicity.prove (r+2) (slotSum r t d j) (StrangerBudget.budget r (t+1) d j) (slotSum_le_next r t d j (by omega) (by omega))
    (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val j c) c F)

theorem higherCoverRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) j (hj : 2≤j) (hjd : j≤d-root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (higherCoverRule r hr t ht d ha i j hj hjd F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CV,dV,_hCV,hCover⟩ := FiniteCoverUpper.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CV*4^dV*(2^r)^dV*(2*CC*(2^r)^dC)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i j hj hjd K F hK hInput c
  let M := 2*CC*(2^r)^dC*K
  let q := tagIndex r (t+1) (bagTag r (t+1) d ha i)
  let k := RankIntervals.address r d i.val j c
  let FS := representativeFamily r hr t ht q d k c F
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFS (b : Fin 5) (v : Fin (2^r)) : (FS b v).size≤M := by
    have hs := representativeFamily_size r hr t ht K F hK hInput q d k c b v
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [M,Nat.mul_assoc] using hm)
  have hs := hCover (r+2) (2^r) (slotSum r t d j) M (bagFamily r hr t ht q k c F) FS
    (representative_cover r hr t ht d ha i (by omega) k c F) hM hFS
  change (higherCoverRule r hr t ht d ha i j hj hjd F c).symbols≤_ at hs
  have hScale (A b X : Nat) : A*(2^(r+2))^b*X=(A*4^b)*(2^r)^b*X := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)*X=_
    ac_rfl
  rw [hScale] at hs
  have hm := Nat.mul_le_mul_right K (hg r 0)
  simp only [M,Nat.mul_assoc,Nat.add_zero] at hs hm ⊢
  exact Nat.le_trans hs hm

theorem higherMonotoneRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) j (hj : 2≤j) (hjd : j≤d-root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (higherMonotoneRule r hr t ht d ha i j hj hjd F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  have hg : DyadicGrowth.Bound (fun r _ => 8*((2^30*4^24)*(2^r)^24*(2*CC*(2^r)^dC))) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i j hj hjd K F hK hInput c
  let M := 2*CC*(2^r)^dC*K
  let q := tagIndex r (t+1) (bagTag r (t+1) d ha i)
  let k := RankIntervals.address r d i.val j c
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFamily (v : Fin (2^r)) : (bagFamily r hr t ht q k c F v).size≤M := by
    have hs := bagFamily_size r hr t ht K F hK hInput q k c v
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [M,Nat.mul_assoc] using hm)
  have hs := FiniteUpperMonotonicity.prove_symbols (r+2) (slotSum r t d j) (StrangerBudget.budget r (t+1) d j) M
    (slotSum_le_next r t d j (by omega) (by omega)) (bagFamily r hr t ht q k c F) hM hFamily
  change (higherMonotoneRule r hr t ht d ha i j hj hjd F c).symbols≤_ at hs
  have hScale (A b X : Nat) : A*(2^(r+2))^b*X=(A*4^b)*(2^r)^b*X := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)*X=_
    ac_rfl
  rw [hScale] at hs
  have hm := Nat.mul_le_mul_right K (hg r 0)
  simp only [M,Nat.mul_assoc,Nat.add_zero] at hs hm ⊢
  exact Nat.le_trans hs hm
end MlkPsim.LK.PatersonRankInvariant
