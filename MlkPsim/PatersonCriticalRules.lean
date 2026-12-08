import MlkPsim.PatersonCriticalUnion
import MlkPsim.FiniteCoverUpper
import MlkPsim.PatersonBagProjection
import MlkPsim.FiniteUpperMonotonicity

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def criticalCoverRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [upper false (r+2) (criticalSlotSum r t d) (criticalUnionFamily r hr t ht d ha i c F)]
      [upper false (r+2) (criticalSlotSum r t d) (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c) c F)] :=
  FiniteCoverUpper.prove (r+2) (criticalSlotSum r t d)
    (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c) c F)
    (representativeFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d (RankIntervals.address r d i.val 1 c) c F)
    (representative_cover r hr t ht d ha i (by omega) (RankIntervals.address r d i.val 1 c) c F)

def criticalMonotoneRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [upper false (r+2) (criticalSlotSum r t d) (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c) c F)]
      [upper false (r+2) (StrangerBudget.budget r (t+1) d 1)
        (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c) c F)] :=
  FiniteUpperMonotonicity.prove (r+2) (criticalSlotSum r t d) (StrangerBudget.budget r (t+1) d 1) (criticalSlotSum_le_next r hr t ht d ha hDeep)
    (bagFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) (RankIntervals.address r d i.val 1 c) c F)

set_option maxRecDepth 4096 in
theorem criticalCoverRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (criticalCoverRule r hr t ht d ha i hDeep F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CV,dV,_hCV,hCover⟩ := FiniteCoverUpper.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CV*4^dV*(2^r)^dV*(2*CC*(2^r)^dC)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i hDeep K F hK hInput c
  let M := 2*CC*(2^r)^dC*K
  let q := tagIndex r (t+1) (bagTag r (t+1) d ha i)
  let k := RankIntervals.address r d i.val 1 c
  let FS := representativeFamily r hr t ht q d k c F
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFS (b : Fin 5) (v : Fin (2^r)) : (FS b v).size≤M := by
    have hs := representativeFamily_size r hr t ht K F hK hInput q d k c b v
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [M,Nat.mul_assoc] using hm)
  have hs := hCover (r+2) (2^r) (criticalSlotSum r t d) M (bagFamily r hr t ht q k c F) FS
    (representative_cover r hr t ht d ha i (by omega) k c F) hM hFS
  change (criticalCoverRule r hr t ht d ha i hDeep F c).symbols≤_ at hs
  have hScale (A b X : Nat) : A*(2^(r+2))^b*X=(A*4^b)*(2^r)^b*X := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)*X=_
    ac_rfl
  rw [hScale] at hs
  have hm := Nat.mul_le_mul_right K (hg r 0)
  simp only [M,Nat.mul_assoc,Nat.add_zero] at hs hm ⊢
  exact Nat.le_trans hs hm

set_option maxRecDepth 4096 in
theorem criticalMonotoneRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) (hDeep : root r (t+1)<d) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (criticalMonotoneRule r hr t ht d ha i hDeep F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  have hg : DyadicGrowth.Bound (fun r _ => 8*((2^30*4^24)*(2^r)^24*(2*CC*(2^r)^dC))) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i hDeep K F hK hInput c
  let M := 2*CC*(2^r)^dC*K
  let q := tagIndex r (t+1) (bagTag r (t+1) d ha i)
  let k := RankIntervals.address r d i.val 1 c
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hFamily (v : Fin (2^r)) : (bagFamily r hr t ht q k c F v).size≤M := by
    have hs := bagFamily_size r hr t ht K F hK hInput q k c v
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (hColumn r))
    exact Nat.le_trans hs (by simpa only [M,Nat.mul_assoc] using hm)
  have hs := FiniteUpperMonotonicity.prove_symbols (r+2) (criticalSlotSum r t d) (StrangerBudget.budget r (t+1) d 1) M
    (criticalSlotSum_le_next r hr t ht d ha hDeep) (bagFamily r hr t ht q k c F) hM hFamily
  change (criticalMonotoneRule r hr t ht d ha i hDeep F c).symbols≤_ at hs
  have hScale (A b X : Nat) : A*(2^(r+2))^b*X=(A*4^b)*(2^r)^b*X := by
    rw [Nat.pow_add,Nat.mul_pow]
    change A*((2^r)^b*4^b)*X=_
    ac_rfl
  rw [hScale] at hs
  have hm := Nat.mul_le_mul_right K (hg r 0)
  simp only [M,Nat.mul_assoc,Nat.add_zero] at hs hm ⊢
  exact Nat.le_trans hs hm
end MlkPsim.LK.PatersonRankInvariant
