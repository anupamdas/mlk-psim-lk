import MlkPsim.PatersonParentMiddleLocalBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem stateBagFamily_upper (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r)
    (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0)
    (F : FormulaWires (2^r)) (k L : Nat) (c : Bool) :
    upper c (r+2) L (stateBagFamily r hr t ht b h0 (columns r hr t (Nat.le_of_lt ht) k F))=
      upper c (r+2) L (bagColumns r hr t (Nat.le_of_lt ht) F b k) := by
  rw [←NetworkFormulaCast.upper_pull (stageWidths_bag r t b h0).symm c (r+2) L
    (bagColumns r hr t (Nat.le_of_lt ht) F b k)]
  rfl

noncomputable def parentMiddleSource (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (parentMiddleAllowance r t d)
      (stateBagFamily r hr t ht (tagIndex r t (bagTag r t d ha p)) (by rw [tagIndex_read,bagTag_level]; omega)
        (columns r hr t (Nat.le_of_lt ht) (RankIntervals.midpoint r d p) F))] :=
  DAG.castProof rfl (by rw [stateBagFamily_upper]) (parentMiddleLocal r hr t (Nat.le_of_lt ht) d ha p F c)

theorem parentMiddleSource_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d
    (ha : active r t d) (p : Fin (2^d)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (parentMiddleSource r hr t ht d ha p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := parentMiddleLocal_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha p K F hK hInput c
  simpa only [parentMiddleSource,DAG.castProof_symbols] using h r hr t (Nat.le_of_lt ht) d ha p K F hK hInput c
end MlkPsim.LK.PatersonRankInvariant
