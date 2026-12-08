import MlkPsim.PatersonParentCriticalFragment
import MlkPsim.PatersonFragmentFineRule

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

noncomputable def parentOuterSource (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (StrangerBudget.budget r t d 1)
      (stateBagFamily r hr t ht (tagIndex r t (bagTag r t d ha p)) (by rw [tagIndex_read,bagTag_level]; omega)
        (columns r hr t (Nat.le_of_lt ht) (RankIntervals.outerBoundary r d p c) F))] :=
  DAG.castProof rfl (by rw [stateBagFamily_upper]) (parentOuterProof r hr t (Nat.le_of_lt ht) d ha p F c)

theorem parentOuterSource_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d
    (ha : active r t d) (p : Fin (2^d)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c,
      (parentOuterSource r hr t ht d ha p F c).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := parentOuterProof_polynomial
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha p K F hK hInput c
  simpa only [parentOuterSource,DAG.castProof_symbols] using h r hr t (Nat.le_of_lt ht) d ha p K F hK hInput c

noncomputable def parentFineFragment (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : root r (t+1)≤d) (hNext : d<bottom (t+1)) (p : Fin (2^d))
    (F : FormulaWires (2^r)) (c : Bool) (s : Fin 4) (sides : s.val=1 ∨ s.val=2) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (5*StrangerBudget.budget r t d 1/600)
      (fragmentColumn r hr t ht F (parentFragment r t d ha p s) (RankIntervals.outerBoundary r d p c))] := by
  let f := parentFragment r t d ha p s
  have hLevel : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=d+1 := by
    rw [parentFragment_read,tagIndex_read,bagTag_level]
  have hDepth : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1=d := by omega
  have h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0 := by omega
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=root r t+1) := by omega
  have hNext' : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1) := by omega
  have sides' : ((routingFragments r t).read f).2.val=1 ∨ ((routingFragments r t).read f).2.val=2 := by rw [parentFragment_read]; exact sides
  have source : Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper c (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1) 1)
        (stateBagFamily r hr t ht ((routingFragments r t).read f).1 h0
          (columns r hr t (Nat.le_of_lt ht) (RankIntervals.outerBoundary r d p c) F))] :=
    DAG.castProof rfl (by
      simp only [stateBagFamily_upper]
      dsimp only [f]
      rw [parentFragment_read,tagIndex_read,bagTag_level,Nat.add_sub_cancel]) (parentOuterSource r hr t ht d ha p F c)
  exact DAG.castProof rfl (by rw [hDepth])
    ((fragmentFineRule r hr t ht F f h0 hR hNext' sides' c (RankIntervals.outerBoundary r d p c) 1 (Nat.le_refl _)).applyUnder source)

theorem parentFineFragment_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d
    (ha : active r t d) (hRoot : root r (t+1)≤d) (hNext : d<bottom (t+1)) (p : Fin (2^d)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀c s (sides : s.val=1 ∨ s.val=2),
      (parentFineFragment r hr t ht d ha hRoot hNext p F c s sides).symbols≤C*(2^r)^a*K := by
  obtain ⟨CS,dS,_hCS,hSource⟩ := parentOuterSource_polynomial
  obtain ⟨CR,dR,_hCR,hRule⟩ := fragmentFineRule_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CS*(2^r)^dS+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha hRoot hNext p K F hK hInput c s sides
  have hp := hSource r hr t ht d ha p K F hK hInput c
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  let f := parentFragment r t d ha p s
  have hLevel : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=d+1 := by
    rw [parentFragment_read,tagIndex_read,bagTag_level]
  have h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0 := by omega
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=root r t+1) := by omega
  have hNext' : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1) := by omega
  have sides' : ((routingFragments r t).read f).2.val=1 ∨ ((routingFragments r t).read f).2.val=2 := by rw [parentFragment_read]; exact sides
  have hh := hRule r hr t ht K F hK hInput f h0 hR hNext' sides' c (RankIntervals.outerBoundary r d p c) 1 (Nat.le_refl _)
  dsimp only [f] at hh
  have hb : (parentFineFragment r hr t ht d ha hRoot hNext p F c s sides).symbols≤
      (CS*(2^r)^dS+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI))*K := by
    unfold parentFineFragment
    dsimp only
    simp only [DAG.castProof_symbols]
    apply Nat.le_trans (GlobalCounting.applyUnder_symbols_le _ _)
    simp only [DAG.castProof_symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero]
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hi hh ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
