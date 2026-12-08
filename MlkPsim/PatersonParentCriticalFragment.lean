import MlkPsim.PatersonParentMiddleSource
import MlkPsim.PatersonContentCriticalBudget
import MlkPsim.PatersonFragmentOverflow

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def parentFragment (r t d : Nat) (ha : active r t d) (p : Fin (2^d)) (s : Fin 4) :=
  (routingFragments r t).index ⟨tagIndex r t (bagTag r t d ha p),s⟩

theorem parentFragment_read (r t d : Nat) (ha : active r t d) (p : Fin (2^d)) (s : Fin 4) :
    (routingFragments r t).read (parentFragment r t d ha p s)=⟨tagIndex r t (bagTag r t d ha p),s⟩ :=
  (routingFragments r t).read_index _

def parentOverflowAllowance (r t d : Nat) :=
  parentMiddleAllowance r t d-content r t d/2+(content r t d/2)/600

noncomputable def parentCriticalFragment (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : root r (t+1)≤d) (hNext : d<bottom (t+1)) (p : Fin (2^d))
    (F : FormulaWires (2^r)) (c : Bool) (s : Fin 4) (hs : s.val=if c then 2 else 1) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (parentOverflowAllowance r t d)
      (fragmentColumn r hr t ht F (parentFragment r t d ha p s) (RankIntervals.midpoint r d p))] := by
  let f := parentFragment r t d ha p s
  have hLevel : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=d+1 := by
    rw [parentFragment_read,tagIndex_read,bagTag_level]
  have hDepth : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1=d := by omega
  have h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0 := by omega
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=root r t+1) := by omega
  have hNext' : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1) := by omega
  have hs' : ((routingFragments r t).read f).2.val=if c then 2 else 1 := by rw [parentFragment_read]; exact hs
  have source : Proof [invariant r hr t (Nat.le_of_lt ht) F] [upper c (r+2) (parentMiddleAllowance r t d)
      (stateBagFamily r hr t ht ((routingFragments r t).read f).1 h0
        (columns r hr t (Nat.le_of_lt ht) (RankIntervals.midpoint r d p) F))] :=
    DAG.castProof rfl (by simp only [stateBagFamily_upper]; dsimp only [f]; rw [parentFragment_read]) (parentMiddleSource r hr t ht d ha p F c)
  exact DAG.castProof rfl (by rw [hDepth]; rfl)
    ((fragmentOverflowRule r hr t ht F f h0 hR hNext' c hs' (RankIntervals.midpoint r d p) (parentMiddleAllowance r t d)).applyUnder source)

theorem parentCriticalFragment_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d
    (ha : active r t d) (hRoot : root r (t+1)≤d) (hNext : d<bottom (t+1)) (p : Fin (2^d)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀c s (hs : s.val=if c then 2 else 1),
      (parentCriticalFragment r hr t ht d ha hRoot hNext p F c s hs).symbols≤C*(2^r)^a*K := by
  obtain ⟨CS,dS,_hCS,hSource⟩ := parentMiddleSource_polynomial
  obtain ⟨CR,dR,_hCR,hRule⟩ := fragmentOverflowRule_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CS*(2^r)^dS+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha hRoot hNext p K F hK hInput c s hs
  have hp := hSource r hr t ht d ha p K F hK hInput c
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  let f := parentFragment r t d ha p s
  have hLevel : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=d+1 := by
    rw [parentFragment_read,tagIndex_read,bagTag_level]
  have h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0 := by omega
  have hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=root r t+1) := by omega
  have hNext' : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1) := by omega
  have hs' : ((routingFragments r t).read f).2.val=if c then 2 else 1 := by rw [parentFragment_read]; exact hs
  have hh := hRule r hr t ht K F hK hInput f h0 hR hNext' c hs' (RankIntervals.midpoint r d p) (parentMiddleAllowance r t d)
  dsimp only [f] at hh
  have hb : (parentCriticalFragment r hr t ht d ha hRoot hNext p F c s hs).symbols≤
      (CS*(2^r)^dS+4*(CR*(2^r)^dR)+3*(CI*(2^r)^dI))*K := by
    unfold parentCriticalFragment
    dsimp only
    simp only [DAG.castProof_symbols]
    apply Nat.le_trans (GlobalCounting.applyUnder_symbols_le _ _)
    simp only [DAG.castProof_symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero]
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hi hh ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
