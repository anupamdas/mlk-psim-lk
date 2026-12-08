import MlkPsim.PatersonRoutedFine
import MlkPsim.FormulaProjectionRunBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem constant_depth_log_bound (D r h : Nat) (hd : h≤D) : h≤D*(r+1) :=
  Nat.le_trans hd (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left D (Nat.le_add_left 1 r))

theorem routedFineFromInvariant_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀f j (h : eligible r t ((routingFragments r t).read f).1 j)
      (hNext : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1))
      (hs : ((routingFragments r t).read f).2.val=1 ∨ ((routingFragments r t).read f).2.val=2) c,
      (routedFineFromInvariant r hr t ht F f j h hNext hs c).symbols≤C*(2^r)^d*K := by
  obtain ⟨CF,dF,_hCF,hFine⟩ := fineFromInvariant_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CC,dC,_hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CP,dP,_hCP,hProject⟩ := FormulaProjectionUpper.run_masked_polynomial (SeparatorNetwork.depthBound 4 600) CC dC
  have hg : DyadicGrowth.Bound (fun r _ => CF*(2^r)^dF+4*(CP*(2^r)^dP)+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht K F hK hInput f j h hNext hs c
  let b := ((routingFragments r t).read f).1
  let s := ((routingFragments r t).read f).2
  let dLevel := tagLevel ((stageEnumeration r t).read b)-1
  let k := 5*StrangerBudget.budget r t dLevel j/600
  let H := bagSeparator r hr t ht dLevel (tag_active _ h.1).1 hNext
  let G := stateBagFamily r hr t ht b h.1 (columns r hr t (Nat.le_of_lt ht) (cutIndex r t b j h c) F)
  let e := contentRowInclusion r hr t ht b h.1 (eligible_unmerged r t b j h) s
  let mask := PatersonBagCertificates.farMask r hr t ht dLevel c
  have hm : ∀i,mask (e.forward i)=true := center_farMask r hr t ht b h.1 (eligible_unmerged r t b j h) hNext s hs c
  let rule := FormulaProjectionUpper.masked (r+2) (content_common_width r hr t ht dLevel) k e c mask (H.runFormula G) hm
  let p := fineFromInvariant r hr t ht F b j h hNext c
  have hG (i) : (G i).size≤CC*(2^r)^dC*K :=
    Nat.le_trans (columns_size r hr t (Nat.le_of_lt ht) _ K F hK hInput _)
      (Nat.mul_le_mul_right K (hColumn r))
  have hD : H.depth≤SeparatorNetwork.depthBound 4 600*(r+1) :=
    constant_depth_log_bound _ r _ (bagSeparator_depth r hr t ht dLevel (tag_active _ h.1).1 hNext)
  have hRule := hProject r _ _ (content_common_width r hr t ht dLevel) k K e c mask H G hm hD hK hG
  change rule.symbols≤CP*(2^r)^dP*K at hRule
  have hp := hFine r hr t ht K F hK hInput b j h hNext c
  change p.symbols≤CF*(2^r)^dF*K at hp
  have hi := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hApply := GlobalCounting.applyUnder_symbols_le rule p
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hApply
  have hBound : (rule.applyUnder p).symbols≤(CF*(2^r)^dF+4*(CP*(2^r)^dP)+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hRule hi hApply ⊢
    omega
  simp only [routedFineFromInvariant,DAG.castProof_symbols]
  change (rule.applyUnder p).symbols≤_
  exact Nat.le_trans hBound (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
