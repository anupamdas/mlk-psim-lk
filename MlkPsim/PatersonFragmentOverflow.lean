import MlkPsim.PatersonCenterHalfMasks
import MlkPsim.PatersonRoutedFineBounds

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def fragmentOverflowRule (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (F : FormulaWires (2^r))
    (f : Fin (routingFragments r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0)
    (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=root r t+1))
    (hNext : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1))
    (c : Bool) (hs : ((routingFragments r t).read f).2.val=if c then 2 else 1) (k L : Nat) :
    Proof [upper c (r+2) L (stateBagFamily r hr t ht ((routingFragments r t).read f).1 h0 (columns r hr t (Nat.le_of_lt ht) k F))]
      [upper c (r+2) (L-content r t (tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1)/2+
          (content r t (tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1)/2)/600)
        (fragmentColumn r hr t ht F f k)] :=
  DAG.castProof rfl (by rw [fragmentColumn_eq r hr t ht F f h0 hR hNext])
    ((PatersonBagCertificates.overflow r hr t ht _ (tag_active _ h0).1 hNext L c
      (stateBagFamily r hr t ht ((routingFragments r t).read f).1 h0 (columns r hr t (Nat.le_of_lt ht) k F))).chain
      (FormulaProjectionUpper.masked (r+2) (content_common_width r hr t ht _) _
        (contentRowInclusion r hr t ht ((routingFragments r t).read f).1 h0 hR ((routingFragments r t).read f).2)
        c (PatersonBagCertificates.halfMask r hr t ht _ c)
        ((bagSeparator r hr t ht _ (tag_active _ h0).1 hNext).runFormula
          (stateBagFamily r hr t ht ((routingFragments r t).read f).1 h0 (columns r hr t (Nat.le_of_lt ht) k F)))
        (center_halfMask r hr t ht ((routingFragments r t).read f).1 h0 hR hNext _ c hs)))

theorem fragmentOverflowRule_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀f (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0)
      (hR : ¬(root r t<root r (t+1) ∧ tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=root r t+1))
      (hNext : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1<bottom (t+1))
      c (hs : ((routingFragments r t).read f).2.val=if c then 2 else 1) k L,
      (fragmentOverflowRule r hr t ht F f h0 hR hNext c hs k L).symbols≤C*(2^r)^a*K := by
  obtain ⟨CC,dC,hCC,hColumn⟩ := columnBudget_polynomial (stagedDepthConstant 600)
  obtain ⟨CO,dO,_hCO,hOverflow⟩ := PatersonBagCertificates.overflow_polynomial
  obtain ⟨CP,dP,_hCP,hProject⟩ := FormulaProjectionUpper.run_masked_polynomial (SeparatorNetwork.depthBound 4 600) CC dC
  have hg : DyadicGrowth.Bound (fun r _ => 4*(CO*(2^r)^dO*(CC*(2^r)^dC))+4*(CP*(2^r)^dP)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht K F hK hInput f h0 hR hNext c hs k L
  let b := ((routingFragments r t).read f).1
  let s := ((routingFragments r t).read f).2
  let d := tagLevel ((stageEnumeration r t).read b)-1
  let G := stateBagFamily r hr t ht b h0 (columns r hr t (Nat.le_of_lt ht) k F)
  let H := bagSeparator r hr t ht d (tag_active _ h0).1 hNext
  let e := contentRowInclusion r hr t ht b h0 hR s
  let mask := PatersonBagCertificates.halfMask r hr t ht d c
  let M := CC*(2^r)^dC*K
  have hM : 1≤M := Nat.mul_pos (Nat.mul_pos hCC (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hG (i) : (G i).size≤M :=
    Nat.le_trans (columns_size r hr t (Nat.le_of_lt ht) k K F hK hInput _)
      (Nat.mul_le_mul_right K (hColumn r))
  have hD : H.depth≤SeparatorNetwork.depthBound 4 600*(r+1) :=
    constant_depth_log_bound _ r _ (bagSeparator_depth r hr t ht d (tag_active _ h0).1 hNext)
  have hm : ∀i,mask (e.forward i)=true := center_halfMask r hr t ht b h0 hR hNext s c hs
  let p := PatersonBagCertificates.overflow r hr t ht d (tag_active _ h0).1 hNext L c G
  let q := FormulaProjectionUpper.masked (r+2) (content_common_width r hr t ht d)
    (L-content r t d/2+(content r t d/2)/600) e c mask (H.runFormula G) hm
  have hp := hOverflow r hr t ht d (tag_active _ h0).1 hNext L M c G hM hG
  have hq := hProject r _ _ (content_common_width r hr t ht d) (L-content r t d/2+(content r t d/2)/600)
    K e c mask H G hm hD hK hG
  change p.symbols≤_ at hp
  change q.symbols≤_ at hq
  have hChain := Proof.chain_symbols p q
  have hb : (p.chain q).symbols≤(4*(CO*(2^r)^dO*(CC*(2^r)^dC))+4*(CP*(2^r)^dP))*K := by
    dsimp only [M] at hp
    simp only [Nat.add_mul,Nat.mul_assoc] at hp hq hChain ⊢
    omega
  simp only [fragmentOverflowRule,DAG.castProof_symbols]
  change (p.chain q).symbols≤_
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
