import MlkPsim.PatersonHigherFragment
import MlkPsim.UnionUpper

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

def slotAllowance (r t d j : Nat) (b : Fin 5) :=
  if b.val=0 then 5*StrangerBudget.budget r t (d-1) (j-1)/600 else StrangerBudget.budget r t (d+1) (j+1)

theorem higherAllowance_slot (r t d j : Nat) (f : Fin (routingFragments r t).values.length) :
    higherAllowance r t d j f=slotAllowance r t d j (routingCode r t d f) := by
  by_cases h : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)=d
  · simp only [higherAllowance,if_pos h,slotAllowance,routingCode,sourceCode,if_pos h,Fin.val_zero,↓reduceIte]
  · have hCode : (routingCode r t d f).val≠0 := by
      simp only [routingCode,sourceCode,if_neg h]
      omega
    simp only [higherAllowance,if_neg h,slotAllowance,if_neg hCode]

noncomputable def representativeUpper (r : Nat) (hr : 8≤r) (t : Nat) (ht : t<meetingTime r) (d : Nat) (ha : active r (t+1) d)
    (i : Fin (2^d)) (j : Nat) (hj : 2≤j) (hjd : j≤d-root r (t+1)) (F : FormulaWires (2^r)) (c : Bool) (b : Fin 5) :
    Proof [invariant r hr t (Nat.le_of_lt ht) F]
      [upper false (r+2) (slotAllowance r t d j b)
        (representativeFamily r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d (RankIntervals.address r d i.val j c) c F b)] := by
  classical
  by_cases hSome : ∃f,incomingPositive r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) f ∧ routingCode r t d f=b
  · let f := Classical.choose hSome
    have hMeta := Classical.choose_spec hSome
    have hRep : incomingRepresentative r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d b=some f := by
      unfold incomingRepresentative FiniteRepresentatives.choose
      rw [dif_pos hSome]
    exact DAG.castProof rfl (by rw [representativeFamily,hRep,higherAllowance_slot,hMeta.2])
      (fragmentUpper r hr t ht F f (RankIntervals.address r d i.val j c) (higherAllowance r t d j f) c
        (higherFragmentAddress r hr t ht d ha i j hj hjd F f hMeta.1 c))
  · have hRep : incomingRepresentative r hr t ht (tagIndex r (t+1) (bagTag r (t+1) d ha i)) d b=none := by
      unfold incomingRepresentative FiniteRepresentatives.choose
      rw [dif_neg hSome]
    exact DAG.castProof rfl (by rw [representativeFamily,hRep])
      (UnionUpper.under _ (FalseUpperCertificates.prove (r+2) (2^r) (Nat.pow_le_pow_right (by decide) (by omega)) (slotAllowance r t d j b)))

theorem representativeUpper_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t<meetingTime r) d (ha : active r (t+1) d)
    (i : Fin (2^d)) j (hj : 2≤j) (hjd : j≤d-root r (t+1)) K (F : FormulaWires (2^r)),1≤K → (∀i,(F i).size≤K) → ∀c b,
      (representativeUpper r hr t ht d ha i j hj hjd F c b).symbols≤C*(2^r)^a*K := by
  obtain ⟨CH,dH,_hCH,hHigher⟩ := higherFragmentAddress_polynomial
  obtain ⟨CE,dE,_hCE,hEmbed⟩ := fragmentUpper_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := FalseUpperCertificates.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CH*(2^r)^dH+CE*(2^r)^dE+4*(CI*(2^r)^dI)+2*(CZ*4^dZ*(2^r)^dZ)) := by dyadic_growth
  obtain ⟨C,a,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,a,hC,?_⟩
  intro r hr t ht d ha i j hj hjd K F hK hInput c b
  have hI := hInv r hr t (Nat.le_of_lt ht) K F hK hInput
  have hb : (representativeUpper r hr t ht d ha i j hj hjd F c b).symbols≤
      (CH*(2^r)^dH+CE*(2^r)^dE+4*(CI*(2^r)^dI)+2*(CZ*4^dZ*(2^r)^dZ))*K := by
    unfold representativeUpper
    split
    · rename_i hSome
      let f := Classical.choose hSome
      have hMeta := Classical.choose_spec hSome
      simp only [DAG.castProof_symbols]
      have hh := hHigher r hr t ht d ha i j hj hjd K F hK hInput f hMeta.1 c
      have he := hEmbed r hr t ht K F hK hInput [invariant r hr t (Nat.le_of_lt ht) F] f
        (RankIntervals.address r d i.val j c) (higherAllowance r t d j f) c (higherFragmentAddress r hr t ht d ha i j hj hjd F f hMeta.1 c)
      simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at he
      dsimp only [f] at hh he
      simp only [Nat.add_mul,Nat.mul_assoc] at hh he hI ⊢
      omega
    · simp only [DAG.castProof_symbols]
      have hz := hZero (r+2) (2^r) (Nat.pow_le_pow_right (by decide) (by omega)) (slotAllowance r t d j b)
      have hScale (A p : Nat) : A*(2^(r+2))^p=(A*4^p)*(2^r)^p := by
        rw [Nat.pow_add,Nat.mul_pow]
        change A*((2^r)^p*4^p)=_
        ac_rfl
      rw [hScale] at hz
      have hu := UnionUpper.under_symbols [invariant r hr t (Nat.le_of_lt ht) F]
        (FalseUpperCertificates.prove (r+2) (2^r) (Nat.pow_le_pow_right (by decide) (by omega)) (slotAllowance r t d j b))
      have hZK := Nat.mul_le_mul_left (CZ*4^dZ*(2^r)^dZ) hK
      simp only [Nat.mul_one] at hZK
      simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hu
      simp only [Nat.add_mul,Nat.mul_assoc] at hu hz hI hZK ⊢
      omega

  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
