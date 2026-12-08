import MlkPsim.PatersonBagGlobalUpper
import MlkPsim.RankPrefixCounting
import MlkPsim.PatersonHigherPreservation

namespace MlkPsim.Network.Paterson

def underPrefix {r t : Nat} (a : Nat) (i : Fin (2^a)) (p : StageTag r t) : Prop :=
  tagLevel p≠0 ∧ a≤tagLevel p-1 ∧ tagPosition p/2^(tagLevel p-1-a)=i.val

instance {r t : Nat} (a : Nat) (i : Fin (2^a)) (p : StageTag r t) : Decidable (underPrefix a i p) :=
  inferInstanceAs (Decidable (_∧_))

def prefixErrorIndex {r t : Nat} (a : Nat) (p : StageTag r t) := tagLevel p-1-a+1

theorem underPrefix_bagTag (r t a d : Nat) (ha : active r t d) (i : Fin (2^a)) (p : Fin (2^d)) :
    underPrefix a i (bagTag r t d ha p) ↔ a≤d ∧ p.val/2^(d-a)=i.val := by
  change (d+1≠0 ∧ a≤d+1-1 ∧ p.val/2^(d+1-1-a)=i.val) ↔ _
  simp only [Nat.add_sub_cancel]
  exact ⟨fun h => h.2,fun h => ⟨by omega,h⟩⟩

theorem prefix_level_weight (r t a d : Nat) (ha : active r t d) (had : a≤d) (i : Fin (2^a)) (W : Nat) :
    ((levelTags r t d).map (fun p => if underPrefix a i p then W else 0)).sum=2^(d-a)*W := by
  rw [levelTags,dif_pos ha,List.map_map]
  simp only [Function.comp_def,underPrefix_bagTag,had,true_and]
  exact RankIntervals.prefix_weight d a had i W

theorem prefix_level_weight_below (r t a d : Nat) (hda : d<a) (i : Fin (2^a)) (W : Nat) :
    ((levelTags r t d).map (fun p => if underPrefix a i p then W else 0)).sum=0 := by
  unfold levelTags
  split
  · simp only [List.map_map,Function.comp_def,underPrefix_bagTag,show ¬a≤d by omega,false_and,↓reduceIte]
    exact (DependentParallel.sum_map_constant _ _ 0 (fun _ _ => rfl)).trans (Nat.mul_zero _)
  · rfl
end MlkPsim.Network.Paterson

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem prefix_eligible (r t a : Nat) (hRoot : root r t<a) (i : Fin (2^a))
    (b : Fin (stageEnumeration r t).values.length) (h : underPrefix a i ((stageEnumeration r t).read b)) :
    eligible r t b (prefixErrorIndex a ((stageEnumeration r t).read b)) := by
  unfold eligible prefixErrorIndex
  exact ⟨h.1,by have := h.2.1; omega,by have := h.2.1; omega⟩

theorem prefix_cut (r t a : Nat) (hRoot : root r t<a) (i : Fin (2^a))
    (b : Fin (stageEnumeration r t).values.length) (h : underPrefix a i ((stageEnumeration r t).read b)) (c : Bool) :
    cutIndex r t b (prefixErrorIndex a ((stageEnumeration r t).read b)) (prefix_eligible r t a hRoot i b h) c=
      if c then RankIntervals.lower r a i else RankIntervals.upper r a i := by
  rw [cutIndex_address]
  unfold RankIntervals.address prefixErrorIndex
  dsimp only
  have hd := h.2.1
  have ha : 1≤a := by omega
  rw [show tagLevel ((stageEnumeration r t).read b)-1-(tagLevel ((stageEnumeration r t).read b)-1-a+1)+1=a by omega,
    show tagLevel ((stageEnumeration r t).read b)-1-a+1-1=tagLevel ((stageEnumeration r t).read b)-1-a by omega,h.2.2]
  rfl

def prefixLocalUpper (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (hRoot : root r t<a) (i : Fin (2^a)) (b : Fin (stageEnumeration r t).values.length)
    (h : underPrefix a i ((stageEnumeration r t).read b)) (c : Bool) :
    Proof [invariant r hr t ht F]
      [upper c (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1)
          (prefixErrorIndex a ((stageEnumeration r t).read b)))
        (bagColumns r hr t ht F b (if c then RankIntervals.lower r a i else RankIntervals.upper r a i))] :=
  DAG.castProof rfl (by rw [bagBound_eligible r hr t ht F b _ (prefix_eligible r t a hRoot i b h) c,prefix_cut r t a hRoot i b h c])
    (bagBoundProjection r hr t ht F b _ (eligible_j_bound r hr t ht b _ (prefix_eligible r t a hRoot i b h)) c)

def prefixGlobalUpper (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (F : FormulaWires (2^r))
    (a : Nat) (hRoot : root r t<a) (i : Fin (2^a)) (b : Fin (stageEnumeration r t).values.length)
    (h : underPrefix a i ((stageEnumeration r t).read b)) (c : Bool) :
    Proof [invariant r hr t ht F]
      [upper false (r+2) (StrangerBudget.budget r t (tagLevel ((stageEnumeration r t).read b)-1)
          (prefixErrorIndex a ((stageEnumeration r t).read b)))
        (bagErrorFamily r hr t ht F b (if c then RankIntervals.lower r a i else RankIntervals.upper r a i) c)] :=
  bagErrorUpper r hr t ht F b _ _ c (prefixLocalUpper r hr t ht F a hRoot i b h c)

theorem prefixGlobalUpper_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀a (hRoot : root r t<a) (i : Fin (2^a)) b
      (h : underPrefix a i ((stageEnumeration r t).read b)) c,
      (prefixGlobalUpper r hr t ht F a hRoot i b h c).symbols≤C*(2^r)^d*K := by
  obtain ⟨CP,dP,_hCP,hProject⟩ := bagBoundProjection_polynomial
  obtain ⟨CE,dE,_hCE,hEmbed⟩ := bagErrorUpper_polynomial
  obtain ⟨CI,dI,_hCI,hInv⟩ := invariant_size_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CP*(2^r)^dP+CE*(2^r)^dE+3*(CI*(2^r)^dI)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r hr t ht K F hK hInput a hRoot i b h c
  have hp : (prefixLocalUpper r hr t ht F a hRoot i b h c).symbols≤CP*(2^r)^dP*K := by
    simpa only [prefixLocalUpper,DAG.castProof_symbols] using
      hProject r hr t ht K F hK hInput b _ (eligible_j_bound r hr t ht b _ (prefix_eligible r t a hRoot i b h)) c
  have he := hEmbed r hr t ht K F hK hInput [invariant r hr t ht F] b _ _ c (prefixLocalUpper r hr t ht F a hRoot i b h c)
  have hi := hInv r hr t ht K F hK hInput
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at he
  change (prefixGlobalUpper r hr t ht F a hRoot i b h c).symbols≤_ at he
  have hb : (prefixGlobalUpper r hr t ht F a hRoot i b h c).symbols≤
      (CP*(2^r)^dP+CE*(2^r)^dE+3*(CI*(2^r)^dI))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hp he hi ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.PatersonRankInvariant
