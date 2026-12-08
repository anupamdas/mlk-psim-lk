import MlkPsim.PatersonPrefixBags

namespace MlkPsim.Network.Paterson
open DependentParallel

def tagPrefixWeight {r t : Nat} (a : Nat) (i : Fin (2^a)) (W : Nat → Nat) (p : StageTag r t) :=
  if underPrefix a i p then W (tagLevel p-1) else 0

theorem prefix_level_sum (r t a d : Nat) (ha : active r t d) (i : Fin (2^a)) (W : Nat → Nat) :
    ((levelTags r t d).map (tagPrefixWeight a i W)).sum=
      if a≤d then 2^(d-a)*W d else 0 := by
  rw [levelTags,dif_pos ha,List.map_map]
  simp only [Function.comp_def,tagPrefixWeight,bagTag_level,Nat.add_sub_cancel,underPrefix_bagTag]
  by_cases had : a≤d
  · simp only [had,true_and,↓reduceIte]
    exact RankIntervals.prefix_weight d a had i (W d)
  · simp only [had,false_and,↓reduceIte]
    exact (sum_map_constant _ _ 0 (fun _ _ => rfl)).trans (Nat.mul_zero _)

theorem prefix_cold_sum (r t a : Nat) (i : Fin (2^a)) (W : Nat → Nat) :
    ((coldTags r t).map (tagPrefixWeight a i W)).sum=0 := by
  rw [coldTags,List.map_map]
  simp only [Function.comp_def,tagPrefixWeight,underPrefix,coldTag_level,ne_eq,not_true_eq_false,false_and,↓reduceIte]
  exact (sum_map_constant _ _ 0 (fun _ _ => rfl)).trans (Nat.mul_zero _)

theorem tagsBelow_prefix_tail (r t a : Nat) (i : Fin (2^a)) (W : Nat → Nat)
    (hParity : a%2≠t%2) (k d : Nat) (ha : active r t d) (hLast : d+2*k=bottom t) (hd : d≤a+1) :
    ((tagsBelow r t d k).map (tagPrefixWeight a i W)).sum=
      if a<bottom t then ((tagsBelow r t (a+1) ((bottom t-(a+1))/2)).map (tagPrefixWeight a i W)).sum else 0 := by
  induction k generalizing d with
  | zero =>
    by_cases hEq : d=a+1
    · have hb : bottom t=a+1 := by omega
      rw [show d=a+1 from hEq,hb,if_pos (by omega : a<a+1),show (a+1-(a+1))/2=0 by omega]
    · have hda : d<a := by have hp := ha.2.2; omega
      rw [tagsBelow,prefix_level_sum r t a d ha i W,if_neg (by omega : ¬a≤d),if_neg (by omega : ¬a<bottom t)]
  | succ k ih =>
    by_cases hEq : d=a+1
    · have hK : k+1=(bottom t-(a+1))/2 := by omega
      rw [hEq,hK,if_pos (by omega : a<bottom t)]
    · have hda : d<a := by have hp := ha.2.2; omega
      have hdb : d<bottom t := by omega
      rw [tagsBelow,List.map_append,nat_sum_append,prefix_level_sum r t a d ha i W,if_neg (by omega : ¬a≤d),Nat.zero_add]
      exact ih (d+2) (grandchild_active r t d ha hdb) (by omega) (by omega)

theorem stage_prefix_tail (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (a : Nat)
    (hRoot : root r t<a) (hParity : a%2≠t%2) (i : Fin (2^a)) (W : Nat → Nat) :
    ((stageTags r t).map (tagPrefixWeight a i W)).sum=
      if a<bottom t then ((tagsBelow r t (a+1) ((bottom t-(a+1))/2)).map (tagPrefixWeight a i W)).sum else 0 := by
  have hLevel := levels_coherent r hr t ht
  have hB := (bottom_bounds t).2.2
  rw [stageTags,List.map_append,nat_sum_append,prefix_cold_sum,Nat.zero_add]
  by_cases hp : (root r t)%2=t%2
  · rw [if_pos hp]
    exact tagsBelow_prefix_tail r t a i W hParity _ _ ⟨Nat.le_refl _,hLevel,hp⟩ (by omega) (by omega)
  · rw [if_neg hp]
    have ha : active r t (root r t+1) := ⟨by omega,by omega,by omega⟩
    exact tagsBelow_prefix_tail r t a i W hParity _ _ ha (by omega) (by omega)

theorem tagsBelow_prefix_mass (r t a : Nat) (i : Fin (2^a)) (k d : Nat)
    (ha : active r t d) (hLast : d+2*k=bottom t) (had : a≤d) :
    ((tagsBelow r t d k).map (tagPrefixWeight a i (content r t))).sum=2^(d-a)*bagMass r t d k := by
  induction k generalizing d with
  | zero =>
    rw [tagsBelow,prefix_level_sum r t a d ha i (content r t),if_pos had,bagMass]
  | succ k ih =>
    have hg := grandchild_active r t d ha (by omega)
    rw [tagsBelow,List.map_append,nat_sum_append,prefix_level_sum r t a d ha i (content r t),if_pos had,
      ih (d+2) hg (by omega) (by omega),bagMass,Nat.mul_add]
    have he : 2^(d+2-a)=2^(d-a)*4 := by rw [show d+2-a=(d-a)+2 by omega,Nat.pow_add]
    rw [he]
    ac_rfl

def prefixMask (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (a : Nat) (i : Fin (2^a)) : Fin (2^r) → Bool :=
  fun v => decide (underPrefix a i ((stageEnumeration r t).read ((stateLayout r hr t ht).split v).1))

theorem prefixMask_count (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (a : Nat) (i : Fin (2^a)) :
    Counting.count (prefixMask r hr t ht a i)=((stageTags r t).map (tagPrefixWeight a i (content r t))).sum := by
  unfold prefixMask
  refine Eq.trans ((stateLayout r hr t ht).blockMask_count
    (fun b => decide (underPrefix a i ((stageEnumeration r t).read b)))) ?_
  rw [←sum_finRange]
  have hEnum := (stageEnumeration r t).sum_map_read (tagPrefixWeight a i (content r t))
  apply Eq.trans _ hEnum
  congr 1
  apply List.map_congr_left
  intro b _
  change (if decide (underPrefix a i ((stageEnumeration r t).read b)) then tagWidth ((stageEnumeration r t).read b) else 0)=_
  by_cases h : underPrefix a i ((stageEnumeration r t).read b)
  · simp only [h,decide_true,↓reduceIte,tagPrefixWeight,tagWidth,if_neg h.1]
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,tagPrefixWeight]

theorem prefixMask_mass (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (a : Nat)
    (hRoot : root r t<a) (hParity : a%2≠t%2) (i : Fin (2^a)) :
    Counting.count (prefixMask r hr t ht a i)=if a<bottom t then 2*subtree r t (a+1) else 0 := by
  rw [prefixMask_count,stage_prefix_tail r hr t ht a hRoot hParity i (content r t)]
  by_cases hb : a<bottom t
  · have ha : active r t (a+1) := ⟨by omega,by have hp := (bottom_bounds t).2.2; omega,by omega⟩
    have hLast : a+1+2*((bottom t-(a+1))/2)=bottom t := by
      have hp := ha.2.2
      have hpB := (bottom_bounds t).2.2
      omega
    rw [if_pos hb,if_pos hb,tagsBelow_prefix_mass r t a i _ (a+1) ha hLast (by omega),
      bagMass_subtree r hr t ht _ _ ha hLast,
      show a+1-a=1 by omega,Nat.pow_one]
  · rw [if_neg hb,if_neg hb]
end MlkPsim.Network.Paterson
