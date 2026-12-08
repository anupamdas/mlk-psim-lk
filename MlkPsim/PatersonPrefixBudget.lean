import MlkPsim.PatersonPrefixFamilies

namespace MlkPsim.Network.Paterson
open DependentParallel

theorem tagsBelow_prefix_weight_sum (r t a : Nat) (i : Fin (2^a)) (W : Nat → Nat) (k d : Nat)
    (ha : active r t d) (hLast : d+2*k=bottom t) (had : a≤d) :
    ((tagsBelow r t d k).map (tagPrefixWeight a i W)).sum=
      Counting.sum (fun h : Fin (k+1) => 2^(d+2*h.val-a)*W (d+2*h.val)) := by
  induction k generalizing d with
  | zero =>
    rw [tagsBelow,prefix_level_sum r t a d ha i W,if_pos had]
    simp only [Counting.sum,Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    have hg := grandchild_active r t d ha (by omega)
    rw [tagsBelow,List.map_append,nat_sum_append,prefix_level_sum r t a d ha i W,if_pos had,
      ih (d+2) hg (by omega) (by omega)]
    change 2^(d-a)*W d+Counting.sum (fun h : Fin (k+1) => 2^(d+2+2*h.val-a)*W (d+2+2*h.val))=
      2^(d-a)*W d+Counting.sum (fun h : Fin (k+1) => 2^(d+2*h.succ.val-a)*W (d+2*h.succ.val))
    congr 1
    apply Counting.sum_congr
    intro h
    have he : d+2+2*h.val=d+2*h.succ.val := by simp only [Fin.val_succ,Nat.mul_add,Nat.mul_one]; omega
    rw [he]

theorem tagsBelow_prefix_budget (r t a : Nat) (i : Fin (2^a)) (k : Nat)
    (ha : active r t (a+1)) (hLast : a+1+2*k=bottom t) :
    ((tagsBelow r t (a+1) k).map (tagPrefixWeight a i (fun d => StrangerBudget.budget r t d (d-a+1)))).sum=
      StrangerBudget.siblingSum r t a (k+1) := by
  rw [tagsBelow_prefix_weight_sum r t a i _ k (a+1) ha hLast (by omega)]
  apply Counting.sum_congr
  intro h
  have hD : a+1+2*h.val=a+2*h.val+1 := by omega
  have hE : a+1+2*h.val-a=2*h.val+1 := by omega
  change 2^(a+1+2*h.val-a)*StrangerBudget.budget r t (a+1+2*h.val) (a+1+2*h.val-a+1)=_
  rw [hE,hD]
end MlkPsim.Network.Paterson

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem prefixWeightSum_eq (r t a : Nat) (i : Fin (2^a)) :
    prefixWeightSum r t a i=((stageTags r t).map (tagPrefixWeight a i (fun d => StrangerBudget.budget r t d (d-a+1)))).sum := by
  exact (stageEnumeration r t).sum_map_read (tagPrefixWeight a i (fun d => StrangerBudget.budget r t d (d-a+1)))

theorem prefixWeightSum_bound (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (a : Nat)
    (hRoot : root r t<a) (hParity : a%2≠t%2) (i : Fin (2^a)) :
    prefixWeightSum r t a i≤StrangerBudget.siblingAllowance r t a := by
  rw [prefixWeightSum_eq,stage_prefix_tail r hr t ht a hRoot hParity i]
  by_cases hb : a<bottom t
  · have ha : active r t (a+1) := ⟨by omega,by have hp := (bottom_bounds t).2.2; omega,by omega⟩
    have hLast : a+1+2*((bottom t-(a+1))/2)=bottom t := by
      have hp := ha.2.2
      have hpB := (bottom_bounds t).2.2
      omega
    rw [if_pos hb,tagsBelow_prefix_budget r t a i _ ha hLast]
    exact StrangerBudget.sibling_bound r t a _
  · rw [if_neg hb]
    exact Nat.zero_le _
end MlkPsim.LK.PatersonRankInvariant
