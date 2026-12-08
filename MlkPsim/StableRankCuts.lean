import MlkPsim.OccurrencePrefix

namespace MlkPsim.LK.StableRankCuts
open OccurrencePrefix BinaryAdder

def rank (f : Nat → Bool) (m i : Nat) :=
  if f i then countBefore (fun j => !(f j)) m+countBefore f i else countBefore (fun j => !(f j)) i
def cut (f : Nat → Bool) (m k i : Nat) := decide (k≤rank f m i)

theorem cut_mono (f : Nat → Bool) (m k l i : Nat) (hkl : k≤l) (h : cut f m l i=true) : cut f m k i=true := by
  have hl : l≤rank f m i := of_decide_eq_true h
  exact decide_eq_true (by omega)

theorem cut_count (f : Nat → Bool) (m k : Nat) (hk : k≤m) : countBefore (cut f m k) m=m-k := by
  let z := countBefore (fun j => !(f j)) m
  have hTotal := prefix_complement f m
  change countBefore f m+z=m at hTotal
  by_cases hz : k≤z
  · have hSplit : countBefore (cut f m k) m=countBefore f m+countBefore (tail (fun i => !(f i)) k) m := by
      apply prefix_add
      intro i _hi
      cases hfi : f i
      · simp only [cut,rank,hfi,Bool.false_eq_true,↓reduceIte,tail,Bool.not_false,Bool.true_and,show bit false=0 by rfl,Nat.zero_add]
      · have hr : k≤z+countBefore f i := by omega
        simp only [cut,rank,hfi,↓reduceIte,show k≤countBefore (fun j => !(f j)) m+countBefore f i from hr,
          decide_true,tail,Bool.not_true,Bool.false_and,show bit true=1 by rfl,show bit false=0 by rfl,Nat.add_zero]
    have hTail := tail_identity (fun i => !(f i)) k m
    change countBefore (tail (fun i => !(f i)) k) m+min k z=z at hTail
    rw [Nat.min_eq_left hz] at hTail
    omega
  · have hCut : countBefore (cut f m k) m=countBefore (tail f (k-z)) m := by
      apply prefix_congr
      intro i hi
      have hzle : countBefore (fun j => !(f j)) i≤z := prefix_mono _ (Nat.le_of_lt hi)
      cases hfi : f i
      · have hr : ¬k≤countBefore (fun j => !(f j)) i := by omega
        simp only [cut,rank,hfi,Bool.false_eq_true,↓reduceIte,hr,decide_false,tail,Bool.false_and]
      · have he : (k≤countBefore (fun j => !(f j)) m+countBefore f i)↔(k-z≤countBefore f i) := by
          change (k≤z+countBefore f i)↔(k-z≤countBefore f i)
          omega
        simp only [cut,rank,hfi,↓reduceIte,tail,Bool.true_and,he]
    have hTail := tail_identity f (k-z) m
    have hLe : k-z≤countBefore f m := by omega
    rw [Nat.min_eq_left hLe] at hTail
    omega

theorem cut_at_zero_count (f : Nat → Bool) (m i : Nat) (hi : i<m) :
    cut f m (countBefore (fun j => !(f j)) m) i=f i := by
  cases hfi : f i
  · have hStep : countBefore (fun j => !(f j)) (i+1)=countBefore (fun j => !(f j)) i+1 := by
      simp only [countBefore,hfi,Bool.not_false,show bit true=1 by rfl]
    have hLe := prefix_mono (fun j => !(f j)) (show i+1≤m by omega)
    have hNot : ¬countBefore (fun j => !(f j)) m≤countBefore (fun j => !(f j)) i := by omega
    simp only [cut,rank,hfi,Bool.false_eq_true,↓reduceIte,hNot,decide_false]
  · have hLe : countBefore (fun j => !(f j)) m≤countBefore (fun j => !(f j)) m+countBefore f i := Nat.le_add_right _ _
    simp only [cut,rank,hfi,↓reduceIte,hLe,decide_true]

theorem rank_lt (f : Nat → Bool) (m i : Nat) (hi : i<m) : rank f m i<m := by
  have hTotal := prefix_complement f m
  cases hfi : f i
  · have hStep : countBefore (fun j => !(f j)) (i+1)=countBefore (fun j => !(f j)) i+1 := by
      simp only [countBefore,hfi,Bool.not_false,show bit true=1 by rfl]
    have hLe := prefix_mono (fun j => !(f j)) (show i+1≤m by omega)
    simp only [rank,hfi,Bool.false_eq_true,↓reduceIte]
    omega
  · have hStep : countBefore f (i+1)=countBefore f i+1 := by simp only [countBefore,hfi,show bit true=1 by rfl]
    have hLe := prefix_mono f (show i+1≤m by omega)
    simp only [rank,hfi,↓reduceIte]
    omega
end MlkPsim.LK.StableRankCuts
