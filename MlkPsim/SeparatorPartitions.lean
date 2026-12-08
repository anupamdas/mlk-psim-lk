import MlkPsim.SeparatorMasks
import MlkPsim.MaskPartitionUpper

namespace MlkPsim.Network.SeparatorMasks
open LK

theorem half_remainder (m l : Nat) (hlm : l≤m) (c : Bool) (i : Fin (2*m)) :
    (!(bad m c i) && bad l c i)=EmbeddedMaskCounting.liftMask (half m c) (bad l c) i := by
  have hi := i.isLt
  have hm : 2*m-m=m := by omega
  have hr : i.val<m+m := by omega
  have hge : m≤i.val ↔ ¬i.val<m := by omega
  cases c <;> by_cases h : i.val<m <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [bad,ChoppedHalverCounting.bad,EmbeddedMaskCounting.liftMask,half,WireInclusion.interval,
      Bool.false_eq_true,↓reduceIte,Nat.zero_add,Nat.zero_le,true_and,hr,and_true,hm,hge,h,
      not_true_eq_false,not_false_eq_true,↓reduceDIte]
  all_goals simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true,Nat.sub_zero,not_true_eq_false,not_false_eq_true,true_and,false_and,and_false]
  all_goals constructor <;> intro hh <;> omega
theorem far_remainder (m l : Nat) (hlm : 2*l≤m) (c : Bool) (i : Fin (2*m)) :
    (!(bad (2*l) c i) && bad l c i)=EmbeddedMaskCounting.liftMask (far m l hlm c) (bad l c) i := by
  have hi := i.isLt
  have hr : 2*m-2*l+2*l=2*m := by omega
  cases c <;> by_cases h : i.val<2*l <;> by_cases ht : 2*m-2*l≤i.val <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [bad,ChoppedHalverCounting.bad,EmbeddedMaskCounting.liftMask,far,WireInclusion.interval,
      Bool.false_eq_true,↓reduceIte,Nat.zero_add,Nat.zero_le,true_and,hr,hi,and_true,h,ht,↓reduceDIte]
  all_goals simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true,Nat.sub_zero,not_true_eq_false,not_false_eq_true,true_and,false_and,and_false]
  all_goals constructor <;> intro hh <;> first | contradiction | omega
end MlkPsim.Network.SeparatorMasks

namespace MlkPsim.LK.SeparatorPartitions
open Network
variable {n : Nat}

theorem selected_inter (mask sel : Fin n → Bool) (F : Fin n → Formula) :
    FiniteMaskPartition.selected mask (FiniteMaskPartition.selected sel F)=FiniteMaskPartition.selected (fun i => mask i && sel i) F := by
  funext i
  cases hm : mask i <;> cases hs : sel i <;> simp only [FiniteMaskPartition.selected,hm,hs,Bool.and_self,Bool.false_and,Bool.and_false,Bool.false_eq_true,↓reduceIte]
theorem selected_nested (mask sel : Fin n → Bool) (F : Fin n → Formula) (h : ∀i,mask i=true → sel i=true) :
    FiniteMaskPartition.selected mask (FiniteMaskPartition.selected sel F)=FiniteMaskPartition.selected mask F := by
  funext i
  cases hm : mask i
  · simp only [FiniteMaskPartition.selected,hm,Bool.false_eq_true,↓reduceIte]
  · simp only [FiniteMaskPartition.selected,hm,h i hm,↓reduceIte]
theorem coarse_part (m l : Nat) (hlm : l≤m) (c : Bool) (F : Fin (2*m) → Formula) :
    FiniteMaskPartition.selected (SeparatorMasks.bad m c) (FiniteMaskPartition.selected (SeparatorMasks.bad l c) F)=
      FiniteMaskPartition.selected (SeparatorMasks.bad m c) F :=
  selected_nested _ _ F (SeparatorMasks.bad_mono l m hlm c)
theorem half_part (m l : Nat) (hlm : l≤m) (c : Bool) (F : Fin (2*m) → Formula) :
    FiniteMaskPartition.remainder (SeparatorMasks.bad m c) (FiniteMaskPartition.selected (SeparatorMasks.bad l c) F)=
      FiniteMaskPartition.selected (EmbeddedMaskCounting.liftMask (SeparatorMasks.half m c) (SeparatorMasks.bad l c)) F := by
  unfold FiniteMaskPartition.remainder
  rw [selected_inter]
  rw [show (fun i => !(SeparatorMasks.bad m c i) && SeparatorMasks.bad l c i)=_ from funext (SeparatorMasks.half_remainder m l hlm c)]
theorem old_part (m l : Nat) (c : Bool) (F : Fin (2*m) → Formula) :
    FiniteMaskPartition.selected (SeparatorMasks.bad (2*l) c) (FiniteMaskPartition.selected (SeparatorMasks.bad l c) F)=
      FiniteMaskPartition.selected (SeparatorMasks.bad (2*l) c) F :=
  selected_nested _ _ F (SeparatorMasks.bad_mono l (2*l) (by omega) c)
theorem far_part (m l : Nat) (hlm : 2*l≤m) (c : Bool) (F : Fin (2*m) → Formula) :
    FiniteMaskPartition.remainder (SeparatorMasks.bad (2*l) c) (FiniteMaskPartition.selected (SeparatorMasks.bad l c) F)=
      FiniteMaskPartition.selected (EmbeddedMaskCounting.liftMask (SeparatorMasks.far m l hlm c) (SeparatorMasks.bad l c)) F := by
  unfold FiniteMaskPartition.remainder
  rw [selected_inter]
  rw [show (fun i => !(SeparatorMasks.bad (2*l) c i) && SeparatorMasks.bad l c i)=_ from funext (SeparatorMasks.far_remainder m l hlm c)]
end MlkPsim.LK.SeparatorPartitions
