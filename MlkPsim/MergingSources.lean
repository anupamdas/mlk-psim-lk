import MlkPsim.MergingLabels

namespace MlkPsim.Network.DependentParallel
variable {B N : Nat} {w : Fin B → Nat}

theorem mergeBackward_source (L : Layer B) (w : Fin B → Nat) (b : Fin B) (i : Fin (mergedWidth L w b)) :
    (mergeBackward L w ⟨b,i⟩).1=b ∨ (mergeBackward L w ⟨b,i⟩).1=L.partner b := by
  unfold mergeBackward
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rename_i hf hh
      have hi : i.val<0 := by simpa only [mergedWidth,if_neg hf,if_neg hh] using i.isLt
      omega

theorem Layout.merging_sources (l : Layout w N) (L : Layer B) (b : Fin B) (i : Fin (mergedWidth L w b)) :
    (l.split ((l.retag (mergingIso L w)).place b i)).1=b ∨
      (l.split ((l.retag (mergingIso L w)).place b i)).1=L.partner b := by
  change (l.split (l.join (mergeBackward L w ⟨b,i⟩))).1=b ∨ (l.split (l.join (mergeBackward L w ⟨b,i⟩))).1=L.partner b
  rw [l.split_join]
  exact mergeBackward_source L w b i

theorem Layout.place_cast_split (l : Layout w N) (v : Fin N) (b : Fin B) (h : (l.split v).1=b) :
    l.place b (castIndex h (l.split v).2)=v := by
  unfold Layout.place
  rw [cast_port (l.split v) b h,l.join_split]
end MlkPsim.Network.DependentParallel
