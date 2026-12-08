import MlkPsim.BlockMergingLayout

namespace MlkPsim.Network.DependentParallel
variable {B N : Nat} {w : Fin B → Nat}

theorem mergeBackward_label {α : Type} (L : Layer B) (w : Fin B → Nat) (label : Fin B → α)
    (h : ∀b,label (L.partner b)=label b) (b : Fin B) (i : Fin (mergedWidth L w b)) :
    label (mergeBackward L w ⟨b,i⟩).1=label b := by
  unfold mergeBackward
  dsimp only
  split
  · rfl
  · split
    · split
      · rfl
      · exact h b
    · rename_i hf hh
      have hi : i.val<0 := by simpa only [mergedWidth,if_neg hf,if_neg hh] using i.isLt
      omega

theorem Layout.merging_label {α : Type} (l : Layout w N) (L : Layer B) (label : Fin B → α)
    (h : ∀b,label (L.partner b)=label b) (b : Fin B) (i : Fin (mergedWidth L w b)) :
    label (l.split ((l.retag (mergingIso L w)).place b i)).1=label b := by
  change label (l.split (l.join (mergeBackward L w ⟨b,i⟩))).1=label b
  rw [l.split_join]
  exact mergeBackward_label L w label h b i
end MlkPsim.Network.DependentParallel
