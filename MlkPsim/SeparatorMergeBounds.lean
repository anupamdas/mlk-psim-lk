import MlkPsim.SeparatorMerge

namespace MlkPsim.LK.SeparatorMerge
open Network

theorem half_symbols {Γ : Context} (R m l ratio k K : Nat) (hlm : l≤m) (hq : 1≤ratio) (c : Bool) (U : Wires (2*m))
    (p : Proof Γ [EmbeddedMaskCounting.upper R (k/ratio) (SeparatorMasks.bad m c) c U])
    (q : Proof Γ [EmbeddedMaskCounting.upper R (k/ratio)
      (EmbeddedMaskCounting.liftMask (SeparatorMasks.half m c) (SeparatorMasks.bad l c)) c U])
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) :
    (half R m l ratio k hlm hq c U p q).symbols≤p.symbols+q.symbols+K*MaskPartitionUpper.budget R+5*ctxSize Γ := by
  have hF := FiniteMaskPartition.selected_size (SeparatorMasks.bad l c) (FiniteNetworkUpper.labels c U) K hK
    (fun i => Nat.le_trans (FiniteNetworkUpper.labels_size c U i) (hU i))
  simp only [half]
  apply Nat.le_trans (MaskPartitionUpper.merge_symbols R (k/ratio) (k/ratio) ((2*k)/ratio) K _ _ _ _ _ hK hF)
  simp only [DAG.castProof_symbols,Nat.le_refl]
theorem far_symbols {Γ : Context} (R m l ratio p k K : Nat) (hlm : 2*l≤m) (hq : 1≤ratio) (c : Bool) (U : Wires (2*m))
    (a : Proof Γ [error R (2*l) ratio p k c U])
    (b : Proof Γ [EmbeddedMaskCounting.upper R (k/ratio)
      (EmbeddedMaskCounting.liftMask (SeparatorMasks.far m l hlm c) (SeparatorMasks.bad l c)) c U])
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) :
    (far R m l ratio p k hlm hq c U a b).symbols≤a.symbols+b.symbols+K*MaskPartitionUpper.budget R+5*ctxSize Γ := by
  have hF := FiniteMaskPartition.selected_size (SeparatorMasks.bad l c) (FiniteNetworkUpper.labels c U) K hK
    (fun i => Nat.le_trans (FiniteNetworkUpper.labels_size c U i) (hU i))
  simp only [far]
  apply Nat.le_trans (MaskPartitionUpper.merge_symbols R ((p*k)/ratio) (k/ratio) (((p+1)*k)/ratio) K _ _ _ _ _ hK hF)
  simp only [DAG.castProof_symbols,Nat.le_refl]
end MlkPsim.LK.SeparatorMerge
