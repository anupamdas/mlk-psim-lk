import MlkPsim.SeparatorTailCertificates

namespace MlkPsim.LK.SeparatorMerge
open Network

def error (R l ratio p k : Nat) {n : Nat} (c : Bool) (U : Wires n) :=
  EmbeddedMaskCounting.upper R ((p*k)/ratio) (SeparatorMasks.bad l c) c U
def half {Γ : Context} (R m l ratio k : Nat) (hlm : l≤m) (hq : 1≤ratio) (c : Bool) (U : Wires (2*m))
    (p : Proof Γ [EmbeddedMaskCounting.upper R (k/ratio) (SeparatorMasks.bad m c) c U])
    (q : Proof Γ [EmbeddedMaskCounting.upper R (k/ratio)
      (EmbeddedMaskCounting.liftMask (SeparatorMasks.half m c) (SeparatorMasks.bad l c)) c U]) :
    Proof Γ [error R l ratio 2 k c U] :=
  MaskPartitionUpper.merge R (k/ratio) (k/ratio) ((2*k)/ratio)
    (by simpa only [Nat.one_mul] using SumUpperCertificates.floors 1 k ratio hq)
    (SeparatorMasks.bad m c) (MaskedNetworkCounting.selected (SeparatorMasks.bad l c) c U)
    (DAG.castProof rfl (by unfold MaskedNetworkCounting.selected; rw [SeparatorPartitions.coarse_part m l hlm c] <;> rfl) p)
    (DAG.castProof rfl (by unfold MaskedNetworkCounting.selected; rw [SeparatorPartitions.half_part m l hlm c] <;> rfl) q)
def far {Γ : Context} (R m l ratio p k : Nat) (hlm : 2*l≤m) (hq : 1≤ratio) (c : Bool) (U : Wires (2*m))
    (a : Proof Γ [error R (2*l) ratio p k c U])
    (b : Proof Γ [EmbeddedMaskCounting.upper R (k/ratio)
      (EmbeddedMaskCounting.liftMask (SeparatorMasks.far m l hlm c) (SeparatorMasks.bad l c)) c U]) :
    Proof Γ [error R l ratio (p+1) k c U] :=
  MaskPartitionUpper.merge R ((p*k)/ratio) (k/ratio) (((p+1)*k)/ratio) (SumUpperCertificates.floors p k ratio hq)
    (SeparatorMasks.bad (2*l) c) (MaskedNetworkCounting.selected (SeparatorMasks.bad l c) c U)
    (DAG.castProof rfl (by unfold MaskedNetworkCounting.selected; rw [SeparatorPartitions.old_part m l c] <;> rfl) a)
    (DAG.castProof rfl (by unfold MaskedNetworkCounting.selected; rw [SeparatorPartitions.far_part m l hlm c] <;> rfl) b)
end MlkPsim.LK.SeparatorMerge
