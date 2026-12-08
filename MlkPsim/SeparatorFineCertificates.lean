import MlkPsim.SeparatorCoarseCertificates
import MlkPsim.SeparatorMerge

namespace MlkPsim.LK.SeparatorFineCertificates
open Network

def base (R m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤l)
    (hR : GlobalHalverCertificates.localHeight m≤R) (hq : 1≤ratio) (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [SeparatorMerge.error R l ratio 1 k c ((AllFinitePortHalver.net m (by omega) ratio).run U)] := by
  have he : l=m := by omega
  subst l
  exact DAG.castProof rfl (by simp only [SeparatorCoarseCertificates.bound,SeparatorMerge.error,Nat.one_mul])
    (SeparatorCoarseCertificates.base R m ratio hl hR hq k hk c U)
def weaken {Γ : Context} (R l ratio b k : Nat) {n : Nat} (c : Bool) (U : Wires n)
    (p : Proof Γ [SeparatorMerge.error R l ratio b k c U]) : Proof Γ [SeparatorMerge.error R l ratio (b+1) k c U] :=
  (FiniteUpperMonotonicity.prove R ((b*k)/ratio) (((b+1)*k)/ratio)
    (FiniteUpperMonotonicity.division_mono (Nat.mul_le_mul_right k (by omega : b≤b+1)) ratio)
    (MaskedNetworkCounting.selected (SeparatorMasks.bad l c) c U)).applyUnder p

def clipMiddle (R m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2*l)
    (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤ratio) (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [EmbeddedMaskCounting.upper R (k/ratio) (EmbeddedMaskCounting.liftMask (SeparatorMasks.half m c) (SeparatorMasks.bad l c)) c
        ((SeparatorNetwork.clipBoth m l ratio hl hlm hm).run U)] :=
  DAG.castProof rfl (by rw [SeparatorTails.clipBoth_run])
    ((FiniteNetworkUpper.forward c R k hN (AllFinitePortHalver.net m (by omega) ratio) U).chain
      (SeparatorTailCertificates.clip R m l ratio hl hm (Nat.le_trans (FiniteUpperMonotonicity.height_mono hlm) hR) hN hq k hk c
        ((AllFinitePortHalver.net m (show 0<m by omega) ratio).run U)))
def clip (R m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2*l)
    (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤ratio) (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R l ratio 2 k c ((SeparatorNetwork.clipBoth m l ratio hl hlm hm).run U)] :=
  SeparatorMerge.half R m l ratio k hlm hq c ((SeparatorNetwork.clipBoth m l ratio hl hlm hm).run U)
    (SeparatorCoarseCertificates.clip R m l ratio hl hlm hm hR hN hq k (by omega) c U)
    (clipMiddle R m l ratio hl hlm hm hR hN hq k hk c U)

def farMiddle (R m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (hR : GlobalHalverCertificates.localHeight m≤R)
    (hN : 2*m≤2^R) (hq : 1≤ratio) (k : Nat) (hk : k≤l) (c : Bool) (H : Net (2*m)) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [EmbeddedMaskCounting.upper R (k/ratio) (EmbeddedMaskCounting.liftMask (SeparatorMasks.far m l hlm c) (SeparatorMasks.bad l c)) c
        ((SeparatorNetwork.far m l ratio hl hlm H).run U)] :=
  DAG.castProof rfl (by rw [SeparatorTails.far_run] <;> rfl)
    ((FiniteNetworkUpper.forward c R k hN H U).chain
      (SeparatorTailCertificates.far R m l ratio hl hlm (Nat.le_trans (FiniteUpperMonotonicity.height_mono (show l≤m by omega)) hR) hN hq k hk c (H.run U)))
def farOld (R m l ratio b k : Nat) (hl : 0<l) (hlm : 2*l≤m) (hN : 2*m≤2^R) (c : Bool)
    (H : Net (2*m)) (U : Wires (2*m)) (p : Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R (2*l) ratio b k c (H.run U)]) :
    Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R (2*l) ratio b k c ((SeparatorNetwork.far m l ratio hl hlm H).run U)] :=
  DAG.castProof rfl (by rw [SeparatorTails.far_run] <;> rfl)
    (p.chain (EmbeddedMaskCounting.forward R hN (SeparatorTails.farTail m l ratio hl hlm) (SeparatorMasks.bad (2*l) c)
      (SeparatorTails.farTail_preserves_old m l ratio hl hlm c) c ((b*k)/ratio) (H.run U)))
def far (R m l ratio b k : Nat) (hl : 0<l) (hlm : 2*l≤m) (hR : GlobalHalverCertificates.localHeight m≤R)
    (hN : 2*m≤2^R) (hq : 1≤ratio) (hk : k≤l) (c : Bool) (H : Net (2*m)) (U : Wires (2*m))
    (p : Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R (2*l) ratio b k c (H.run U)]) :
    Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R l ratio (b+1) k c ((SeparatorNetwork.far m l ratio hl hlm H).run U)] :=
  SeparatorMerge.far R m l ratio b k hlm hq c ((SeparatorNetwork.far m l ratio hl hlm H).run U)
    (farOld R m l ratio b k hl hlm hN c H U p) (farMiddle R m l ratio hl hlm hR hN hq k hk c H U)

def prove (p R m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l)
    (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤ratio)
    (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [SeparatorMerge.error R l ratio (p+1) k c ((SeparatorNetwork.net p m l ratio hl hlm hm).run U)] :=
  match p with
  | 0 => base R m l ratio hl hlm (by simpa only [Nat.pow_zero,Nat.one_mul] using hm) hR hq k hk c U
  | p+1 =>
    if hs : m≤2^p*l then DAG.castProof rfl (by rw [SeparatorNetwork.skip_eq p m l ratio hl hlm hm hs])
      (weaken R l ratio (p+1) k c _ (prove p R m l ratio hl hlm hs hR hN hq k hk c U))
    else if hp : p=0 then
      let hml : m≤2*l := by subst p; simpa only [Nat.zero_add,Nat.pow_one] using hm
      DAG.castProof rfl (by
        rw [SeparatorNetwork.clip_eq p m l ratio hl hlm hm hs hp hml]
        simp only [show p+1+1=2 by omega])
        (clip R m l ratio hl hlm hml hR hN hq k hk c U)
    else DAG.castProof rfl (by rw [SeparatorNetwork.far_eq p m l ratio hl hlm hm hs hp])
      (far R m l ratio (p+1) k hl (SeparatorNetwork.double_le p m l hs hp) hR hN hq hk c
        (SeparatorNetwork.net p m (2*l) ratio (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm)) U
        (prove p R m (2*l) ratio (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm) hR hN hq k (by omega) c U))
end MlkPsim.LK.SeparatorFineCertificates
