import MlkPsim.SeparatorTailCertificates
import MlkPsim.FiniteUpperMonotonicity
import MlkPsim.SeparatorNetworkEquations

namespace MlkPsim.LK.SeparatorCoarseCertificates
open Network

def bound (R m ratio k : Nat) (c : Bool) (H : Net (2*m)) (U : Wires (2*m)) :=
  EmbeddedMaskCounting.upper R (k/ratio) (SeparatorMasks.bad m c) c (H.run U)
def base (R m ratio : Nat) (hm : 0<m) (hR : GlobalHalverCertificates.localHeight m≤R) (hq : 1≤ratio)
    (k : Nat) (hk : k≤m) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U] [bound R m ratio k c (AllFinitePortHalver.net m hm ratio) U] :=
  DAG.castProof rfl (by rw [EmbeddedHalverCertificates.coarse_bad]; rfl)
    (GlobalHalverCertificates.coarse R m hm hR ratio hq k hk c U)
def clip (R m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2*l) (hR : GlobalHalverCertificates.localHeight m≤R)
    (hN : 2*m≤2^R) (hq : 1≤ratio) (k : Nat) (hk : k≤m) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U] [bound R m ratio k c (SeparatorNetwork.clipBoth m l ratio hl hlm hm) U] :=
  DAG.castProof rfl (by rw [bound,SeparatorTails.clipBoth_run])
    ((base R m ratio (by omega) hR hq k hk c U).chain
      (EmbeddedMaskCounting.forward R hN (SeparatorTails.clipTail m l ratio hl hm) (SeparatorMasks.bad m c)
        (SeparatorTails.clipTail_preserves m l ratio hl hm c) c (k/ratio) ((AllFinitePortHalver.net m (show 0<m by omega) ratio).run U)))
def far (R m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (hN : 2*m≤2^R) (k : Nat) (c : Bool)
    (H : Net (2*m)) (U : Wires (2*m)) (p : Proof [FiniteNetworkUpper.upper c R k U] [bound R m ratio k c H U]) :
    Proof [FiniteNetworkUpper.upper c R k U] [bound R m ratio k c (SeparatorNetwork.far m l ratio hl hlm H) U] :=
  DAG.castProof rfl (by rw [bound,SeparatorTails.far_run])
    (p.chain (EmbeddedMaskCounting.forward R hN (SeparatorTails.farTail m l ratio hl hlm) (SeparatorMasks.bad m c)
      (SeparatorTails.farTail_preserves_coarse m l ratio hl hlm c) c (k/ratio) (H.run U)))

def prove (p R m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l)
    (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤ratio)
    (k : Nat) (hk : k≤m) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U] [bound R m ratio k c (SeparatorNetwork.net p m l ratio hl hlm hm) U] :=
  match p with
  | 0 => base R m ratio (by omega) hR hq k hk c U
  | p+1 =>
    if hs : m≤2^p*l then DAG.castProof rfl (by rw [SeparatorNetwork.skip_eq p m l ratio hl hlm hm hs])
      (prove p R m l ratio hl hlm hs hR hN hq k hk c U)
    else if hp : p=0 then DAG.castProof rfl
      (by rw [SeparatorNetwork.clip_eq p m l ratio hl hlm hm hs hp (show m≤2*l by subst p; simpa only [Nat.zero_add,Nat.pow_one] using hm)])
      (clip R m l ratio hl hlm (by subst p; simpa only [Nat.zero_add,Nat.pow_one] using hm) hR hN hq k hk c U)
    else DAG.castProof rfl (by rw [SeparatorNetwork.far_eq p m l ratio hl hlm hm hs hp])
      (far R m l ratio hl (SeparatorNetwork.double_le p m l hs hp) hN k c
        (SeparatorNetwork.net p m (2*l) ratio (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm)) U
        (prove p R m (2*l) ratio (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm) hR hN hq k hk c U))
end MlkPsim.LK.SeparatorCoarseCertificates
