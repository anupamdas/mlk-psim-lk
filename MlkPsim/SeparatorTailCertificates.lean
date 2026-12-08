import MlkPsim.SeparatorTails

namespace MlkPsim.LK.SeparatorTailCertificates
open Network SeparatorTails
attribute [local irreducible] Expander.SeedCompletion.degreeExponent Expander.SeedCompletion.cutoff

def clipLocal (R m l ratio : Nat) (hl : 0<l) (hm : m≤2*l) (hR : GlobalHalverCertificates.localHeight l≤R)
    (hN : 2*m≤2^R) (hq : 1≤ratio) (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [EmbeddedMaskCounting.upper R (k/ratio) (EmbeddedMaskCounting.liftMask (SeparatorMasks.half m c) (SeparatorMasks.bad l c)) c
        ((if c then clipBlock m l ratio hl hm true else clipBlock m l ratio hl hm false).run U)] :=
  DAG.castProof rfl (by
    rw [TwoBlockCertificates.bool_choice (clipBlock m l ratio hl hm) c]
    rfl)
    (EmbeddedHalverCertificates.fine R l hl hR hN ratio hq k hk (PrefixPadding.inclusion m (2*l) hm) (SeparatorMasks.half m c) c U)
def clip (R m l ratio : Nat) (hl : 0<l) (hm : m≤2*l) (hR : GlobalHalverCertificates.localHeight l≤R)
    (hN : 2*m≤2^R) (hq : 1≤ratio) (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [EmbeddedMaskCounting.upper R (k/ratio) (EmbeddedMaskCounting.liftMask (SeparatorMasks.half m c) (SeparatorMasks.bad l c)) c
        ((clipTail m l ratio hl hm).run U)] :=
  TwoBlockCertificates.prove R hN k (k/ratio) (clipBlock m l ratio hl hm true) (clipBlock m l ratio hl hm false)
    (fun c => EmbeddedMaskCounting.liftMask (SeparatorMasks.half m c) (SeparatorMasks.bad l c))
    (SeparatorMasks.half_preserves_other m (SeparatorNetwork.clipped m l ratio hl hm false) true (SeparatorMasks.bad l true))
    (clipLocal R m l ratio hl hm hR hN hq k hk) c U

def farLocal (R m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (hR : GlobalHalverCertificates.localHeight l≤R)
    (hN : 2*m≤2^R) (hq : 1≤ratio) (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [EmbeddedMaskCounting.upper R (k/ratio) (EmbeddedMaskCounting.liftMask (SeparatorMasks.far m l hlm c) (SeparatorMasks.bad l c)) c
        ((if c then farBlock m l ratio hl hlm true else farBlock m l ratio hl hlm false).run U)] :=
  DAG.castProof rfl (by
    rw [TwoBlockCertificates.bool_choice (farBlock m l ratio hl hlm) c]
    rfl)
    (EmbeddedHalverCertificates.coarse R l hl hR hN ratio hq k hk (SeparatorMasks.far m l hlm c) c U)
def far (R m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (hR : GlobalHalverCertificates.localHeight l≤R)
    (hN : 2*m≤2^R) (hq : 1≤ratio) (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c R k U]
      [EmbeddedMaskCounting.upper R (k/ratio) (EmbeddedMaskCounting.liftMask (SeparatorMasks.far m l hlm c) (SeparatorMasks.bad l c)) c
        ((farTail m l ratio hl hlm).run U)] :=
  TwoBlockCertificates.prove R hN k (k/ratio) (farBlock m l ratio hl hlm true) (farBlock m l ratio hl hlm false)
    (fun c => EmbeddedMaskCounting.liftMask (SeparatorMasks.far m l hlm c) (SeparatorMasks.bad l c))
    (SeparatorMasks.far_preserves_other m l hlm (AllFinitePortHalver.net l hl ratio) true (SeparatorMasks.bad l true))
    (farLocal R m l ratio hl hlm hR hN hq k hk) c U

theorem clip_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R m l (hl : 0<l) (hm : m≤2*l) (hR : GlobalHalverCertificates.localHeight l≤R) (hN : 2*m≤2^R)
      k (hk : k≤l) K c (U : Wires (2*m)),1≤K → (∀i,(U i).size+1≤K) →
        (clip R m l ratio hl hm hR hN hq k hk c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,_hA,hLocal⟩ := EmbeddedHalverCertificates.fine_polynomial ratio hq
  obtain ⟨C,d,hC,hTwo⟩ := TwoBlockCertificates.polynomial (SeparatorNetwork.D ratio+1) A a
  refine ⟨C,d,hC,?_⟩; intro R m l hl hm hR hN k hk K c U hK hU
  exact hTwo R (2*m) hN k (k/ratio) K _ _ _ _ (clipLocal R m l ratio hl hm hR hN hq k hk)
    (clipBlock_depth m l ratio hl hm true) (clipBlock_depth m l ratio hl hm false)
    (fun c L V hL hV => by
      simpa only [clipLocal,DAG.castProof_symbols] using hLocal R (2*m) m l hl hR hN k hk L
        (PrefixPadding.inclusion m (2*l) hm) (SeparatorMasks.half m c) c V hL hV) c U hK hU
theorem far_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R m l (hl : 0<l) (hlm : 2*l≤m) (hR : GlobalHalverCertificates.localHeight l≤R) (hN : 2*m≤2^R)
      k (hk : k≤l) K c (U : Wires (2*m)),1≤K → (∀i,(U i).size+1≤K) →
        (far R m l ratio hl hlm hR hN hq k hk c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,_hA,hLocal⟩ := EmbeddedHalverCertificates.coarse_polynomial ratio hq
  obtain ⟨C,d,hC,hTwo⟩ := TwoBlockCertificates.polynomial (SeparatorNetwork.D ratio) A a
  refine ⟨C,d,hC,?_⟩; intro R m l hl hlm hR hN k hk K c U hK hU
  exact hTwo R (2*m) hN k (k/ratio) K _ _ _ _ (farLocal R m l ratio hl hlm hR hN hq k hk)
    (Nat.le_of_eq (farBlock_depth m l ratio hl hlm true)) (Nat.le_of_eq (farBlock_depth m l ratio hl hlm false))
    (fun c L V hL hV => by
      simpa only [farLocal,DAG.castProof_symbols] using hLocal R (2*m) l hl hR hN k hk L
        (SeparatorMasks.far m l hlm c) c V hL hV) c U hK hU
end MlkPsim.LK.SeparatorTailCertificates
