import MlkPsim.SeparatorCompositionBounds
import MlkPsim.SeparatorFineMiddleBounds
import MlkPsim.SeparatorCoarseBounds

namespace MlkPsim.LK.SeparatorFineCertificates
open Network

theorem base_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤l) (hR : GlobalHalverCertificates.localHeight m≤R)
      k (hk : k≤l) K c (U : Wires (2*m)),1≤K → (∀i,(U i).size+1≤K) →
        (base R m l ratio hl hlm hm hR hq k hk c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,h⟩ := SeparatorCoarseCertificates.base_polynomial ratio hq
  refine ⟨C,d,hC,?_⟩; intro R m l hl hlm hm hR k hk K c U hK hU
  have he : l=m := by omega
  subst l
  simpa only [base,DAG.castProof_symbols] using h R m hl hR k hk K c U hK hU

theorem clip_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤2*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R)
      k (hk : k≤l) K c (U : Wires (2*m)),1≤K → (∀i,(U i).size+1≤K) →
        (clip R m l ratio hl hlm hm hR hN hq k hk c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,hA,hCoarse⟩ := SeparatorCoarseCertificates.clip_polynomial ratio hq
  obtain ⟨B,b,_hB,hMiddle⟩ := clipMiddle_polynomial ratio hq
  obtain ⟨C,c,_hC,hMerge⟩ := SeparatorCompositionBounds.half_polynomial (3*SeparatorNetwork.D ratio+2)
  refine ⟨A+B+C,a+b+c,by omega,?_⟩
  intro R m l hl hlm hm hR hN k hk K zero U hK hU
  let H := SeparatorNetwork.clipBoth m l ratio hl hlm hm
  let P := SeparatorCoarseCertificates.clip R m l ratio hl hlm hm hR hN hq k (show k≤m by omega) zero U
  let Q := clipMiddle R m l ratio hl hlm hm hR hN hq k hk zero U
  have hP : P.symbols≤A*(2^R)^a*K := hCoarse R m l hl hlm hm hR hN k (by omega) K zero U hK hU
  have hQ : Q.symbols≤B*(2^R)^b*K := hMiddle R m l hl hlm hm hR hN k hk K zero U hK hU
  have ht := hMerge R m l ratio k K hlm hq zero H U P Q (SeparatorNetwork.clipBoth_depth m l ratio hl hlm hm) hK hU
  change (clip R m l ratio hl hlm hm hR hN hq k hk zero U).symbols≤_ at ht
  exact EmbeddedHalverCertificates.sum_three A a B b C c (2^R) K P.symbols Q.symbols (C*(2^R)^c*K) _
    (Nat.two_pow_pos _) hP hQ (Nat.le_refl _) ht

theorem far_polynomial (D ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀R m l b k K (hl : 0<l) (hlm : 2*l≤m) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hk : k≤l) c
      (H : Net (2*m)) (U : Wires (2*m))
      (p : Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R (2*l) ratio b k c (H.run U)]),
      H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
        (far R m l ratio b k hl hlm hR hN hq hk c H U p).symbols≤4*p.symbols+C*(2^R)^d*K := by
  obtain ⟨A,a,hA,hOld⟩ := farOld_polynomial D ratio
  obtain ⟨B,b,_hB,hMiddle⟩ := farMiddle_polynomial D ratio hq
  obtain ⟨C,c,_hC,hMerge⟩ := SeparatorCompositionBounds.far_polynomial (D+2*SeparatorNetwork.D ratio)
  refine ⟨A+B+C,a+b+c,by omega,?_⟩
  intro R m l target k K hl hlm hR hN hk zero H U p hd hK hU
  let G := SeparatorNetwork.far m l ratio hl hlm H
  let P := farOld R m l ratio target k hl hlm hN zero H U p
  let Q := farMiddle R m l ratio hl hlm hR hN hq k hk zero H U
  have hP : P.symbols≤4*p.symbols+A*(2^R)^a*K := hOld R m l target k K hl hlm hN zero H U p hd hK hU
  have hQ : Q.symbols≤B*(2^R)^b*K := hMiddle R m l hl hlm hR hN k hk K zero H U hd hK hU
  have hdG : G.depth≤D+2*SeparatorNetwork.D ratio := by rw [SeparatorNetwork.far_depth]; omega
  have ht := hMerge R m l ratio target k K hlm hq zero G U P Q hdG hK hU
  change (far R m l ratio target k hl hlm hR hN hq hk zero H U p).symbols≤_ at ht
  have hh := EmbeddedHalverCertificates.sum_three A a B b C c (2^R) K (A*(2^R)^a*K) (B*(2^R)^b*K) (C*(2^R)^c*K) _
    (Nat.two_pow_pos _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  omega
end MlkPsim.LK.SeparatorFineCertificates
