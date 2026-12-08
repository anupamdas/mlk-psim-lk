import MlkPsim.SeparatorFineCertificates

namespace MlkPsim.LK.SeparatorFineCertificates
open Network

theorem clipMiddle_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤2*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R)
      k (hk : k≤l) K c (U : Wires (2*m)),1≤K → (∀i,(U i).size+1≤K) →
        (clipMiddle R m l ratio hl hlm hm hR hN hq k hk c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,hA,hForward⟩ := FiniteNetworkUpper.polynomial (SeparatorNetwork.D ratio)
  obtain ⟨B,b,_hB,hTail⟩ := SeparatorTailCertificates.clip_polynomial ratio hq
  refine ⟨4*A+4*(B*2^(SeparatorNetwork.D ratio)),a+b,by omega,?_⟩
  intro R m l hl hlm hm hR hN k hk K c U hK hU
  let H := AllFinitePortHalver.net m (show 0<m by omega) ratio
  let P := FiniteNetworkUpper.forward c R k hN H U
  let Q := SeparatorTailCertificates.clip R m l ratio hl hm (Nat.le_trans (FiniteUpperMonotonicity.height_mono hlm) hR) hN hq k hk c (H.run U)
  have hd : H.depth=SeparatorNetwork.D ratio := AllFinitePortHalver.net_depth m _ ratio
  have hd' : H.depth≤SeparatorNetwork.D ratio*(R+1) := by rw [hd]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (SeparatorNetwork.D ratio) (show 1≤R+1 by omega)
  have hSK : 1≤2^(SeparatorNetwork.D ratio)*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^(SeparatorNetwork.D ratio)*K := by simpa only [hd] using H.sizeSucc_bound U K hU i
  have hP : P.symbols≤A*(2^R)^a*K := hForward R (2*m) hN c k K H U hK hU hd'
  have hQ : Q.symbols≤(B*2^(SeparatorNetwork.D ratio))*(2^R)^b*K := by
    have h := hTail R m l hl hm (Nat.le_trans (FiniteUpperMonotonicity.height_mono hlm) hR) hN k hk (2^(SeparatorNetwork.D ratio)*K) c (H.run U) hSK hOut
    have he (B X S K : Nat) : B*X*(S*K)=(B*S)*X*K := by ac_rfl
    simpa only [he] using h
  have hh := EmbeddedHalverCertificates.combine_two A a (B*2^(SeparatorNetwork.D ratio)) b (2^R) K P.symbols Q.symbols (P.chain Q).symbols
    (Nat.two_pow_pos _) hP hQ (Proof.chain_symbols P Q)
  simpa only [clipMiddle,DAG.castProof_symbols] using hh

theorem farMiddle_polynomial (D ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀R m l (hl : 0<l) (hlm : 2*l≤m) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R)
      k (hk : k≤l) K c (H : Net (2*m)) (U : Wires (2*m)),H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
        (farMiddle R m l ratio hl hlm hR hN hq k hk c H U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,hA,hForward⟩ := FiniteNetworkUpper.polynomial D
  obtain ⟨B,b,_hB,hTail⟩ := SeparatorTailCertificates.far_polynomial ratio hq
  refine ⟨4*A+4*(B*2^D),a+b,by omega,?_⟩
  intro R m l hl hlm hR hN k hk K c H U hd hK hU
  let P := FiniteNetworkUpper.forward c R k hN H U
  let Q := SeparatorTailCertificates.far R m l ratio hl hlm (Nat.le_trans (FiniteUpperMonotonicity.height_mono (show l≤m by omega)) hR) hN hq k hk c (H.run U)
  have hd' : H.depth≤D*(R+1) := Nat.le_trans hd (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left D (show 1≤R+1 by omega))
  have hSK : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^D*K :=
    Nat.le_trans (H.sizeSucc_bound U K hU i) (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd))
  have hP : P.symbols≤A*(2^R)^a*K := hForward R (2*m) hN c k K H U hK hU hd'
  have hQ : Q.symbols≤(B*2^D)*(2^R)^b*K := by
    have h := hTail R m l hl hlm (Nat.le_trans (FiniteUpperMonotonicity.height_mono (show l≤m by omega)) hR) hN k hk (2^D*K) c (H.run U) hSK hOut
    have he (B X S K : Nat) : B*X*(S*K)=(B*S)*X*K := by ac_rfl
    simpa only [he] using h
  have hh := EmbeddedHalverCertificates.combine_two A a (B*2^D) b (2^R) K P.symbols Q.symbols (P.chain Q).symbols
    (Nat.two_pow_pos _) hP hQ (Proof.chain_symbols P Q)
  simpa only [farMiddle,DAG.castProof_symbols] using hh

theorem farOld_polynomial (D ratio : Nat) : ∃C d : Nat,1≤C ∧
    ∀R m l b k K (hl : 0<l) (hlm : 2*l≤m) (hN : 2*m≤2^R) c (H : Net (2*m)) (U : Wires (2*m))
      (p : Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R (2*l) ratio b k c (H.run U)]),
      H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
        (farOld R m l ratio b k hl hlm hN c H U p).symbols≤4*p.symbols+C*(2^R)^d*K := by
  obtain ⟨B,b,hB,hTail⟩ := EmbeddedMaskCounting.forward_polynomial (2*SeparatorNetwork.D ratio)
  refine ⟨4*(B*2^D),b,Nat.mul_pos (by decide) (Nat.mul_pos hB (Nat.two_pow_pos D)),?_⟩
  intro R m l target k K hl hlm hN c H U p hd hK hU
  let Q := EmbeddedMaskCounting.forward R hN (SeparatorTails.farTail m l ratio hl hlm) (SeparatorMasks.bad (2*l) c)
    (SeparatorTails.farTail_preserves_old m l ratio hl hlm c) c ((target*k)/ratio) (H.run U)
  have hSK : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^D*K :=
    Nat.le_trans (H.sizeSucc_bound U K hU i) (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd))
  have hQ : Q.symbols≤(B*2^D)*(2^R)^b*K := by
    have h := hTail R (2*m) hN (2^D*K) (SeparatorTails.farTail m l ratio hl hlm) (SeparatorMasks.bad (2*l) c)
      (SeparatorTails.farTail_preserves_old m l ratio hl hlm c) c ((target*k)/ratio) (H.run U)
      (Nat.le_of_eq (SeparatorTails.farTail_depth m l ratio hl hlm)) hSK hOut
    have he (B X S K : Nat) : B*X*(S*K)=(B*S)*X*K := by ac_rfl
    simpa only [he] using h
  have hs := Proof.chain_symbols p Q
  have he (B X K : Nat) : 4*(B*X*K)=(4*B)*X*K := by ac_rfl
  have hh := Nat.mul_le_mul_left 4 hQ
  rw [he] at hh
  have ht : (p.chain Q).symbols≤4*p.symbols+(4*(B*2^D))*(2^R)^b*K := by omega
  simpa only [farOld,DAG.castProof_symbols] using ht
end MlkPsim.LK.SeparatorFineCertificates
