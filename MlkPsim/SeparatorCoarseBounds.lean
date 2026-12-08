import MlkPsim.SeparatorCoarseCertificates

namespace MlkPsim.LK.SeparatorCoarseCertificates
open Network

theorem base_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R m (hm : 0<m) (hR : GlobalHalverCertificates.localHeight m≤R) k (hk : k≤m) K c (U : Wires (2*m)),
      1≤K → (∀i,(U i).size+1≤K) → (base R m ratio hm hR hq k hk c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,h⟩ := GlobalHalverCertificates.coarse_polynomial ratio hq
  exact ⟨C,d,hC,fun R m hm hR k hk K c U hK hU => by simpa only [base,DAG.castProof_symbols] using h R m hm hR k hk K c U hK hU⟩
theorem clip_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤2*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R)
      k (hk : k≤m) K c (U : Wires (2*m)),1≤K → (∀i,(U i).size+1≤K) →
        (clip R m l ratio hl hlm hm hR hN hq k hk c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,hA,hBase⟩ := base_polynomial ratio hq
  obtain ⟨B,b,_hB,hTail⟩ := EmbeddedMaskCounting.forward_polynomial (2*(SeparatorNetwork.D ratio+1))
  refine ⟨4*A+4*(B*2^(SeparatorNetwork.D ratio)),a+b,by omega,?_⟩
  intro R m l hl hlm hm hR hN k hk K c U hK hU
  let H := AllFinitePortHalver.net m (show 0<m by omega) ratio
  let P := base R m ratio (show 0<m by omega) hR hq k hk c U
  let Q := EmbeddedMaskCounting.forward R hN (SeparatorTails.clipTail m l ratio hl hm) (SeparatorMasks.bad m c)
    (SeparatorTails.clipTail_preserves m l ratio hl hm c) c (k/ratio) (H.run U)
  have hd : H.depth=SeparatorNetwork.D ratio := AllFinitePortHalver.net_depth m _ ratio
  have hSK : 1≤2^(SeparatorNetwork.D ratio)*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^(SeparatorNetwork.D ratio)*K := by
    have h := H.sizeSucc_bound U K hU i
    simpa only [hd] using h
  have hP : P.symbols≤A*(2^R)^a*K := hBase R m _ hR k hk K c U hK hU
  have hQ : Q.symbols≤(B*2^(SeparatorNetwork.D ratio))*(2^R)^b*K := by
    have h := hTail R (2*m) hN (2^(SeparatorNetwork.D ratio)*K) (SeparatorTails.clipTail m l ratio hl hm) (SeparatorMasks.bad m c) (SeparatorTails.clipTail_preserves m l ratio hl hm c) c (k/ratio) (H.run U)
      (SeparatorTails.clipTail_depth m l ratio hl hm) hSK hOut
    have he (B X S K : Nat) : B*X*(S*K)=(B*S)*X*K := by ac_rfl
    simpa only [he] using h
  have hs := Proof.chain_symbols P Q
  have hc := EmbeddedHalverCertificates.combine_two A a (B*2^(SeparatorNetwork.D ratio)) b (2^R) K P.symbols Q.symbols (P.chain Q).symbols
    (Nat.two_pow_pos _) hP hQ hs
  simpa only [clip,DAG.castProof_symbols] using hc

theorem far_polynomial (D ratio : Nat) : ∃C d : Nat, 1≤C ∧
    ∀R m l (hl : 0<l) (hlm : 2*l≤m) (hN : 2*m≤2^R) k K c (H : Net (2*m)) (U : Wires (2*m))
      (p : Proof [FiniteNetworkUpper.upper c R k U] [bound R m ratio k c H U]),
      H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
        (far R m l ratio hl hlm hN k c H U p).symbols≤4*p.symbols+C*(2^R)^d*K := by
  obtain ⟨B,b,hB,hTail⟩ := EmbeddedMaskCounting.forward_polynomial (2*SeparatorNetwork.D ratio)
  refine ⟨4*(B*2^D),b,Nat.mul_pos (by decide) (Nat.mul_pos hB (Nat.two_pow_pos D)),?_⟩
  intro R m l hl hlm hN k K c H U p hd hK hU
  let Q := EmbeddedMaskCounting.forward R hN (SeparatorTails.farTail m l ratio hl hlm) (SeparatorMasks.bad m c)
    (SeparatorTails.farTail_preserves_coarse m l ratio hl hlm c) c (k/ratio) (H.run U)
  have hSK : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^D*K :=
    Nat.le_trans (H.sizeSucc_bound U K hU i) (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd))
  have hQ : Q.symbols≤(B*2^D)*(2^R)^b*K := by
    have h := hTail R (2*m) hN (2^D*K) (SeparatorTails.farTail m l ratio hl hlm) (SeparatorMasks.bad m c) (SeparatorTails.farTail_preserves_coarse m l ratio hl hlm c) c (k/ratio) (H.run U)
      (Nat.le_of_eq (SeparatorTails.farTail_depth m l ratio hl hlm)) hSK hOut
    have he (B X S K : Nat) : B*X*(S*K)=(B*S)*X*K := by ac_rfl
    simpa only [he] using h
  have hs := Proof.chain_symbols p Q
  have he (B X K : Nat) : 4*(B*X*K)=(4*B)*X*K := by ac_rfl
  have hh := Nat.mul_le_mul_left 4 hQ
  rw [he] at hh
  have ht : (p.chain Q).symbols≤4*p.symbols+(4*(B*2^D))*(2^R)^b*K := by omega
  simpa only [far,DAG.castProof_symbols] using ht

theorem polynomial (p ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R)
      k (hk : k≤m) K c (U : Wires (2*m)),1≤K → (∀i,(U i).size+1≤K) →
        (prove p R m l ratio hl hlm hm hR hN hq k hk c U).symbols≤C*(2^R)^d*K := by
  induction p with
  | zero =>
    obtain ⟨C,d,hC,h⟩ := base_polynomial ratio hq
    exact ⟨C,d,hC,fun R m l hl hlm hm hR hN k hk K c U hK hU => h R m (by omega) hR k hk K c U hK hU⟩
  | succ p ih =>
    obtain ⟨A,a,_hA,hRec⟩ := ih
    obtain ⟨B,b,_hB,hClip⟩ := clip_polynomial ratio hq
    obtain ⟨C,c,_hC,hFar⟩ := far_polynomial (SeparatorNetwork.depthBound p ratio) ratio
    let E := a+b+c
    let X := A+B+(16*A+C)+1
    refine ⟨X,E,by dsimp only [X]; omega,?_⟩
    intro R m l hl hlm hm hR hN k hk K zero U hK hU
    have enlarge (P d S : Nat) (hPX : P≤X) (hdE : d≤E) (hS : S≤P*(2^R)^d*K) : S≤X*(2^R)^E*K :=
      Nat.le_trans hS (Nat.mul_le_mul_right K (Nat.mul_le_mul (hPX) (Nat.pow_le_pow_right (Nat.two_pow_pos _) hdE)))
    unfold prove
    split
    · simp only [DAG.castProof_symbols]
      exact enlarge A a _ (by dsimp only [X]; omega) (by dsimp only [E]; omega) (hRec R m l hl hlm _ hR hN k hk K zero U hK hU)
    · rename_i hs
      split
      · simp only [DAG.castProof_symbols]
        exact enlarge B b _ (by dsimp only [X]; omega) (by dsimp only [E]; omega) (hClip R m l hl hlm _ hR hN k hk K zero U hK hU)
      · rename_i hp
        simp only [DAG.castProof_symbols]
        let H := SeparatorNetwork.net p m (2*l) ratio (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm)
        let P := prove p R m (2*l) ratio (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm) hR hN hq k hk zero U
        have hP := hRec R m (2*l) (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm) hR hN k hk K zero U hK hU
        have ht := hFar R m l hl (SeparatorNetwork.double_le p m l hs hp) hN k K zero H U P
          (SeparatorNetwork.net_depth p m (2*l) ratio _ _ _) hK hU
        have ht' : (far R m l ratio hl (SeparatorNetwork.double_le p m l hs hp) hN k zero H U P).symbols≤16*P.symbols+C*(2^R)^c*K := by omega
        have hh := GlobalHalverCertificates.combine A a C c (2^R) (2^R) K P.symbols _ (Nat.two_pow_pos _) (Nat.le_refl _) hP ht'
        exact enlarge (16*A+C) (a+c) _ (by dsimp only [X]; omega) (by dsimp only [E]; omega) hh
end MlkPsim.LK.SeparatorCoarseCertificates
