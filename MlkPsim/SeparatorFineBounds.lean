import MlkPsim.SeparatorFineStepBounds

namespace MlkPsim.LK.SeparatorFineCertificates
open Network

theorem polynomial (p ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R)
      k (hk : k≤l) K c (U : Wires (2*m)),1≤K → (∀i,(U i).size+1≤K) →
        (prove p R m l ratio hl hlm hm hR hN hq k hk c U).symbols≤C*(2^R)^d*K := by
  induction p with
  | zero =>
    obtain ⟨C,d,hC,h⟩ := base_polynomial ratio hq
    refine ⟨C,d,hC,?_⟩; intro R m l hl hlm hm hR hN k hk K c U hK hU
    exact h R m l hl hlm (by simpa only [Nat.pow_zero,Nat.one_mul] using hm) hR k hk K c U hK hU
  | succ p ih =>
    obtain ⟨A,a,_hA,hRec⟩ := ih
    obtain ⟨B,b,_hB,hClip⟩ := clip_polynomial ratio hq
    obtain ⟨C,c,_hC,hFar⟩ := far_polynomial (SeparatorNetwork.depthBound p ratio) ratio hq
    obtain ⟨W,w,_hW,hWeak⟩ := SeparatorCompositionBounds.weaken_polynomial (SeparatorNetwork.depthBound p ratio)
    let E := a+w+b+c
    let X := (16*A+W)+B+(16*A+C)+1
    refine ⟨X,E,by dsimp only [X]; omega,?_⟩
    intro R m l hl hlm hm hR hN k hk K zero U hK hU
    have enlarge (P d S : Nat) (hPX : P≤X) (hdE : d≤E) (hS : S≤P*(2^R)^d*K) : S≤X*(2^R)^E*K :=
      Nat.le_trans hS (Nat.mul_le_mul_right K (Nat.mul_le_mul hPX (Nat.pow_le_pow_right (Nat.two_pow_pos _) hdE)))
    unfold prove
    split
    · rename_i hs
      simp only [DAG.castProof_symbols]
      let H := SeparatorNetwork.net p m l ratio hl hlm hs
      let P := prove p R m l ratio hl hlm hs hR hN hq k hk zero U
      have hP := hRec R m l hl hlm hs hR hN k hk K zero U hK hU
      have ht := hWeak R m l ratio (p+1) k K zero H U P (SeparatorNetwork.net_depth p m l ratio hl hlm hs) hK hU
      have ht' : (weaken R l ratio (p+1) k zero (H.run U) P).symbols≤16*P.symbols+W*(2^R)^w*K := by omega
      have hh := GlobalHalverCertificates.combine A a W w (2^R) (2^R) K P.symbols _ (Nat.two_pow_pos _) (Nat.le_refl _) hP ht'
      exact enlarge (16*A+W) (a+w) _ (by dsimp only [X]; omega) (by dsimp only [E]; omega) hh
    · rename_i hs
      split
      · simp only [DAG.castProof_symbols]
        exact enlarge B b _ (by dsimp only [X]; omega) (by dsimp only [E]; omega)
          (hClip R m l hl hlm _ hR hN k hk K zero U hK hU)
      · rename_i hp
        simp only [DAG.castProof_symbols]
        let H := SeparatorNetwork.net p m (2*l) ratio (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm)
        let P := prove p R m (2*l) ratio (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm) hR hN hq k (show k≤2*l by omega) zero U
        have hP := hRec R m (2*l) (by omega) (SeparatorNetwork.double_le p m l hs hp) (SeparatorNetwork.doubled_budget p m l hm) hR hN k (show k≤2*l by omega) K zero U hK hU
        have ht := hFar R m l (p+1) k K hl (SeparatorNetwork.double_le p m l hs hp) hR hN hk zero H U P
          (SeparatorNetwork.net_depth p m (2*l) ratio _ _ _) hK hU
        have ht' : (far R m l ratio (p+1) k hl (SeparatorNetwork.double_le p m l hs hp) hR hN hq hk zero H U P).symbols≤16*P.symbols+C*(2^R)^c*K := by omega
        have hh := GlobalHalverCertificates.combine A a C c (2^R) (2^R) K P.symbols _ (Nat.two_pow_pos _) (Nat.le_refl _) hP ht'
        exact enlarge (16*A+C) (a+c) _ (by dsimp only [X]; omega) (by dsimp only [E]; omega) hh
end MlkPsim.LK.SeparatorFineCertificates
