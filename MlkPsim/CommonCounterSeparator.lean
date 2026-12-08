import MlkPsim.FormulaSeparatorCertificates

namespace MlkPsim.LK.CommonCounterSeparator
open Network NetworkFormulaUpper
open FormulaSeparatorCertificates (formulaSubstitution_size)

def coarse (p R m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤ratio)
    (k : Nat) (hk : k≤m) (c : Bool) (F : FormulaWires (2*m)) :
    Proof [upper c R k F]
      [maskedUpper c R (k/ratio) (SeparatorMasks.bad m c)
        ((ClosedSeparator.net p m l ratio hl hlm hm).runFormula F)] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,atomic_upper_subst])
    (by simp only [List.map_cons,List.map_nil,SeparatorCoarseCertificates.bound,atomic_output_subst,ClosedSeparator.net])
    ((SeparatorCoarseCertificates.prove p R m l ratio hl hlm hm hR hN hq k hk c (NetworkChopCertificates.atoms (2*m))).subst (formulaSubstitution F))
def fine (p R m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤ratio)
    (k : Nat) (hk : k≤l) (c : Bool) (F : FormulaWires (2*m)) :
    Proof [upper c R k F]
      [maskedUpper c R (((p+1)*k)/ratio) (SeparatorMasks.bad l c)
        ((ClosedSeparator.net p m l ratio hl hlm hm).runFormula F)] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,atomic_upper_subst])
    (by simp only [List.map_cons,List.map_nil,SeparatorMerge.error,atomic_output_subst,ClosedSeparator.net])
    ((SeparatorFineCertificates.prove p R m l ratio hl hlm hm hR hN hq k hk c (NetworkChopCertificates.atoms (2*m))).subst (formulaSubstitution F))

theorem coarse_polynomial (p ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) k (hk : k≤m) K c (F : FormulaWires (2*m)),
      1≤K → (∀i,(F i).size≤K) → (coarse p R m l ratio hl hlm hm hR hN hq k hk c F).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,h⟩ := SeparatorCoarseCertificates.polynomial p ratio hq
  refine ⟨2*C,d,by omega,?_⟩
  intro R m l hl hlm hm hR hN k hk K c F hK hF
  simp only [coarse,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (formulaSubstitution_size F K hK hF) _)
  have hs := Nat.mul_le_mul_left K (h R m l hl hlm hm hR hN k hk 2 c (NetworkChopCertificates.atoms (2*m)) (by decide) (fun _ => Nat.le_refl _))
  have he (K C X : Nat) : K*(C*X*2)=(2*C)*X*K := by ac_rfl
  rw [he] at hs
  exact hs

theorem fine_polynomial (p ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) k (hk : k≤l) K c (F : FormulaWires (2*m)),
      1≤K → (∀i,(F i).size≤K) → (fine p R m l ratio hl hlm hm hR hN hq k hk c F).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,h⟩ := SeparatorFineCertificates.polynomial p ratio hq
  refine ⟨2*C,d,by omega,?_⟩
  intro R m l hl hlm hm hR hN k hk K c F hK hF
  simp only [fine,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (formulaSubstitution_size F K hK hF) _)
  have hs := Nat.mul_le_mul_left K (h R m l hl hlm hm hR hN k hk 2 c (NetworkChopCertificates.atoms (2*m)) (by decide) (fun _ => Nat.le_refl _))
  have he (K C X : Nat) : K*(C*X*2)=(2*C)*X*K := by ac_rfl
  rw [he] at hs
  exact hs
end MlkPsim.LK.CommonCounterSeparator
