import MlkPsim.NetworkFormulaUpper

namespace MlkPsim.LK.FormulaSeparatorCertificates
open Network NetworkFormulaUpper

def coarse (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hq : 1≤ratio)
    (k : Nat) (hk : k≤m) (c : Bool) (F : FormulaWires (2*m)) :
    Proof [upper c (ClosedSeparator.height m) k F]
      [maskedUpper c (ClosedSeparator.height m) (k/ratio) (SeparatorMasks.bad m c)
        ((ClosedSeparator.net p m l ratio hl hlm hm).runFormula F)] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,atomic_upper_subst])
    (by simp only [List.map_cons,List.map_nil,SeparatorCoarseCertificates.bound,atomic_output_subst])
    ((ClosedSeparator.coarse p m l ratio hl hlm hm hq k hk c (NetworkChopCertificates.atoms (2*m))).subst (formulaSubstitution F))
def fine (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hq : 1≤ratio)
    (k : Nat) (hk : k≤l) (c : Bool) (F : FormulaWires (2*m)) :
    Proof [upper c (ClosedSeparator.height m) k F]
      [maskedUpper c (ClosedSeparator.height m) (((p+1)*k)/ratio) (SeparatorMasks.bad l c)
        ((ClosedSeparator.net p m l ratio hl hlm hm).runFormula F)] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,atomic_upper_subst])
    (by simp only [List.map_cons,List.map_nil,SeparatorMerge.error,atomic_output_subst])
    ((ClosedSeparator.fine p m l ratio hl hlm hm hq k hk c (NetworkChopCertificates.atoms (2*m))).subst (formulaSubstitution F))

theorem formulaSubstitution_size {n : Nat} (F : FormulaWires n) (K : Nat) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (j) :
    (formulaSubstitution F j).size≤K := by
  unfold formulaSubstitution
  split
  · exact hF _
  · exact hK

theorem coarse_polynomial (p ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) k (hk : k≤m) K c (F : FormulaWires (2*m)),
      1≤K → (∀i,(F i).size≤K) → (coarse p m l ratio hl hlm hm hq k hk c F).symbols≤C*m^d*K := by
  obtain ⟨C,d,hC,h⟩ := ClosedSeparator.coarse_polynomial p ratio hq
  refine ⟨2*C,d,by omega,?_⟩
  intro m l hl hlm hm k hk K c F hK hF
  simp only [coarse,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (formulaSubstitution_size F K hK hF) _)
  have hs := Nat.mul_le_mul_left K (h m l hl hlm hm k hk 2 c (NetworkChopCertificates.atoms (2*m)) (by decide) (fun _ => Nat.le_refl _))
  have he (K C X : Nat) : K*(C*X*2)=(2*C)*X*K := by ac_rfl
  rw [he] at hs
  exact hs

theorem fine_polynomial (p ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) k (hk : k≤l) K c (F : FormulaWires (2*m)),
      1≤K → (∀i,(F i).size≤K) → (fine p m l ratio hl hlm hm hq k hk c F).symbols≤C*m^d*K := by
  obtain ⟨C,d,hC,h⟩ := ClosedSeparator.fine_polynomial p ratio hq
  refine ⟨2*C,d,by omega,?_⟩
  intro m l hl hlm hm k hk K c F hK hF
  simp only [fine,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (formulaSubstitution_size F K hK hF) _)
  have hs := Nat.mul_le_mul_left K (h m l hl hlm hm k hk 2 c (NetworkChopCertificates.atoms (2*m)) (by decide) (fun _ => Nat.le_refl _))
  have he (K C X : Nat) : K*(C*X*2)=(2*C)*X*K := by ac_rfl
  rw [he] at hs
  exact hs
end MlkPsim.LK.FormulaSeparatorCertificates
