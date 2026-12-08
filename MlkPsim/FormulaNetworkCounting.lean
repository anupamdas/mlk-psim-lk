import MlkPsim.NetworkFormulaUpper

namespace MlkPsim.LK.FormulaNetworkCounting
open Network NetworkFormulaUpper CountingEquality
variable {m : Nat}

theorem atomic_upper_output_subst (c : Bool) (r k : Nat) (H : Net m) (F : FormulaWires m) :
    (FiniteNetworkUpper.upper c r k (H.run (NetworkChopCertificates.atoms m))).subst (formulaSubstitution F)=
      upper c r k (H.runFormula F) := by
  rw [positive_upper,upper_subst]
  congr 1
  funext i
  exact H.atomic_runFormula_subst F i

def forward (c : Bool) (r k : Nat) (hm : m≤2^r) (H : Net m) (F : FormulaWires m) :
    Proof [upper c r k F] [upper c r k (H.runFormula F)] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,atomic_upper_subst])
    (by simp only [List.map_cons,List.map_nil,atomic_upper_output_subst])
    ((FiniteNetworkUpper.forward c r k hm H (NetworkChopCertificates.atoms m)).subst (formulaSubstitution F))

theorem formulaSubstitution_size (F : FormulaWires m) (K : Nat) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (j) :
    (formulaSubstitution F j).size≤K := by
  unfold formulaSubstitution
  split
  · exact hF _
  · exact hK

theorem polynomial (D : Nat) : ∃C d : Nat,1≤C ∧
    ∀r m (hm : m≤2^r) c k K (H : Net m) (F : FormulaWires m), 1≤K → (∀i,(F i).size≤K) → H.depth≤D*(r+1) →
      (forward c r k hm H F).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := FiniteNetworkUpper.polynomial D
  refine ⟨2*C,d,by omega,?_⟩
  intro r m hm c k K H F hK hF hd
  simp only [forward,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (formulaSubstitution_size F K hK hF) _)
  have hs := Nat.mul_le_mul_left K (h r m hm c k 2 H (NetworkChopCertificates.atoms m) (by decide) (fun _ => Nat.le_refl _) hd)
  have he (K C X : Nat) : K*(C*X*2)=(2*C)*X*K := by ac_rfl
  rw [he] at hs
  exact hs
end MlkPsim.LK.FormulaNetworkCounting
