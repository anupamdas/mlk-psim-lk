import MlkPsim.ProjectionUpperBounds
import MlkPsim.NetworkFormulaUpper
import MlkPsim.FormulaSeparatorCertificates

namespace MlkPsim.LK.FormulaProjectionUpper
open Network NetworkFormulaUpper
variable {m n : Nat}

def project (e : WireInclusion m n) (F : FormulaWires n) : FormulaWires m := fun i => F (e.forward i)

theorem atomic_project_subst (R k : Nat) (e : WireInclusion m n) (c : Bool) (F : FormulaWires n) :
    (FiniteNetworkUpper.upper c R k (ProjectionUpper.project e (NetworkChopCertificates.atoms n))).subst (formulaSubstitution F)=
      upper c R k (project e F) := by
  rw [positive_upper,upper_subst]
  congr 1
  funext i
  simp only [ProjectionUpper.project,NetworkChopCertificates.atoms,Form.toLK,Formula.subst,formulaSubstitution,
    (e.forward i).isLt,↓reduceDIte]
  rfl

def prove (R : Nat) (hn : n≤2^R) (k : Nat) (e : WireInclusion m n) (c : Bool) (F : FormulaWires n) :
    Proof [upper c R k F] [upper c R k (project e F)] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,atomic_upper_subst])
    (by simp only [List.map_cons,List.map_nil,atomic_project_subst])
    ((ProjectionUpper.prove R hn k e c (NetworkChopCertificates.atoms n)).subst (formulaSubstitution F))

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R m n (hn : n≤2^R) k K (e : WireInclusion m n) c (F : FormulaWires n),
    1≤K → (∀i,(F i).size≤K) → (prove R hn k e c F).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,h⟩ := ProjectionUpper.polynomial
  refine ⟨2*C,d,by omega,?_⟩
  intro R m n hn k K e c F hK hF
  simp only [prove,DAG.castProof_symbols]
  have hs := Proof.subst_symbols_le (formulaSubstitution F) K hK (FormulaSeparatorCertificates.formulaSubstitution_size F K hK hF)
    (ProjectionUpper.prove R hn k e c (NetworkChopCertificates.atoms n))
  have hp := h R m n hn k 2 e c (NetworkChopCertificates.atoms n) (by decide) (fun _ => Nat.le_refl _)
  have hm := Nat.mul_le_mul_left K hp
  have he (K C X : Nat) : K*(C*X*2)=(2*C)*X*K := by ac_rfl
  exact Nat.le_trans hs (by rw [he] at hm; exact hm)

theorem selected_project (e : WireInclusion m n) (c : Bool) (mask : Fin n → Bool) (F : FormulaWires n)
    (hm : ∀i,mask (e.forward i)=true) :
    project e (FiniteMaskPartition.selected mask (labels c F))=labels c (project e F) := by
  funext i
  simp only [project,FiniteMaskPartition.selected,hm i,↓reduceIte,labels]

def masked (R : Nat) (hn : n≤2^R) (k : Nat) (e : WireInclusion m n) (c : Bool) (mask : Fin n → Bool)
    (F : FormulaWires n) (hm : ∀i,mask (e.forward i)=true) :
    Proof [maskedUpper c R k mask F] [upper c R k (project e F)] :=
  DAG.castProof rfl (by rw [show upper false R k (project e (FiniteMaskPartition.selected mask (labels c F)))=
    upper c R k (project e F) by rw [selected_project e c mask F hm]; rfl])
    (prove R hn k e false (FiniteMaskPartition.selected mask (labels c F)))

theorem masked_polynomial : ∃C d : Nat,1≤C ∧ ∀R m n (hn : n≤2^R) k K (e : WireInclusion m n) c mask
    (F : FormulaWires n) (hm : ∀i,mask (e.forward i)=true),1≤K → (∀i,(F i).size≤K) →
      (masked R hn k e c mask F hm).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,h⟩ := polynomial
  refine ⟨2*C,d,by omega,?_⟩
  intro R m n hn k K e c mask F hm hK hF
  have hb (i : Fin n) : (FiniteMaskPartition.selected mask (labels c F) i).size≤2*K := by
    have hi := hF i
    unfold FiniteMaskPartition.selected
    split
    · cases c <;> simp only [labels,Bool.false_eq_true,↓reduceIte,Formula.size] <;> omega
    · simp only [Formula.size]; omega
  have hs := h R m n hn k (2*K) e false _ (by omega) hb
  simp only [masked,DAG.castProof_symbols]
  have he (C X K : Nat) : C*X*(2*K)=(2*C)*X*K := by ac_rfl
  simpa only [he] using hs
end MlkPsim.LK.FormulaProjectionUpper
