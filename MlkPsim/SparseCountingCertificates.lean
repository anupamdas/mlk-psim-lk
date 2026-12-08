import MlkPsim.CountingMasks
import MlkPsim.CountingEquality

/-! Actual LK conservation certificates for two occupied positions of the
balanced counter. Only the two selected bits are truth-table variables;
counter syntax is fully unfolded and has an explicit polynomial bound. -/
namespace MlkPsim.LK.SparseCountingCertificates
open BalancedCarrySave CountingMasks CountingEquality BinaryAdder

def formula (r i j : Nat) (A B C D : Formula) : Formula :=
  pairEq (1+2*r) (build r (inside i j A B)) (build r (inside i j C D))

theorem formula_eval (r i j : Nat) (A B C D : Formula) (v : Nat → Bool)
    (hi : i<2^r) (hj : j<2^r) (hne : i≠j) :
    (formula r i j A B C D).beval v=true ↔
      bit (A.beval v)+bit (B.beval v)=bit (C.beval v)+bit (D.beval v) := by
  rw [formula,pairEq_eval _ _ _ v (build_width _ _) (build_width _ _),
    build_conservation,build_conservation,
    inside_sum (2^r) i j A B v hi hj hne,inside_sum (2^r) i j C D v hi hj hne]

theorem formula_atoms (P : Nat → Prop) (r i j : Nat) (A B C D : Formula)
    (hA : A.AllAtoms P) (hB : B.AllAtoms P) (hC : C.AllAtoms P) (hD : D.AllAtoms P) :
    (formula r i j A B C D).AllAtoms P :=
  pairEq_atoms P _ _ _
    (build_atoms P r _ (fun k _ => inside_atoms P i j A B hA hB k))
    (build_atoms P r _ (fun k _ => inside_atoms P i j C D hC hD k))

theorem formula_subst (σ : Nat → Formula) (r i j : Nat) (A B C D : Formula) :
    (formula r i j A B C D).subst σ=
      formula r i j (A.subst σ) (B.subst σ) (C.subst σ) (D.subst σ) := by
  simp only [formula,pairEq_subst,←build_subst,inside_subst]

theorem width_power (r : Nat) : 26^((1+2*r)+1)≤2^10*(2^r)^10 := by
  have h := Nat.pow_le_pow_left (show 26≤32 by decide) ((1+2*r)+1)
  have he : 32^((1+2*r)+1)=2^10*(2^r)^10 := by
    change (2^5)^((1+2*r)+1)=2^10*(2^r)^10
    simp only [←Nat.pow_mul]
    rw [show 5*((1+2*r)+1)=10+r*10 by omega,Nat.pow_add]
  rw [he] at h
  exact h

private theorem size_product (a b c x p q : Nat) :
    (a*x)*(b*x^p*(x^q*c))=(a*b*c)*x^(1+p+q) := by
  simp only [Nat.pow_add,Nat.pow_one]
  ac_rfl

/-- Both two-bit templates have input leaves of size at most three. -/
theorem formula_size_three (r i j : Nat) (A B C D : Formula)
    (hA : A.size≤3) (hB : B.size≤3) (hC : C.size≤3) (hD : D.size≤3) :
    (formula r i j A B C D).size≤2^17*(2^r)^21 := by
  have hK : 1≤(2^r)^10*3 := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) (by decide)
  have hb1 := build_bounded_polynomial r (inside i j A B) 3 (by decide)
    (fun k _ => inside_bounded i j A B 3 (by decide) hA hB k)
  have hb2 := build_bounded_polynomial r (inside i j C D) 3 (by decide)
    (fun k _ => inside_bounded i j C D 3 (by decide) hC hD k)
  have hs := pairEq_size (1+2*r) ((2^r)^10*3) _ _ hK hb1 hb2
  have hr : r≤2^r := Nat.le_of_lt Nat.lt_two_pow_self
  have hn : 1≤2^r := Nat.two_pow_pos r
  have hl : 10*((1+2*r)+1)+1≤41*(2^r) := by omega
  have hh := Nat.mul_le_mul hl (Nat.mul_le_mul_right ((2^r)^10*3) (width_power r))
  have he : (41*(2^r))*(2^10*(2^r)^10*((2^r)^10*3))=
      (41*2^10*3)*(2^r)^21 := size_product 41 (2^10) 3 (2^r) 10 10
  rw [he] at hh
  exact Nat.le_trans hs (Nat.le_trans hh (Nat.mul_le_mul_right _
    (by decide : 41*2^10*3≤2^17)))

def swapTemplate (r i j : Nat) : Formula :=
  formula r i j (.atom 0) (.atom 1) (.atom 1) (.atom 0)

def comparatorTemplate (r i j : Nat) : Formula :=
  formula r i j (.atom 0) (.atom 1)
    (.disj (.atom 0) (.atom 1)) (.conj (.atom 0) (.atom 1))

theorem swapTemplate_atoms (r i j : Nat) :
    (swapTemplate r i j).AllAtoms (fun k => k<2) := by
  apply formula_atoms <;> simp [Formula.AllAtoms]

theorem comparatorTemplate_atoms (r i j : Nat) :
    (comparatorTemplate r i j).AllAtoms (fun k => k<2) := by
  apply formula_atoms <;> simp [Formula.AllAtoms]

theorem swapTemplate_eval (r i j : Nat) (hi : i<2^r) (hj : j<2^r)
    (hne : i≠j) (v : Nat → Bool) : (swapTemplate r i j).beval v=true := by
  apply (formula_eval r i j _ _ _ _ v hi hj hne).mpr
  exact Nat.add_comm _ _

theorem comparatorTemplate_eval (r i j : Nat) (hi : i<2^r) (hj : j<2^r)
    (hne : i≠j) (v : Nat → Bool) : (comparatorTemplate r i j).beval v=true := by
  apply (formula_eval r i j _ _ _ _ v hi hj hne).mpr
  cases h0 : v 0 <;> cases h1 : v 1 <;> simp [Formula.beval,bit,h0,h1]

def swapTemplateProof (r i j : Nat) (hi : i<2^r) (hj : j<2^r) (hne : i≠j) :
    Proof [] [swapTemplate r i j] :=
  TruthTable.prove _ 2 (swapTemplate_atoms r i j)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact swapTemplate_eval r i j hi hj hne v)

def comparatorTemplateProof (r i j : Nat) (hi : i<2^r) (hj : j<2^r) (hne : i≠j) :
    Proof [] [comparatorTemplate r i j] :=
  TruthTable.prove _ 2 (comparatorTemplate_atoms r i j)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact comparatorTemplate_eval r i j hi hj hne v)

private theorem template_cost_polynomial (r s : Nat) (hs : s≤2^17*(2^r)^21) :
    2^2*(3*s+2)*(2+s+2)≤2^40*(2^r)^42 := by
  have hp : 1≤(2^r)^21 := Nat.pow_pos (Nat.two_pow_pos r)
  have h1 : 3*s+2≤2^19*(2^r)^21 := by
    have hc := Nat.mul_le_mul_right ((2^r)^21) (by decide : 3*2^17+2≤2^19)
    omega
  have h2 : 2+s+2≤2^18*(2^r)^21 := by
    have hc := Nat.mul_le_mul_right ((2^r)^21) (by decide : 2^17+4≤2^18)
    omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (2^2) h1) h2
  have algebra (a b c x p : Nat) : a*(b*x^p)*(c*x^p)=(a*b*c)*x^(p+p) := by
    rw [Nat.pow_add]
    ac_rfl
  rw [algebra] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide : 2^2*2^19*2^18≤2^40))

theorem swapTemplateProof_symbols (r i j : Nat) (hi : i<2^r) (hj : j<2^r) (hne : i≠j) :
    (swapTemplateProof r i j hi hj hne).symbols≤2^40*(2^r)^42 := by
  have h := TruthTable.prove_symbols (swapTemplate r i j) 2 (swapTemplate_atoms r i j)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact swapTemplate_eval r i j hi hj hne v)
  exact Nat.le_trans h (template_cost_polynomial r _
    (formula_size_three r i j _ _ _ _ (by decide) (by decide) (by decide) (by decide)))

theorem comparatorTemplateProof_symbols (r i j : Nat) (hi : i<2^r) (hj : j<2^r) (hne : i≠j) :
    (comparatorTemplateProof r i j hi hj hne).symbols≤2^40*(2^r)^42 := by
  have h := TruthTable.prove_symbols (comparatorTemplate r i j) 2 (comparatorTemplate_atoms r i j)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact comparatorTemplate_eval r i j hi hj hne v)
  exact Nat.le_trans h (template_cost_polynomial r _
    (formula_size_three r i j _ _ _ _ (by decide) (by decide) (by decide) (by decide)))

def inputSubst (A B : Formula) : Nat → Formula
  | 0 => A | 1 => B | _ => .bot

theorem inputSubst_size (A B : Formula) (K : Nat) (hK : 1≤K)
    (hA : A.size≤K) (hB : B.size≤K) (i : Nat) : (inputSubst A B i).size≤K := by
  match i with
  | 0 => exact hA | 1 => exact hB | n+2 => exact hK

def swap (r i j : Nat) (A B : Formula) (hi : i<2^r) (hj : j<2^r) (hne : i≠j) :
    Proof [] [formula r i j A B B A] :=
  DAG.castProof rfl
    (by simp only [List.map_cons,List.map_nil,swapTemplate,formula_subst,Formula.subst,inputSubst])
    ((swapTemplateProof r i j hi hj hne).subst (inputSubst A B))

def comparator (r i j : Nat) (A B : Formula) (hi : i<2^r) (hj : j<2^r) (hne : i≠j) :
    Proof [] [formula r i j A B (.disj A B) (.conj A B)] :=
  DAG.castProof rfl
    (by simp only [List.map_cons,List.map_nil,comparatorTemplate,formula_subst,Formula.subst,inputSubst])
    ((comparatorTemplateProof r i j hi hj hne).subst (inputSubst A B))

theorem swap_symbols (r i j : Nat) (A B : Formula) (hi : i<2^r) (hj : j<2^r) (hne : i≠j)
    (K : Nat) (hK : 1≤K) (hA : A.size≤K) (hB : B.size≤K) :
    (swap r i j A B hi hj hne).symbols≤2^40*(2^r)^42*K := by
  simp only [swap,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (inputSubst_size A B K hK hA hB) _)
    (Nat.mul_le_mul_left K (swapTemplateProof_symbols r i j hi hj hne))
  simpa only [Nat.mul_comm] using h

theorem comparator_symbols (r i j : Nat) (A B : Formula) (hi : i<2^r) (hj : j<2^r) (hne : i≠j)
    (K : Nat) (hK : 1≤K) (hA : A.size≤K) (hB : B.size≤K) :
    (comparator r i j A B hi hj hne).symbols≤2^40*(2^r)^42*K := by
  simp only [comparator,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (inputSubst_size A B K hK hA hB) _)
    (Nat.mul_le_mul_left K (comparatorTemplateProof_symbols r i j hi hj hne))
  simpa only [Nat.mul_comm] using h

end MlkPsim.LK.SparseCountingCertificates
