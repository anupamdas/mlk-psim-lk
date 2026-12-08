import MlkPsim.FormulaNetworkCounting

namespace MlkPsim.LK.FormulaNetworkEquality
open Network CarrySave BalancedCarrySave CountingEquality
variable {n : Nat}

def formula (r : Nat) (H : Net n) (F : FormulaWires n) := pairEq (1+2*r)
  (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter r (H.runFormula F))

theorem atomic_subst (r : Nat) (H : Net n) (F : FormulaWires n) :
    (FiniteNetworkCounting.formula r H (NetworkChopCertificates.atoms n)).subst (formulaSubstitution F)=formula r H F := by
  have ha : (fun i : Fin n => (FiniteNetworkCounting.family (NetworkChopCertificates.atoms n) i).subst (formulaSubstitution F))=F := by
    funext i
    simp only [FiniteNetworkCounting.family,NetworkChopCertificates.atoms,Form.toLK,Formula.subst,formulaSubstitution,i.isLt,↓reduceDIte]
  have hb : (fun i : Fin n => (FiniteNetworkCounting.family (H.run (NetworkChopCertificates.atoms n)) i).subst (formulaSubstitution F))=H.runFormula F := by
    funext i
    exact H.atomic_runFormula_subst F i
  simp only [FiniteNetworkCounting.formula,pairEq_subst,FinitePartitionSyntax.finite_counter_subst,ha,hb]
  rfl

def prove (r : Nat) (hn : n≤2^r) (H : Net n) (F : FormulaWires n) : Proof [] [formula r H F] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,atomic_subst])
    ((FiniteNetworkCounting.prove r hn H (NetworkChopCertificates.atoms n)).subst (formulaSubstitution F))

theorem prove_symbols (r K : Nat) (hn : n≤2^r) (H : Net n) (F : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (prove r hn H F).symbols≤K*(2^170*(CountingSplit.splitLeafBudget+1)*(2^r)^86*(H.depth+1)*2^H.depth*(2*2)) := by
  simp only [prove,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (FormulaNetworkCounting.formulaSubstitution_size F K hK hF) _)
  exact Nat.mul_le_mul_left K (FiniteNetworkCounting.prove_symbols r 2 hn H (NetworkChopCertificates.atoms n) (by decide) (fun _ => Nat.le_refl _))

theorem four_budget (L N d K : Nat) :
    K*(2^170*(L+1)*N^86*(d+1)*2^d*(2*2))=2^172*(L+1)*N^86*(d+1)*2^d*K := by
  have he : 2^172=2^170*4 := by rw [show 172=170+2 by decide,Nat.pow_add]
  rw [he]
  change K*(2^170*(L+1)*N^86*(d+1)*2^d*4)=(2^170*4)*(L+1)*N^86*(d+1)*2^d*K
  ac_rfl

theorem polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) K (H : Net n) (F : FormulaWires n),
    1≤K → (∀i,(F i).size≤K) → H.depth≤D*(r+1) → (prove r hn H F).symbols≤C*(2^r)^d*K := by
  let L := CountingSplit.splitLeafBudget
  refine ⟨2^(D+172)*(L+1)*(D+1),D+87,Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (by omega),?_⟩
  intro r n hn K H F hK hF hd
  have hs := prove_symbols r K hn H F hK hF
  rw [four_budget] at hs
  exact Nat.le_trans hs (NetworkCountingBounds.network_budget_polynomial 172 L r D H.depth K hd)
end MlkPsim.LK.FormulaNetworkEquality
