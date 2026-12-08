import MlkPsim.TensorMassBounds

/-! Count the disagreement with a constant Boolean choice under either value
of that choice. Only a two-atom local proof is expanded before substitution. -/
namespace MlkPsim.LK.ConditionalMismatch
open CarrySave BalancedCarrySave PermutationCounting CountingEquality BalancedCountingCertificates

def guard (side : Bool) (H : Formula) := if side then H else Formula.neg H
def chosen (side : Bool) (S : Formula) := if side then Formula.neg S else S
def localFormula (side : Bool) (H S : Formula) :=
  implies (guard side H) (implies (LocalBoundaryRounding.mismatch H S) (chosen side S))
def template (side : Bool) := localFormula side (.atom 0) (.atom 1)

theorem template_atoms (side : Bool) : (template side).AllAtoms (fun i => i<2) := by
  cases side <;> simp [template,localFormula,guard,chosen,implies,LocalBoundaryRounding.mismatch,Formula.AllAtoms]
theorem template_eval (side : Bool) (v : Nat → Bool) : (template side).beval v=true := by
  cases side <;> cases h0 : v 0 <;> cases h1 : v 1 <;>
    simp [template,localFormula,guard,chosen,implies,LocalBoundaryRounding.mismatch,Formula.beval,h0,h1]
def templateProof (side : Bool) := tautology _ 2 (template_atoms side) (template_eval side)
def templateRule (side : Bool) := useImp _ _ (templateProof side)
def localProof (side : Bool) (H S : Formula) :
    Proof [guard side H] [implies (LocalBoundaryRounding.mismatch H S) (chosen side S)] :=
  DAG.castProof
    (by cases side <;> simp [guard,Formula.subst])
    (by cases side <;> simp [chosen,implies,LocalBoundaryRounding.mismatch,Formula.subst])
    ((templateRule side).subst (fun i => if i=0 then H else S))

def leafBudget := truthBudget 2 20+12*20

theorem templateRule_symbols (side : Bool) : (templateRule side).symbols≤leafBudget := by
  have hs : (template side).size≤20 := by cases side <;> decide
  have ht := tautology_symbols _ _ _ (template_atoms side) (template_eval side) hs
  have hu := useImp_symbols _ _ (templateProof side)
  change (templateProof side).symbols≤_ at ht
  change (templateRule side).symbols≤_ at hu
  change (implies (guard side (.atom 0)) (implies (LocalBoundaryRounding.mismatch (.atom 0) (.atom 1)) (chosen side (.atom 1)))).size≤20 at hs
  simp only [implies,Formula.size] at hs hu
  unfold leafBudget
  omega

theorem localProof_symbols (side : Bool) (H S : Formula) (K : Nat) (hK : 1≤K)
    (hH : H.size≤K) (hS : S.size≤K) : (localProof side H S).symbols≤K*leafBudget := by
  simp only [localProof,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by intro i; split <;> assumption) _)
    (Nat.mul_le_mul_left K (templateRule_symbols side))

def disagreement (u : Nat) (H : Formula) (S : Family u) : Family u :=
  fun i => LocalBoundaryRounding.mismatch H (S i)
def selected (u : Nat) (side : Bool) (S : Family u) : Family u := fun i => chosen side (S i)
def formula (u : Nat) (side : Bool) (H : Formula) (S : Family u) :=
  implies (guard side H) (pairLe (1+2*u) (counter u (disagreement u H S)) (counter u (selected u side S)))
def pointwise (u : Nat) (side : Bool) (H : Formula) (S : Family u) (i : Nat) (hi : i<2^u) :
    Proof [guard side H] [MlkPsim.LK.implies (extend (disagreement u H S) i) (extend (selected u side S) i)] :=
  DAG.castProof rfl (by simp only [extend_below _ i hi]; rfl) (localProof side H (S ⟨i,hi⟩))
def proveUnder (u : Nat) (side : Bool) (H : Formula) (S : Family u) :=
  GlobalCounting.proveUnder u (extend (disagreement u H S)) (extend (selected u side S)) (pointwise u side H S)
def prove (u : Nat) (side : Bool) (H : Formula) (S : Family u) : Proof [] [formula u side H S] :=
  (proveUnder u side H S).closeImplication

theorem disagreement_size (u K : Nat) (H : Formula) (S : Family u) (hK : 1≤K)
    (hH : H.size≤K) (hS : ∀i, (S i).size≤K) (i) : (disagreement u H S i).size≤9*K := by
  have hh := hS i
  simp only [disagreement,LocalBoundaryRounding.mismatch,Formula.size]; omega

theorem prove_symbols (u K : Nat) (side : Bool) (H : Formula) (S : Family u) (hK : 1≤K)
    (hH : H.size≤K) (hS : ∀i, (S i).size≤K) :
    (prove u side H S).symbols≤6*(2^94*(BalancedCountingCertificates.leafBudget+1)*(2^u)^49*(9*K+K*leafBudget+2*K+1)) := by
  have hg : (guard side H).size≤2*K := by cases side <;> simp only [guard,Bool.false_eq_true,↓reduceIte,Formula.size] <;> omega
  have hc : ctxSize [guard side H]≤2*K := by simpa [ctxSize] using hg
  have hs (i) : (selected u side S i).size≤9*K := by
    have hh := hS i
    cases side <;> simp only [selected,chosen,Bool.false_eq_true,↓reduceIte,Formula.size] <;> omega
  have hp (i hi) : (pointwise u side H S i hi).symbols≤K*leafBudget := by
    simp only [pointwise,DAG.castProof_symbols]
    exact localProof_symbols side H _ K hK hH (hS _)
  have h := GlobalCounting.proveUnder_symbols u _ _ (pointwise u side H S) (9*K) (K*leafBudget) (2*K) (by omega)
    (fun i _ => extend_bounded _ _ (by omega) (disagreement_size u K H S hK hH hS) i)
    (fun i _ => extend_bounded _ _ (by omega) hs i) hp hc
  have hb := GlobalCountingBounds.budget_polynomial u (9*K) (K*leafBudget) (2*K)
  exact Nat.le_trans (GlobalCounting.closeImplication_symbols_le (proveUnder u side H S))
    (Nat.mul_le_mul_left 6 (Nat.le_trans h hb))

end MlkPsim.LK.ConditionalMismatch
