import MlkPsim.EdgeExpansionEncoding

/-! Actual ordinary-LK expansion proofs for fixed finite seed graphs.
The truth table is taken only on the seed's vertex atoms. Its exponential
cost is explicitly recorded; after arbitrary formulas are substituted,
proof size grows linearly in their size. No claim of a polynomial uniform
in the seed vertex count is made by this construction. -/
namespace MlkPsim.LK.SeedExpansionCertificates
open PermutationCounting Expander Expander.RotationGraph

/-- Each seed vertex initially receives its own atom. -/
def atoms (r : Nat) : Family r := fun i => .atom i.val

def template (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat) : Formula :=
  EdgeExpansionEncoding.formula r s g a (atoms r)

theorem template_atoms (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat) :
    (template r s g a).AllAtoms (fun i => i<2^r) :=
  EdgeExpansionEncoding.formula_atoms _ r s g a (atoms r) (fun i => i.isLt)

theorem template_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat)
    (hg : EdgeExpands g a) (v : Nat → Bool) : (template r s g a).beval v=true :=
  EdgeExpansionEncoding.formula_valid r s g a hg (atoms r) v

theorem template_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat) :
    (template r s g a).size≤EdgeExpansionEncoding.formulaBudget r s := by
  simpa only [Nat.mul_one] using
    EdgeExpansionEncoding.formula_size r s g a 1 (atoms r) (by decide) (fun _ => Nat.le_refl 1)

/-- Finite truth-table completeness produces an ordinary LK proof tree. -/
def templateProof (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat)
    (hg : EdgeExpands g a) : Proof [] [template r s g a] :=
  CountingEquality.tautology _ (2^r) (template_atoms r s g a) (template_eval r s g a hg)

/-- This is a constant when the seed parameters are fixed. -/
def budget (r s : Nat) : Nat :=
  CountingEquality.truthBudget (2^r) (EdgeExpansionEncoding.formulaBudget r s)

theorem templateProof_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat)
    (hg : EdgeExpands g a) : (templateProof r s g a hg).symbols≤budget r s :=
  CountingEquality.tautology_symbols _ _ _ (template_atoms r s g a)
    (template_eval r s g a hg) (template_size r s g a)

theorem template_subst (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat)
    (S : Family r) :
    (template r s g a).subst (extend S)=EdgeExpansionEncoding.formula r s g a S := by
  rw [template,EdgeExpansionEncoding.formula_subst]
  congr 1
  funext i
  exact extend_below S i.val i.isLt

/-- The certified expansion theorem is instantiated at arbitrary formulas. -/
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a : Nat)
    (hg : EdgeExpands g a) (S : Family r) :
    Proof [] [EdgeExpansionEncoding.formula r s g a S] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,template_subst])
    ((templateProof r s g a hg).subst (extend S))

theorem prove_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (a K : Nat)
    (hg : EdgeExpands g a) (S : Family r) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (prove r s g a hg S).symbols≤K*budget r s := by
  simp only [prove,DAG.castProof_symbols]
  exact Nat.le_trans
    (Proof.subst_symbols_le _ K hK (extend_bounded S K hK hS) _)
    (Nat.mul_le_mul_left K (templateProof_symbols r s g a hg))

theorem budget_mono {r s R T : Nat} (hr : r≤R) (hs : s≤T) : budget r s≤budget R T := by
  have hv : 2^r≤2^R := Nat.pow_le_pow_right (by decide) hr
  have hF := EdgeExpansionEncoding.formulaBudget_mono hr hs
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by decide) hv
    · omega
  · omega

/-- One constant covers every graph in a fixed finite initial table. -/
theorem prove_symbols_bounded_table (R T r s : Nat) (hr : r≤R) (hs : s≤T)
    (g : RotationGraph (2^r) (2^s)) (a K : Nat) (hg : EdgeExpands g a)
    (S : Family r) (hK : 1≤K) (hS : ∀ i, (S i).size≤K) :
    (prove r s g a hg S).symbols≤K*budget R T :=
  Nat.le_trans (prove_symbols r s g a K hg S hK hS)
    (Nat.mul_le_mul_left K (budget_mono hr hs))

end MlkPsim.LK.SeedExpansionCertificates
