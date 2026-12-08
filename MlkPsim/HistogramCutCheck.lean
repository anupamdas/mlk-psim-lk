import MlkPsim.HistogramCutNumeric

/-! Direct ordinary-LK conversion from actual total-mass and subset
expansion formulas to the exact packed Poincare cut check. -/
namespace MlkPsim.LK.HistogramCutCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramPoincareCertificates HistogramRowSyntax HistogramCutSums HistogramCutNumeric

def template (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) : Formula :=
  BalancedCountingCertificates.implies
    (HistogramCutNumeric.source r s w a (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p) (proxy_widths _ r s w p hp) S)
    (HistogramCutNumeric.target r s w a (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p) S)

theorem template_valid (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (S : Fin (2^w) → Bool) (v : Nat → Bool) :
    (template r s w a p hp S).beval v=true := by
  have H := HistogramCutNumeric.valid r s w a (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p)
    (proxy_widths _ r s w p hp) (HistogramPairProxy.width _ _ p _ hx) S v
  cases h : (HistogramCutNumeric.source r s w a (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p) (proxy_widths _ r s w p hp) S).beval v <;>
    simp_all [template,BalancedCountingCertificates.implies,Formula.beval]

theorem source_atoms (A : Nat → Prop) (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool)
    (ha : ∀k, k<blocks (2^w)+1 → PairAtoms A (p k)) : (HistogramCutNumeric.source r s w a p hp S).AllAtoms A := by
  have h (k : Nat) (hk : k<blocks (2^w)) := ha k (by omega)
  exact ⟨⟨pairEq_atoms _ _ _ _ (vertex_atoms A r s w p hp _ h) (ha _ (by omega)),
    pairEq_atoms _ _ _ _ (ha _ (by omega)) (constant_atoms A r true)⟩,
    EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _
      (vertex_atoms A r s w p hp _ h) (edge_atoms A r s w p hp _ h)⟩

theorem template_atoms (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) :
    (template r s w a p hp S).AllAtoms (fun k => k<2*(blocks (2^w)+1)*(1+2*(r+s+2*w))) := by
  have ha (k : Nat) (hk : k<blocks (2^w)+1) := HistogramPairProxy.atoms (1+2*(r+s+2*w)) (blocks (2^w)+1) p k hk
    (CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))
  exact ⟨source_atoms _ _ _ _ _ _ _ _ ha,HistogramCheckSyntax.formula_atoms _ _ _ _ _ _ _ (fun k hk => ha k (by omega))⟩

def templateProof (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (S : Fin (2^w) → Bool) : Proof [] [template r s w a p hp S] :=
  tautology _ _ (template_atoms r s w a p hp S) (template_valid r s w a p hp hx S)

def templateRule (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (S : Fin (2^w) → Bool) :
    Proof [HistogramCutNumeric.source r s w a (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p) (proxy_widths _ r s w p hp) S]
      [HistogramCutNumeric.target r s w a (HistogramPairProxy.proxy (1+2*(r+s+2*w)) p) S] :=
  useImp _ _ (templateProof r s w a p hp hx S)

def rule (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (S : Fin (2^w) → Bool) :
    Proof [HistogramCutNumeric.source r s w a p hp S] [HistogramCutNumeric.target r s w a p S] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,HistogramCutNumeric.source_subst]
        simp only [HistogramPairProxy.subst_all (1+2*(r+s+2*w)) p
          (fun k => CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))])
    (by simp only [List.map_cons,List.map_nil,HistogramCutNumeric.target,HistogramCheckSyntax.formula_subst]
        rw [HistogramPairProxy.subst_all (1+2*(r+s+2*w)) p
          (fun k => CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))])
    ((templateRule r s w a p hp hx S).subst (blockSubst (1+2*(r+s+2*w)) (HistogramPairProxy.inputs p)))

end MlkPsim.LK.HistogramCutCheck
