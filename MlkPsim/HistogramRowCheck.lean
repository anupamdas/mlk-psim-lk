import MlkPsim.HistogramRowSyntax

/-! Direct LK conversion of the original mixed-width row equation to the
exact Shannon row check. Only short counter words are truth-table inputs. -/
namespace MlkPsim.LK.HistogramRowCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramPoincareCertificates HistogramRowSyntax

def target (r s w a : Nat) (p : Nat → Pair) (i : Fin (2^w)) : Formula :=
  HistogramCheckSyntax.formula (2^w) (1+2*(r+s)) (2^s) a p (.row i)

theorem valid (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) (v : Nat → Bool) :
    (source r s w p hp i).beval v=true → (target r s w a p i).beval v=true := by
  rw [source_eval,target,HistogramCheckSyntax.row_eval _ _ _ _ _ _ _ (fun k _ => common_width r s w p hp k)]
  exact id

def template (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) : Formula :=
  BalancedCountingCertificates.implies
    (source r s w (HistogramPairProxy.proxy (1+2*(r+s+w)) p) (proxy_widths _ r s w p hp) i)
    (target r s w a (HistogramPairProxy.proxy (1+2*(r+s+w)) p) i)

theorem template_valid (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) (v : Nat → Bool) :
    (template r s w a p hp i).beval v=true := by
  have H := valid r s w a (HistogramPairProxy.proxy (1+2*(r+s+w)) p) (proxy_widths _ r s w p hp) i v
  cases h : (source r s w (HistogramPairProxy.proxy (1+2*(r+s+w)) p) (proxy_widths _ r s w p hp) i).beval v <;>
    simp_all [template,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) :
    (template r s w a p hp i).AllAtoms (fun k => k<2*blocks (2^w)*(1+2*(r+s+w))) := by
  have ha (k : Nat) (hk : k<blocks (2^w)) := HistogramPairProxy.atoms (1+2*(r+s+w)) (blocks (2^w)) p k hk
    (CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))
  constructor
  · apply pairEq_atoms
    · apply WeightedPairSum.atoms
      intro k hk
      exact ha _ (HistogramSummaryPacking.bin_index_lt _ i ⟨k,hk⟩)
    · apply PortReplicationCertificates.repeated_atoms
      exact ha i.val (by have := i.isLt; unfold blocks; omega)
  · exact HistogramCheckSyntax.formula_atoms _ _ _ _ _ _ _ ha

def templateProof (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) :
    Proof [] [template r s w a p hp i] :=
  tautology _ _ (template_atoms r s w a p hp i) (template_valid r s w a p hp i)

def templateRule (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) :
    Proof [source r s w (HistogramPairProxy.proxy (1+2*(r+s+w)) p) (proxy_widths _ r s w p hp) i]
      [target r s w a (HistogramPairProxy.proxy (1+2*(r+s+w)) p) i] :=
  useImp _ _ (templateProof r s w a p hp i)

def rule (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) :
    Proof [source r s w p hp i] [target r s w a p i] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,source_subst]
        simp only [HistogramPairProxy.subst_all (1+2*(r+s+w)) p
          (fun k => CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))])
    (by simp only [List.map_cons,List.map_nil,target,HistogramCheckSyntax.formula_subst]
        rw [HistogramPairProxy.subst_all (1+2*(r+s+w)) p (fun k => CounterPaddingStructure.width_mono _ (by omega) (common_width r s w p hp k))])
    ((templateRule r s w a p hp i).subst (blockSubst (1+2*(r+s+w)) (HistogramPairProxy.inputs p)))

end MlkPsim.LK.HistogramRowCheck
