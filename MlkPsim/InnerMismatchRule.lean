import MlkPsim.InnerMismatchSyntax

namespace MlkPsim.LK.InnerMismatchSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates

theorem proxy_widths (u t q : Nat) (p : Nat → Pair) (hp : Widths u t p) :
    Widths u t (HistogramPairProxy.proxy (W u t q) p) :=
  fun k => HistogramPairProxy.width _ _ p k (hp k)
theorem subst_widths (σ : Nat → Formula) (u t : Nat) (p : Nat → Pair) (hp : Widths u t p) :
    Widths u t (fun k => substPair σ (p k)) := by
  intro k; simpa only [PairWidth,substPair,List.length_map] using hp k

theorem source_subst (σ : Nat → Formula) (u t b : Nat) (p : Nat → Pair) (k) :
    (source u t b p k).subst σ=source u t b (fun j => substPair σ (p j)) k := by
  unfold source
  split
  · exact EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _
  · split
    · exact EdgeExpansionEncoding.pairComparison_subst _ _ _ _ _ _ _ _
    · split
      · exact pairEq_subst _ _ _ _
      · split
        · exact TensorMassSyntax.partition_subst _ _ _ _
        · split <;> simp only [implies,Formula.subst,majority,BalancedThresholds.pairThreshold_subst,pairLe_subst]
theorem scale_subst (σ : Nat → Formula) (u t q c : Nat) (p : Pair) :
    substPair σ (scale u t q c p)=scale u t q c (substPair σ p) := by
  simp only [scale,substPair,BoundedMultiplication.unary,BoundedMultiplication.encode_subst,add_subst,List.map_nil]
theorem target_subst (σ : Nat → Formula) (u t q b : Nat) (p : Nat → Pair) :
    (target u t q b p).subst σ=target u t q b (fun j => substPair σ (p j)) := by
  simp only [target,pairLe_subst,scale_subst]
theorem antecedent_subst (σ : Nat → Formula) (u t b : Nat) (p : Nat → Pair) :
    (antecedent u t b p).subst σ=antecedent u t b (fun j => substPair σ (p j)) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]

theorem source_atoms (P : Nat → Prop) (u t b : Nat) (p : Nat → Pair)
    (hp : ∀k, k<5 → PairAtoms P (p k)) (k) : (source u t b p k).AllAtoms P := by
  have hm := BalancedThresholds.pairThreshold_atoms P (1+2*u) (2^u/2+1) (p 0) (hp 0 (by decide))
  unfold source
  split
  · exact EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (hp 0 (by decide)) (hp 3 (by decide))
  · split
    · exact EdgeExpansionEncoding.pairComparison_atoms _ _ _ _ _ _ _ _ (hp 1 (by decide)) (hp 4 (by decide))
    · split
      · exact pairEq_atoms _ _ _ _ (hp 3 (by decide)) (hp 4 (by decide))
      · split
        · exact BalancedSumCertificates.sumEq_atoms _ _ _ _ _ _ (hp 0 (by decide)) (hp 1 (by decide))
            (TensorMassSyntax.constant_atoms _ _ _ trivial) (TensorMassSyntax.constant_atoms _ _ _ trivial)
        · split
          · exact ⟨hm,pairLe_atoms _ _ _ _ (hp 2 (by decide)) (hp 0 (by decide))⟩
          · exact ⟨hm,pairLe_atoms _ _ _ _ (hp 2 (by decide)) (hp 1 (by decide))⟩

theorem scale_atoms (P : Nat → Prop) (u t q c : Nat) (p : Pair) (hp : PairAtoms P p) :
    PairAtoms P (scale u t q c p) := by
  constructor
  · exact BoundedMultiplication.encode_atoms _ _ _ _ (ripple_atoms P _ _ _ .bot hp.1 hp.2 trivial)
  · intro F hF; cases hF

def template (u t q b : Nat) (p : Nat → Pair) :=
  implies (antecedent u t b (HistogramPairProxy.proxy (W u t q) p))
    (target u t q b (HistogramPairProxy.proxy (W u t q) p))
theorem template_valid (u t q b : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q) (v) :
    (template u t q b p).beval v=true := by
  have h := valid u t q b (HistogramPairProxy.proxy (W u t q) p) (proxy_widths u t q p hp) hb v
  cases he : (antecedent u t b (HistogramPairProxy.proxy (W u t q) p)).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (u t q b : Nat) (p : Nat → Pair) (hp : Widths u t p) :
    (template u t q b p).AllAtoms (fun i => i<10*W u t q) := by
  have ha (k : Nat) (hk : k<5) := HistogramPairProxy.atoms (W u t q) 5 p k hk (widths_W u t q p hp k)
  constructor
  · exact SummaryConjunctionCertificates.conjunction_atoms _ _ _ (fun k _ => source_atoms _ _ _ _ _ ha k)
  · exact pairLe_atoms _ _ _ _ (scale_atoms _ _ _ _ _ _ (ha 2 (by decide))) (scale_atoms _ _ _ _ _ _ (ha 3 (by decide)))
def templateProof (u t q b : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q) :=
  tautology _ (10*W u t q) (template_atoms u t q b p hp) (template_valid u t q b p hp hb)
def templateRule (u t q b : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q) :=
  useImp _ _ (templateProof u t q b p hp hb)
def rule (u t q b : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q) :
    Proof [antecedent u t b p] [target u t q b p] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all _ p (widths_W u t q p hp)])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all _ p (widths_W u t q p hp)])
    ((templateRule u t q b p hp hb).subst (blockSubst (W u t q) (HistogramPairProxy.inputs p)))
def proveFromSources (u t q b : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q)
    (hs : ∀k, k∈List.range 6 → Proof [] [source u t b p k]) : Proof [] [target u t q b p] :=
  (rule u t q b p hp hb).applyClosed (ClosedConjunction.prove _ _ hs)

end MlkPsim.LK.InnerMismatchSyntax
