import MlkPsim.BoundaryRoundingLayout
import MlkPsim.InnerMismatchRuleBounds

/-! Seven original pairs suffice to remove the four-slot rounding forests.
The two endpoint-disagreement counts are identified by rotation and repeated
from the same original vertex counter. -/
namespace MlkPsim.LK.BoundaryPerturbationRule
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates
open BoundaryRoundingLayout (four four_width four_value four_subst four_atoms four_bounded zero)

def V (r s : Nat) := 1+2*(r+s)
def W (r s : Nat) := 1+2*(r+s+2)
def width (r s k : Nat) := if k<2 then W r s else if k=6 then 1+2*r else V r s
def Widths (r s : Nat) (p : Nat → Pair) := ∀k, PairWidth (p k) (width r s k)
theorem width_le (r s k : Nat) : width r s k≤W r s := by
  unfold width V W
  split
  · omega
  · split <;> omega
theorem widths_W (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) (k) : PairWidth (p k) (W r s) :=
  CounterPaddingStructure.width_mono _ (width_le r s k) (hp k)
def rep (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) := PortReplicationCertificates.repeated r s (p 6) (hp 6)
def packed (r s : Nat) (p : Nat → Pair) := four (V r s) (p 3) (p 4) (p 5) (zero r s)
def rebuilt (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :=
  four (V r s) (p 3) (rep r s p hp) (rep r s p hp) (zero r s)
theorem packed_width (r s : Nat) (p : Nat → Pair) : PairWidth (packed r s p) (W r s) := by
  simpa only [packed,V,W,show 1+2*(r+s)+4=1+2*(r+s+2) by omega] using four_width (V r s) (p 3) (p 4) (p 5) (zero r s)
theorem rebuilt_width (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) : PairWidth (rebuilt r s p hp) (W r s) := by
  simpa only [rebuilt,V,W,show 1+2*(r+s)+4=1+2*(r+s+2) by omega] using four_width (V r s) (p 3) (rep r s p hp) (rep r s p hp) (zero r s)
def source (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) (k : Nat) :=
  if k=0 then pairLe (W r s) (p 0) (p 1)
  else if k=1 then pairEq (W r s) (p 2) (p 0)
  else if k=2 then pairEq (W r s) (p 1) (packed r s p)
  else if k=3 then pairEq (V r s) (p 4) (p 5)
  else pairEq (V r s) (p 4) (rep r s p hp)
def antecedent (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :=
  HistogramAllSubsetsCertificates.conjunction (source r s p hp) (List.range 5)
def target (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) := pairLe (W r s) (p 2) (rebuilt r s p hp)

theorem valid (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) (v)
    (hs : (antecedent r s p hp).beval v=true) : (target r s p hp).beval v=true := by
  rw [antecedent,HistogramAllSubsetsCertificates.conjunction_eval] at hs
  have h0 := hs 0 (by simp)
  have h1 := hs 1 (by simp)
  have h2 := hs 2 (by simp)
  have h3 := hs 3 (by simp)
  have h4 := hs 4 (by simp)
  simp [source] at h0 h1 h2 h3 h4
  have hrep : PairWidth (rep r s p hp) (V r s) := PortReplicationCertificates.repeated_width _ _ _ _
  rw [pairLe_eval (W r s) _ _ v (hp 0) (hp 1)] at h0
  rw [pairEq_eval _ _ _ v (widths_W r s p hp 2) (hp 0)] at h1
  rw [pairEq_eval (W r s) _ _ v (hp 1) (packed_width r s p)] at h2
  rw [pairEq_eval (V r s) _ _ v (hp 4) (hp 5)] at h3
  rw [pairEq_eval (V r s) _ _ v (hp 4) hrep] at h4
  rw [packed,four_value (V r s) (p 3) (p 4) (p 5) (zero r s) (hp 3) (hp 4) (hp 5) (build_width _ _) v] at h2
  rw [target,pairLe_eval _ _ _ v (widths_W r s p hp 2) (rebuilt_width r s p hp),
    rebuilt,four_value (V r s) (p 3) (rep r s p hp) (rep r s p hp) (zero r s) (hp 3) hrep hrep (build_width _ _) v]
  omega

theorem proxy_widths (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    Widths r s (HistogramPairProxy.proxy (W r s) p) := fun k => HistogramPairProxy.width _ _ p k (hp k)
theorem subst_widths (σ : Nat → Formula) (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    Widths r s (fun k => substPair σ (p k)) := by
  intro k; simpa only [PairWidth,substPair,List.length_map] using hp k
theorem rep_subst (σ : Nat → Formula) (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    substPair σ (rep r s p hp)=rep r s (fun k => substPair σ (p k)) (subst_widths σ r s p hp) :=
  PortReplicationCertificates.repeated_subst _ _ _ _ _
theorem packed_subst (σ : Nat → Formula) (r s : Nat) (p : Nat → Pair) :
    substPair σ (packed r s p)=packed r s (fun k => substPair σ (p k)) := by
  simp only [packed,four_subst,zero,CounterPaddingStructure.zero_subst]
theorem rebuilt_subst (σ : Nat → Formula) (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    substPair σ (rebuilt r s p hp)=rebuilt r s (fun k => substPair σ (p k)) (subst_widths σ r s p hp) := by
  simp only [rebuilt,four_subst,rep_subst,zero,CounterPaddingStructure.zero_subst]
theorem source_subst (σ : Nat → Formula) (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) (k) :
    (source r s p hp k).subst σ=source r s (fun j => substPair σ (p j)) (subst_widths σ r s p hp) k := by
  unfold source
  split
  · exact pairLe_subst _ _ _ _
  · split
    · exact pairEq_subst _ _ _ _
    · split
      · simp only [pairEq_subst,packed_subst]
      · split
        · exact pairEq_subst _ _ _ _
        · simp only [pairEq_subst,rep_subst]
theorem antecedent_subst (σ : Nat → Formula) (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (antecedent r s p hp).subst σ=antecedent r s (fun k => substPair σ (p k)) (subst_widths σ r s p hp) := by
  simp only [antecedent,SummaryConjunctionCertificates.conjunction_subst,source_subst]
theorem target_subst (σ : Nat → Formula) (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (target r s p hp).subst σ=target r s (fun k => substPair σ (p k)) (subst_widths σ r s p hp) := by
  simp only [target,pairLe_subst,rebuilt_subst]

theorem zero_atoms (P : Nat → Prop) (r s : Nat) : PairAtoms P (zero r s) := build_atoms P _ _ (fun _ _ => trivial)
theorem source_atoms (P : Nat → Prop) (r s : Nat) (p : Nat → Pair) (hp : Widths r s p)
    (ha : ∀k, k<7 → PairAtoms P (p k)) (k) : (source r s p hp k).AllAtoms P := by
  have hr := PortReplicationCertificates.repeated_atoms P r s (p 6) (hp 6) (ha 6 (by decide))
  unfold source
  split
  · exact pairLe_atoms _ _ _ _ (ha 0 (by decide)) (ha 1 (by decide))
  · split
    · exact pairEq_atoms _ _ _ _ (ha 2 (by decide)) (ha 0 (by decide))
    · split
      · exact pairEq_atoms _ _ _ _ (ha 1 (by decide)) (four_atoms _ _ _ _ _ _ (ha 3 (by decide)) (ha 4 (by decide)) (ha 5 (by decide)) (zero_atoms _ _ _))
      · split
        · exact pairEq_atoms _ _ _ _ (ha 4 (by decide)) (ha 5 (by decide))
        · exact pairEq_atoms _ _ _ _ (ha 4 (by decide)) hr
def template (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :=
  implies (antecedent r s (HistogramPairProxy.proxy (W r s) p) (proxy_widths r s p hp))
    (target r s (HistogramPairProxy.proxy (W r s) p) (proxy_widths r s p hp))
theorem template_valid (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) (v) : (template r s p hp).beval v=true := by
  have hh := valid r s _ (proxy_widths r s p hp) v
  cases he : (antecedent r s (HistogramPairProxy.proxy (W r s) p) (proxy_widths r s p hp)).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (template r s p hp).AllAtoms (fun i => i<14*W r s) := by
  have ha (k) (hk : k<7) := HistogramPairProxy.atoms (W r s) 7 p k hk (widths_W r s p hp k)
  have hr := PortReplicationCertificates.repeated_atoms _ r s _ (proxy_widths r s p hp 6) (ha 6 (by decide))
  exact ⟨SummaryConjunctionCertificates.conjunction_atoms _ _ _ (fun k _ => source_atoms _ r s _ _ ha k),
    pairLe_atoms _ _ _ _ (ha 2 (by decide)) (four_atoms _ _ _ _ _ _ (ha 3 (by decide)) hr hr (zero_atoms _ _ _))⟩
def templateProof (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :=
  tautology _ (14*W r s) (template_atoms r s p hp) (template_valid r s p hp)
def templateRule (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) := useImp _ _ (templateProof r s p hp)
def rule (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) : Proof [antecedent r s p hp] [target r s p hp] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,antecedent_subst,HistogramPairProxy.subst_all _ p (widths_W r s p hp)])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all _ p (widths_W r s p hp)])
    ((templateRule r s p hp).subst (blockSubst (W r s) (HistogramPairProxy.inputs p)))
def proveFromSources (r s : Nat) (p : Nat → Pair) (hp : Widths r s p)
    (hs : ∀k, k∈List.range 5 → Proof [] [source r s p hp k]) : Proof [] [target r s p hp] :=
  (rule r s p hp).applyClosed (ClosedConjunction.prove _ _ hs)

end MlkPsim.LK.BoundaryPerturbationRule
