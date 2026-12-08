import MlkPsim.TensorExpansionRuleBounds

/-! Actual lazy-tensor expansion from the two original expansion-proof
families. Rounding, masks, multiplicities and final assembly are internal. -/
namespace MlkPsim.LK.TensorExpansionCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LazyTensorBoundaryCertificates

abbrev ExpansionProofs (r s a : Nat) (g : RotationGraph (2^r) (2^s)) := TensorMassAssembly.ExpansionProofs r s a g
def rounded (r u : Nat) (S : Family (r+u)) := ColumnRoundingCertificates.majority r u S
def pairs (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (k : Nat) : Pair :=
  if k<11 then TensorMassAssembly.pairs r u s g (rounded r u S) S k
  else if k=11 then counter (r+(u+t)) (inner r u t h S)
  else if k=12 then counter (r+(u+s)) (column r u s g S)
  else if k=13 then counter (height r u s t) (actual r u s t g h S)
  else if k=14 then counter (height r u s t) (mixed false r u s t g h S)
  else if k=15 then counter (height r u s t) (mixed true r u s t g h S)
  else ([],[])
theorem widths (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    TensorExpansionSyntax.Widths r u s t (pairs r u s t g h S) := by
  intro k
  unfold pairs TensorExpansionSyntax.height
  split
  · exact TensorMassAssembly.widths r u s g (rounded r u S) S k
  · split
    · exact counter_width _ _
    · split
      · exact counter_width _ _
      · split
        · exact counter_width _ _
        · split
          · exact counter_width _ _
          · split
            · exact counter_width _ _
            · exact ⟨by simp,by simp⟩
theorem mass_eq (r u s t : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    TensorExpansionSyntax.mass (pairs r u s t g h S)=TensorMassAssembly.pairs r u s g (rounded r u S) S := by
  funext k
  by_cases hk : k<11
  · simp only [TensorExpansionSyntax.mass,pairs,hk,↓reduceIte]
  · have h0 : k≠0 := by omega
    have h1 : k≠1 := by omega
    have h2 : k≠2 := by omega
    have h3 : k≠3 := by omega
    have h4 : k≠4 := by omega
    have h5 : k≠5 := by omega
    have h6 : k≠6 := by omega
    have h7 : k≠7 := by omega
    have h8 : k≠8 := by omega
    have h9 : k≠9 := by omega
    have h10 : k≠10 := by omega
    simp [TensorExpansionSyntax.mass,TensorMassAssembly.pairs,hk,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
def source (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  TensorExpansionSyntax.source r u s t a b (pairs r u s t g h S) (widths r u s t g h S)
theorem source_mass (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    source r u s t a b g h S 0=TensorMassAssembly.formula r u s a g (rounded r u S) S := by
  simp only [source,TensorExpansionSyntax.source,↓reduceIte,mass_eq]
  rfl
theorem source_column (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    source r u s t a b g h S 1=ColumnRoundingReencoding.formula r u s g (rounded r u S) S := rfl
theorem source_inner (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    source r u s t a b g h S 2=InnerMismatchReencoding.formula r u t b h S := rfl
theorem source_boundary (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    source r u s t a b g h S 3=LazyTensorBoundaryCertificates.formula r u s t g h S := rfl
theorem source_mask_inner (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    source r u s t a b g h S 4=LazyTensorMixedTransport.innerFormula r u s t g h S := rfl
theorem source_mask_column (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    source r u s t a b g h S 5=LazyTensorMixedTransport.columnFormula r u s t g h S := rfl
theorem target_formula (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :
    TensorExpansionSyntax.target r u s t a b (pairs r u s t g h S)=
      EdgeExpansionEncoding.formula (r+u) ((s+1)+(t+1)) (DyadicTensorGraph.lazyGraph r u s t g h) (12*a*b) S := rfl

def sourceProof (r u s t a b : Nat) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t))
    (eg : ExpansionProofs r s a g) (eh : ExpansionProofs u t b h) (S : Family (r+u)) (k : Nat) (hk : k∈List.range 6) :
    Proof [] [source r u s t a b g h S k] :=
  if h0 : k=0 then DAG.castProof rfl (by rw [h0,source_mass]; rfl) (TensorMassAssembly.majorityProof r u s a g eg S)
  else if h1 : k=1 then DAG.castProof rfl (by rw [h1,source_column]; rfl) (ColumnRoundingReencoding.majorityProof r u s g S)
  else if h2 : k=2 then DAG.castProof rfl (by rw [h2,source_inner]) (InnerMismatchReencoding.proveAutomatic r u t b h eh S)
  else if h3 : k=3 then DAG.castProof rfl (by rw [h3,source_boundary]) (LazyTensorBoundaryCertificates.prove r u s t g h S)
  else if h4 : k=4 then DAG.castProof rfl (by rw [h4,source_mask_inner]) (LazyTensorMixedTransport.innerProof r u s t g h S)
  else DAG.castProof rfl (by
    have h5 : k=5 := by have := List.mem_range.mp hk; omega
    rw [h5,source_mask_column]) (LazyTensorMixedTransport.columnProof r u s t g h S)

def prove (r u s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^u) (2^t))
    (eg : ExpansionProofs r s a g) (eh : ExpansionProofs u t b h) (S : Family (r+u)) :
    Proof [] [EdgeExpansionEncoding.formula (r+u) ((s+1)+(t+1)) (DyadicTensorGraph.lazyGraph r u s t g h) (12*a*b) S] :=
  DAG.castProof rfl (by rw [target_formula])
    (TensorExpansionSyntax.proveFromSources r u s t a b ha hb (pairs r u s t g h S) (widths r u s t g h S)
      (sourceProof r u s t a b g h eg eh S))
end MlkPsim.LK.TensorExpansionCertificates
