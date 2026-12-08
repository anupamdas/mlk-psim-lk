import MlkPsim.BoundaryPerturbationBounds

/-! Closed ordinary-LK boundary perturbation on the original cut and
disagreement counters, for arbitrary formula-valued sets. -/
namespace MlkPsim.LK.BoundaryPerturbationCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (cut)
open BoundaryRoundingLayout (four four_value four_width zero)

def pairs (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) (k : Nat) : Pair :=
  if k=0 then WeightedPairSum.build 2 (r+s) (BoundaryRoundingCertificates.left r s g H)
  else if k=1 then WeightedPairSum.build 2 (r+s) (BoundaryRoundingCertificates.right r s g H U)
  else if k=2 then counter (r+s) (cut r s g H)
  else if k=3 then counter (r+s) (cut r s g U)
  else if k=4 then counter (r+s) (BoundaryRoundingLayout.source r s H U)
  else if k=5 then counter (r+s) (BoundaryRoundingLayout.target r s g H U)
  else if k=6 then counter r (BoundaryRoundingCertificates.mismatch r H U)
  else ([],[])
theorem widths (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :
    BoundaryPerturbationRule.Widths r s (pairs r s g H U) := by
  intro k
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ 7≤k by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
  · simpa only [Nat.add_comm,Nat.add_assoc] using WeightedPairSum.width 2 (r+s) (BoundaryRoundingCertificates.left r s g H)
  · simpa only [Nat.add_comm,Nat.add_assoc] using WeightedPairSum.width 2 (r+s) (BoundaryRoundingCertificates.right r s g H U)
  · exact counter_width _ _
  · exact counter_width _ _
  · exact counter_width _ _
  · exact counter_width _ _
  · exact counter_width _ _
  · have h0 : k≠0 := by omega
    have h1 : k≠1 := by omega
    have h2 : k≠2 := by omega
    have h3 : k≠3 := by omega
    have h4 : k≠4 := by omega
    have h5 : k≠5 := by omega
    have h6 : k≠6 := by omega
    simp [pairs,BoundaryPerturbationRule.width,h0,h1,h2,h3,h4,h5,h6,PairWidth]

def replicated (r s : Nat) (D : Family r) := PortReplicationCertificates.repeated r s (counter r D) (counter_width r D)
def conclusion (r s : Nat) (a b d : Pair) (hd : PairWidth d (1+2*r)) :=
  BalancedCountingCertificates.pairLe (1+2*(r+s+2)) a
    (four (1+2*(r+s)) b (PortReplicationCertificates.repeated r s d hd) (PortReplicationCertificates.repeated r s d hd) (zero r s))
def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :=
  conclusion r s (counter (r+s) (cut r s g H)) (counter (r+s) (cut r s g U))
    (counter r (BoundaryRoundingCertificates.mismatch r H U)) (counter_width _ _)
def source (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :=
  BoundaryPerturbationRule.source r s (pairs r s g H U) (widths r s g H U)
def sourceProof (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) (k : Nat) (_hk : k∈List.range 5) :
    Proof [] [source r s g H U k] :=
  if h0 : k=0 then DAG.castProof rfl (by
    rw [h0]; unfold source BoundaryPerturbationRule.source
    simp only [↓reduceIte]
    change [BalancedCountingCertificates.pairLe (1+2*(2+(r+s))) _ _]=_
    rw [show 2+(r+s)=r+s+2 by omega]; rfl) (BoundaryRoundingCertificates.prove r s g H U)
  else if h1 : k=1 then DAG.castProof rfl (by simp [h1,source,BoundaryPerturbationRule.source]; rfl) (BoundaryRoundingLayout.leftProof r s g H)
  else if h2 : k=2 then DAG.castProof rfl (by simp [h2,source,BoundaryPerturbationRule.source]; rfl) (BoundaryRoundingLayout.rightProof r s g H U)
  else if h3 : k=3 then DAG.castProof rfl (by simp [h3,source,BoundaryPerturbationRule.source]; rfl) (BoundaryRoundingLayout.rotationProof r s g H U)
  else DAG.castProof rfl (by simp only [source,BoundaryPerturbationRule.source,h0,h1,h2,h3,↓reduceIte]; rfl)
    (PortReplicationCertificates.prove r s (BoundaryRoundingCertificates.mismatch r H U))
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) : Proof [] [formula r s g H U] :=
  BoundaryPerturbationRule.proveFromSources r s (pairs r s g H U) (widths r s g H U) (sourceProof r s g H U)

theorem conclusion_eval (r s : Nat) (a b d : Pair) (ha : PairWidth a (1+2*(r+s)))
    (hb : PairWidth b (1+2*(r+s))) (hd : PairWidth d (1+2*r)) (v) :
    (conclusion r s a b d hd).beval v=true ↔ pairValue v a≤pairValue v b+2*2^s*pairValue v d := by
  have hr := PortReplicationCertificates.repeated_width r s d hd
  rw [conclusion,BalancedCountingCertificates.pairLe_eval (1+2*(r+s+2)) _ _ v
    (CounterPaddingStructure.width_mono _ (by omega) ha)
    (by simpa only [show (1+2*(r+s))+4=1+2*(r+s+2) by omega] using four_width (1+2*(r+s)) b _ _ (zero r s)),
    four_value (1+2*(r+s)) b _ _ (zero r s) hb hr hr (build_width _ _) v,
    PortReplicationCertificates.repeated_value,zero,CounterPaddingStructure.zero_value]
  simp only [Nat.add_zero,Nat.mul_assoc]
  omega
theorem formula_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) (v) :
    (formula r s g H U).beval v=true ↔ g.boundary (fun i => (H i).beval v)≤
      g.boundary (fun i => (U i).beval v)+2*2^s*Network.Counting.count (fun i => (BoundaryRoundingCertificates.mismatch r H U i).beval v) := by
  rw [formula,conclusion_eval _ _ _ _ _ (counter_width _ _) (counter_width _ _) (counter_width _ _) v,
    BoundaryCountingCertificates.counter_value,BoundaryCountingCertificates.counter_value,FiniteCounting.counter_value]

end MlkPsim.LK.BoundaryPerturbationCertificates
