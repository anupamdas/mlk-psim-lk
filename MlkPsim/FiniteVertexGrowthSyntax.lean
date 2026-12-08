import MlkPsim.VertexGrowthNumeric
import MlkPsim.FinitePartitionSyntax
import MlkPsim.TensorMassRuleBounds
import MlkPsim.PortNeighborhoodCounting

/-! One vertex-growth step uses eight original counter pairs. Its eight
premises retain the original edge-expansion formulas and exact multiplicities. -/
namespace MlkPsim.LK.FiniteVertexGrowthSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open HistogramSummaryPacking
open FinitePartitionSyntax (constant partition constant_width partition_eval)

def height (r s k : Nat) := if k=2 ∨ k=3 ∨ k=6 then r+s else r
def Widths (r s : Nat) (p : Nat → Pair) := ∀k, PairWidth (p k) (1+2*height r s k)
def R (r s : Nat) := r+s
def U (r s : Nat) := 1+2*R r s
theorem height_le (r s k : Nat) : height r s k≤R r s := by unfold height R; split <;> omega
theorem all_widths (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) (k) : PairWidth (p k) (U r s) :=
  CounterPaddingStructure.width_mono _ (by have := height_le r s k; unfold U; omega) (hp k)

def source (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) (k : Nat) :=
  if k=0 then EdgeExpansionEncoding.pairComparison (1+2*r) (1+2*(r+s)) n (2^s) a (p 0) (p 2)
  else if k=1 then EdgeExpansionEncoding.pairComparison (1+2*r) (1+2*(r+s)) n (2^s) a (p 1) (p 3)
  else if k=2 then pairEq (1+2*(r+s)) (p 2) (p 3)
  else if k=3 then partition r n (p 0) (p 1)
  else if k=4 then BalancedCountingCertificates.pairLe (1+2*(r+s)) (p 3) (p 6)
  else if k=5 then pairEq (1+2*(r+s)) (p 6) (PortReplicationCertificates.repeated r s (p 4) (hp 4))
  else if k=6 then CountingSumInequality.sumLe (1+2*r) (p 0) (p 4) (p 5)
  else partition r n (p 5) (p 7)
def predicate (r s n a : Nat) (bs : List Bool) : Bool :=
  let x := fun j => HistogramPoincareCertificates.decode (U r s) j bs
  decide ((x 0+x 1)≤(x 10+x 11) ∧ (x 10+x 11)≤n ∧
    a*(x 0+x 1)+min (x 0+x 1) (n-(x 0+x 1))≤a*(x 10+x 11))
def target (r s n a : Nat) (p : Nat → Pair) :=
  ShortSummaryCertificates.formula (16*U r s) (pack (U r s) 16 (HistogramPairProxy.inputs p)) (predicate r s n a)
def antecedent (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) :=
  HistogramAllSubsetsCertificates.conjunction (source r s n a p hp) (List.range 8)
theorem target_eval (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) (v) :
    (target r s n a p).beval v=true ↔
      Expander.VertexGrowthIteration.Step a n (pairValue v (p 0)) (pairValue v (p 5)) := by
  have hw (j) : (HistogramPairProxy.inputs p j).length≤U r s := by
    unfold HistogramPairProxy.inputs; split
    · exact (all_widths r s p hp _).1
    · exact (all_widths r s p hp _).2
  rw [target,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [predicate,decode_pack (U r s) 16 0 _ (by decide) v (hw 0),
    decode_pack (U r s) 16 1 _ (by decide) v (hw 1),
    decode_pack (U r s) 16 10 _ (by decide) v (hw 10),
    decode_pack (U r s) 16 11 _ (by decide) v (hw 11),decide_eq_true_eq]
  rfl
theorem valid (r s n a : Nat) (hn : n≤2^r) (p : Nat → Pair) (hp : Widths r s p) (v)
    (hs : (antecedent r s n a p hp).beval v=true) : (target r s n a p).beval v=true := by
  rw [antecedent,HistogramAllSubsetsCertificates.conjunction_eval] at hs
  have h0 := hs 0 (by simp)
  have h1 := hs 1 (by simp)
  have h2 := hs 2 (by simp)
  have h3 := hs 3 (by simp)
  have h4 := hs 4 (by simp)
  have h5 := hs 5 (by simp)
  have h6 := hs 6 (by simp)
  have h7 := hs 7 (by simp)
  simp [source] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [EdgeExpansionEncoding.pairComparison_eval (1+2*r) (1+2*(r+s)) _ _ _ _ _ v (hp 0) (hp 2)] at h0
  rw [EdgeExpansionEncoding.pairComparison_eval (1+2*r) (1+2*(r+s)) _ _ _ _ _ v (hp 1) (hp 3)] at h1
  rw [pairEq_eval (1+2*(r+s)) _ _ v (hp 2) (hp 3)] at h2
  rw [partition_eval r n hn _ _ (hp 0) (hp 1) v] at h3
  rw [BalancedCountingCertificates.pairLe_eval (1+2*(r+s)) _ _ v (hp 3) (hp 6)] at h4
  rw [pairEq_eval (1+2*(r+s)) _ _ v (hp 6) (PortReplicationCertificates.repeated_width _ _ _ _),
    PortReplicationCertificates.repeated_value] at h5
  rw [CountingSumInequality.sumLe_eval (1+2*r) _ _ _ v (hp 0) (hp 4) (hp 5)] at h6
  rw [partition_eval r n hn _ _ (hp 5) (hp 7) v] at h7
  rw [target_eval r s n a p hp v]
  rw [h5] at h4
  exact Expander.VertexGrowthNumeric.conclude _ _ _ _ _ _ _ _ _ _ (Nat.two_pow_pos s) h3 h2 h4 h6 h7 h0 h1

end MlkPsim.LK.FiniteVertexGrowthSyntax
