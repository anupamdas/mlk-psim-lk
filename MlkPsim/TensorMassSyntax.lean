import MlkPsim.TensorMassNumeric
import MlkPsim.FiniteComplementCertificates

/-! Shared syntax retains the original expansion formulas, complements,
replication counters and three exact disagreement identities. -/
namespace MlkPsim.LK.TensorMassSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open HistogramSummaryPacking

def height (r u s k : Nat) := if k=2 ∨ k=3 then r else if k=4 ∨ k=5 then r+s else r+u
def Widths (r u s : Nat) (p : Nat → Pair) := ∀k, PairWidth (p k) (1+2*height r u s k)
def R (r u s : Nat) := r+u+s
def U (r u s : Nat) := 1+2*R r u s

theorem height_le (r u s k : Nat) : height r u s k≤R r u s := by
  unfold height R; split <;> try omega
  split <;> omega
theorem all_widths (r u s : Nat) (p : Nat → Pair) (hp : Widths r u s p) (k) : PairWidth (p k) (U r u s) :=
  CounterPaddingStructure.width_mono _ (by have := height_le r u s k; unfold U; omega) (hp k)

def constant (r : Nat) (F : Formula) := counter r (fun _ => F)
def partition (r : Nat) (p q : Pair) :=
  BalancedSumCertificates.sumEq (1+2*r) p q (constant r .top) (constant r (.neg .top))

theorem constant_width (r : Nat) (F : Formula) : PairWidth (constant r F) (1+2*r) := counter_width _ _
theorem partition_eval (r : Nat) (p q : Pair) (hp : PairWidth p (1+2*r)) (hq : PairWidth q (1+2*r)) (v) :
    (partition r p q).beval v=true ↔ pairValue v p+pairValue v q=2^r := by
  rw [partition,BalancedSumCertificates.sumEq_eval (1+2*r) _ _ _ _ v hp hq (constant_width _ _) (constant_width _ _)]
  simp [constant,FiniteCounting.counter_value,Network.Counting.count,Formula.beval,Network.Counting.bit,Network.Counting.sum_const]

def source (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) (k : Nat) :=
  if k=0 then EdgeExpansionEncoding.pairComparison (1+2*r) (1+2*(r+s)) (2^r) (2^s) a (p 2) (p 4)
  else if k=1 then EdgeExpansionEncoding.pairComparison (1+2*r) (1+2*(r+s)) (2^r) (2^s) a (p 3) (p 5)
  else if k=2 then pairEq (1+2*(r+s)) (p 4) (p 5)
  else if k=3 then partition r (p 2) (p 3)
  else if k=4 then partition (r+u) (p 0) (p 1)
  else if k=5 then pairEq (1+2*(r+u)) (p 6) (PortReplicationCertificates.repeated r u (p 2) (hp 2))
  else if k=6 then pairEq (1+2*(r+u)) (p 7) (PortReplicationCertificates.repeated r u (p 3) (hp 3))
  else if k=7 then BalancedSumCertificates.sumEq (1+2*(r+u)) (p 0) (p 9) (p 6) (p 10)
  else if k=8 then BalancedSumCertificates.sumEq (1+2*(r+u)) (p 1) (p 10) (p 7) (p 9)
  else BalancedSumCertificates.sumEq (1+2*(r+u)) (p 9) (p 10) (p 8) (constant (r+u) .bot)

def post (r u s a : Nat) (bs : List Bool) : Bool :=
  let x := fun j => HistogramPoincareCertificates.decode (U r u s) j bs
  decide (2*(x 0+x 1)≤2^r*2^u → 2^s*(x 0+x 1)≤a*2^u*(x 8+x 9)+2^s*(x 16+x 17))
def target (r u s a : Nat) (p : Nat → Pair) :=
  ShortSummaryCertificates.formula (22*U r u s) (pack (U r u s) 22 (HistogramPairProxy.inputs p)) (post r u s a)
def antecedent (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) :=
  HistogramAllSubsetsCertificates.conjunction (source r u s a p hp) (List.range 10)

theorem target_eval (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) (v) :
    (target r u s a p).beval v=true ↔
      (2*pairValue v (p 0)≤2^r*2^u →
        2^s*pairValue v (p 0)≤a*2^u*pairValue v (p 4)+2^s*pairValue v (p 8)) := by
  have hw (j) : (HistogramPairProxy.inputs p j).length≤U r u s := by
    unfold HistogramPairProxy.inputs; split
    · exact (all_widths r u s p hp _).1
    · exact (all_widths r u s p hp _).2
  rw [target,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [post,decode_pack (U r u s) 22 0 _ (by decide) v (hw 0),
    decode_pack (U r u s) 22 1 _ (by decide) v (hw 1),decode_pack (U r u s) 22 8 _ (by decide) v (hw 8),
    decode_pack (U r u s) 22 9 _ (by decide) v (hw 9),decode_pack (U r u s) 22 16 _ (by decide) v (hw 16),
    decode_pack (U r u s) 22 17 _ (by decide) v (hw 17),decide_eq_true_eq]
  rfl

theorem valid (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) (v)
    (hs : (antecedent r u s a p hp).beval v=true) : (target r u s a p).beval v=true := by
  rw [antecedent,HistogramAllSubsetsCertificates.conjunction_eval] at hs
  have h0 := hs 0 (by simp)
  have h1 := hs 1 (by simp)
  have h2 := hs 2 (by simp)
  have h3 := hs 3 (by simp)
  have h4 := hs 4 (by simp)
  have h5 := hs 5 (by simp)
  have h6 := hs 6 (by simp)
  have h7 := hs 7 (by simp)
  have h8 := hs 8 (by simp)
  have h9 := hs 9 (by simp)
  simp [source] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [EdgeExpansionEncoding.pairComparison_eval (1+2*r) (1+2*(r+s)) _ _ _ _ _ v (hp 2) (hp 4)] at h0
  rw [EdgeExpansionEncoding.pairComparison_eval (1+2*r) (1+2*(r+s)) _ _ _ _ _ v (hp 3) (hp 5)] at h1
  rw [pairEq_eval (1+2*(r+s)) _ _ v (hp 4) (hp 5)] at h2
  rw [partition_eval r _ _ (hp 2) (hp 3) v] at h3
  rw [partition_eval (r+u) _ _ (hp 0) (hp 1) v,Nat.pow_add] at h4
  rw [pairEq_eval (1+2*(r+u)) _ _ v (hp 6) (PortReplicationCertificates.repeated_width _ _ _ _),PortReplicationCertificates.repeated_value] at h5
  rw [pairEq_eval (1+2*(r+u)) _ _ v (hp 7) (PortReplicationCertificates.repeated_width _ _ _ _),PortReplicationCertificates.repeated_value] at h6
  rw [BalancedSumCertificates.sumEq_eval (1+2*(r+u)) _ _ _ _ v (hp 0) (hp 9) (hp 6) (hp 10)] at h7
  rw [BalancedSumCertificates.sumEq_eval (1+2*(r+u)) _ _ _ _ v (hp 1) (hp 10) (hp 7) (hp 9)] at h8
  rw [BalancedSumCertificates.sumEq_eval (1+2*(r+u)) _ _ _ _ v (hp 9) (hp 10) (hp 8) (constant_width _ _)] at h9
  have hz : pairValue v (constant (r+u) .bot)=0 := by
    simp [constant,FiniteCounting.counter_value,Network.Counting.count,Formula.beval,Network.Counting.bit,Network.Counting.sum_zero]
  rw [hz,Nat.add_zero] at h9
  rw [target_eval r u s a p hp v]
  exact TensorMassNumeric.conclude _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 h4 h2 h5 h6 h7 h8 h9 h0 h1

end MlkPsim.LK.TensorMassSyntax
