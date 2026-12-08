import MlkPsim.HistogramExpansionTransfer
import MlkPsim.VertexHistogramPredicateCertificates
import MlkPsim.EdgeHistogramPredicateSumCertificates

/-! Actual expansion proofs for arbitrary label subsets, transferred to
the sums of separate vertex/edge histogram counters. -/
namespace MlkPsim.LK.HistogramSubsetExpansionCertificates
open CarrySave BalancedCarrySave PermutationCounting
open Expander Network

def counts (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) : Nat → Pair
  | 0 => counter r (VertexHistogramPredicateLayout.tests r P f)
  | 1 => counter (r+s) (PredicateCutCounterBridge.cut r s w P g f)
  | 2 => counter (w+r) (VertexHistogramPredicateLayout.rows r w P f)
  | _ => counter (2*w+(r+s)) (FilteredEdgeHistogramLayout.rows r s w g f (PredicateCutHistogram.crossing w P))

theorem counts_widths (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    HistogramExpansionTransfer.Widths r (r+s) (w+r) (2*w+(r+s)) (counts r s w P g f) := by
  intro j hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases he with rfl | rfl | rfl | rfl
  all_goals exact counter_width _ _

def source (r s _w a : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  EdgeExpansionEncoding.formula r s g a (VertexHistogramPredicateLayout.tests r P f)

def formula (r s w a : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  HistogramExpansionTransfer.target (w+r) (2*w+(r+s)) (2^r) (2^s) a (counts r s w P g f)

def rule (r s w a : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [VertexHistogramPredicateCertificates.formula r w P f,
      EdgeHistogramPredicateSumCertificates.formula r s w P g f, source r s w a P g f]
      [formula r s w a P g f] :=
  HistogramExpansionTransfer.rule r (r+s) (w+r) (2*w+(r+s)) (2^r) (2^s) a
    (by omega) (by omega) (by omega) _ (counts_widths r s w P g f)

def prove (r s w a : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (e : Proof [] [source r s w a P g f]) :
    Proof [] [formula r s w a P g f] :=
  (rule r s w a P g f).applyClosedThree (VertexHistogramPredicateCertificates.prove r w P f hf)
    (EdgeHistogramPredicateSumCertificates.prove r s w P g f hf) e

theorem formula_eval (r s w a : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (formula r s w a P g f).beval v=true ↔
      let M := sumRange (2^w) (fun k => if P k then Counting.count
        (fun i => (HistogramPartition.label w k (f i)).beval v) else 0)
      let B := sumRange (2^(2*w)) (fun k => if PredicateCutHistogram.crossing w P k then Counting.count
        (fun i => (EdgeHistogramCertificates.bin r s w g f (k%2^w) (k/2^w) i).beval v) else 0)
      2*M≤2^r → 2^s*M≤a*B := by
  simp only [formula,HistogramExpansionTransfer.target,counts]
  rw [EdgeExpansionEncoding.pairComparison_eval _ _ _ _ _ _ _ v (counter_width _ _) (counter_width _ _),
    VertexHistogramPredicateLayout.rows_counter,FilteredEdgeHistogramLayout.rows_counter,
    WeightedPairSum.conservation,WeightedPairSum.conservation]
  simp only [VertexHistogramPredicateLayout.leaves_value,FilteredEdgeHistogramLayout.leaves_value]

def leafSize (w : Nat) : Nat :=
  VertexHistogramPredicateLayout.leafSize w+EdgeHistogramPredicateCertificates.leafSizeBound w

theorem counts_bounded (r s w K : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (hK : 1≤K) (hb : ∀i, Bounded (f i) K) (j : Nat) :
    PairBounded (counts r s w P g f j) ((2^(2*w+(r+s)))^10*(leafSize w*K)) := by
  let L := leafSize w*K
  have hL : 1≤L := Nat.mul_pos (by unfold leafSize VertexHistogramPredicateLayout.leafSize; omega) hK
  have hvertex : VertexHistogramPredicateLayout.leafSize w*K≤L := Nat.mul_le_mul_right K (by unfold leafSize; omega)
  have hcut : PredicateCutCounterBridge.leafSizeBound w*K≤L := Nat.mul_le_mul_right K (by
    unfold leafSize EdgeHistogramPredicateCertificates.leafSizeBound; omega)
  have hbin : (20*w+3)*K≤L := Nat.mul_le_mul_right K (by
    unfold leafSize EdgeHistogramPredicateCertificates.leafSizeBound; omega)
  unfold counts
  split
  · exact LazyCutCounterBridge.bounded _ _ L _ (by omega) hL
      (fun i => Nat.le_trans (VertexHistogramPredicateLayout.tests_size r w K P f hf hK hb i) hvertex)
  · exact LazyCutCounterBridge.bounded _ _ L _ (by omega) hL
      (fun i => Nat.le_trans (EdgeHistogramPredicateCertificates.test_cut_sizes r s w P K g f hf hK hb i).2 hcut)
  · exact LazyCutCounterBridge.bounded _ _ L _ (by omega) hL
      (fun _ => Nat.le_trans (VertexHistogramPredicateLayout.matrix_size r w K P f hK hb _ _) hvertex)
  · exact FiniteCounting.counter_bounded_polynomial _ _ L hL
      (fun i => Nat.le_trans (FilteredEdgeHistogramLayout.rows_size r s w K g f _ hK hb i) hbin)

theorem rule_symbols (r s w a K : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (rule r s w a P g f).symbols≤(2^110*leafSize w)*(2^(2*w+(r+s)))^108*K := by
  have h := HistogramExpansionTransfer.rule_symbols r (r+s) (w+r) (2*w+(r+s)) (2^r) (2^s) a
    ((2^(2*w+(r+s)))^10*(leafSize w*K)) (by omega) (by omega) (by omega) _ (counts_widths r s w P g f)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by
      unfold leafSize VertexHistogramPredicateLayout.leafSize; omega) hK))
    (counts_bounded r s w K P g f hf hK hb)
  simpa only [rule,show (108:Nat)=98+10 from rfl,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

def coefficient (w : Nat) : Nat := VertexHistogramPredicateCertificates.coefficient w+
  EdgeHistogramPredicateSumCertificates.coefficient w+14*2^110*leafSize w

theorem prove_symbols (r s w a K : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (e : Proof [] [source r s w a P g f])
    (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (prove r s w a P g f hf e).symbols≤e.symbols+coefficient w*(2^(2*w+(r+s)))^108*K := by
  have h0 := Nat.le_trans (VertexHistogramPredicateCertificates.prove_symbols r w K P f hf hK hb)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : w+r≤2*w+(r+s))) 108)))
  have h1 := EdgeHistogramPredicateSumCertificates.prove_symbols r s w P K g f hf hK hb
  have h2 := Nat.mul_le_mul_left 14 (rule_symbols r s w a K P g f hf hK hb)
  have h := Proof.applyClosedThree_symbols_le (rule r s w a P g f)
    (VertexHistogramPredicateCertificates.prove r w P f hf)
    (EdgeHistogramPredicateSumCertificates.prove r s w P g f hf) e
  change (prove r s w a P g f hf e).symbols≤_ at h
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at h0 h1 h2 ⊢
  omega

end MlkPsim.LK.HistogramSubsetExpansionCertificates
