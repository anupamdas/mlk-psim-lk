import MlkPsim.FilteredEdgeHistogramLayout
import MlkPsim.EdgeHistogramPredicateCertificates

/-! The complete arbitrary-predicate boundary identity expressed as a balanced sum
of the individual separate edge-bin counters. -/
namespace MlkPsim.LK.EdgeHistogramPredicateSumCertificates
open CarrySave BalancedCarrySave PermutationCounting CountingEquality
open Expander Network PredicateCutHistogram
open ThresholdHistogramCertificates (jointWords jointWords_length)

def formula (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  pairEq (1+2*(2*w+(r+s)))
    (counter (2*w+(r+s)) (FilteredEdgeHistogramLayout.rows r s w g f (crossing w P)))
    (counter (r+s) (PredicateCutCounterBridge.cut r s w P g f))

def rule (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [FilteredEdgeHistogramLayout.formula r s w g f (crossing w P),
      EdgeHistogramPredicateCertificates.formula r s w P g f] [formula r s w P g f] :=
  transRule _ _ _ _ (counter_width _ _) (counter_width _ _)
    (CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _))

def prove (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) : Proof [] [formula r s w P g f] :=
  (rule r s w P g f).applyClosedTwo (FilteredEdgeHistogramLayout.prove r s w g f (crossing w P))
    (EdgeHistogramPredicateCertificates.prove r s w P g f hf)

theorem formula_eval (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (formula r s w P g f).beval v=true ↔
      sumRange (2^(2*w)) (fun j => if crossing w P j then
        Counting.count (fun i => (EdgeHistogramCertificates.bin r s w g f (j%2^w) (j/2^w) i).beval v) else 0)=
      g.boundary ((fun i => P (value v (f i)))) := by
  rw [formula,pairEq_eval _ _ _ v (counter_width _ _)
    (CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _)),
    FilteredEdgeHistogramLayout.rows_counter,WeightedPairSum.conservation,FiniteCounting.counter_value,
    PredicateCutCounterBridge.cut,BoundaryCountingCertificates.cut_count]
  simp only [FilteredEdgeHistogramLayout.leaves_value,PredicateHistogramCertificates.test_eval]

theorem rule_symbols (r s w : Nat) (P : Nat → Bool) (K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (rule r s w P g f).symbols≤(2^46*EdgeHistogramPredicateCertificates.leafSizeBound w)*(2^(2*w+(r+s)))^44*K := by
  let L := EdgeHistogramPredicateCertificates.leafSizeBound w*K
  have hL : 1≤L := Nat.mul_pos (by unfold EdgeHistogramPredicateCertificates.leafSizeBound; omega) hK
  have hm : (20*w+3)*K≤L := Nat.mul_le_mul_right K (by unfold EdgeHistogramPredicateCertificates.leafSizeBound; omega)
  have h0 := FiniteCounting.counter_bounded_polynomial (2*w+(r+s))
    (FilteredEdgeHistogramLayout.rows r s w g f (crossing w P)) L hL
    (fun i => Nat.le_trans (FilteredEdgeHistogramLayout.rows_size r s w K g f _ hK hb i) hm)
  have h1 := EdgeHistogramPredicateCertificates.counts_bounded r s w P K g f hf hK hb 2
  have h2 := EdgeHistogramPredicateCertificates.counts_bounded r s w P K g f hf hK hb 1
  have h := transRule_symbols (1+2*(2*w+(r+s))) ((2^(2*w+(r+s)))^10*L) _ _ _
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hL) (counter_width _ _) (counter_width _ _)
    (CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _)) h0 h1 h2
  have ht := GlobalConservationBounds.trans_substitution_polynomial (2*w+(r+s)) L
  exact Nat.le_trans h (by simpa only [L,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht)

def coefficient (w : Nat) : Nat :=
  2^162*(CountingSplit.splitLeafBudget+1)*(20*w+3)+EdgeHistogramPredicateCertificates.coefficient w+
    6*2^46*EdgeHistogramPredicateCertificates.leafSizeBound w

theorem prove_symbols (r s w : Nat) (P : Nat → Bool) (K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w P g f hf).symbols≤coefficient w*(2^(2*w+(r+s)))^108*K := by
  have h0 := Nat.le_trans (FilteredEdgeHistogramLayout.prove_symbols r s w K g f (crossing w P) hK hb)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide : 86≤108))))
  have h1 := EdgeHistogramPredicateCertificates.prove_symbols r s w P K g f hf hK hb
  have h2 := Nat.le_trans (rule_symbols r s w P K g f hf hK hb)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide : 44≤108))))
  have h := applyClosedTwo_symbols_le (rule r s w P g f)
    (FilteredEdgeHistogramLayout.prove r s w g f (crossing w P)) (EdgeHistogramPredicateCertificates.prove r s w P g f hf)
  change (prove r s w P g f hf).symbols≤_ at h
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at h0 h1 h2 ⊢
  omega

end MlkPsim.LK.EdgeHistogramPredicateSumCertificates
