import MlkPsim.JointHistogramBridge
import MlkPsim.EdgeHistogramRowCertificates

/-! Filtered edge bins in label-major order. The resulting counter is an
arithmetic expression in the individual short bin counters. -/
namespace MlkPsim.LK.FilteredEdgeHistogramLayout
open CarrySave BalancedCarrySave PermutationCounting
open Expander Network

def matrix (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (P : Nat → Bool) : Fin (2^(2*w)) → Fin (2^(r+s)) → Formula :=
  fun k i => if P k.val then EdgeHistogramCertificates.bin r s w g f (k.val%2^w) (k.val/2^w) i else .bot

def rows (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (P : Nat → Bool) : Family (2*w+(r+s)) := CounterTransposeCertificates.rows (2*w) (r+s) (matrix r s w g f P)

theorem columns_binAt (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) :
    CounterTransposeCertificates.columns (2*w) (r+s) (matrix r s w g f P)=JointHistogramBridge.binAt r s w g f P := rfl

def leaves (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (P : Nat → Bool) (k : Nat) : WeightedPairSum.Leaf (r+s) :=
  ⟨counter (r+s) (fun i => if P k then EdgeHistogramCertificates.bin r s w g f (k%2^w) (k/2^w) i else .bot),
    counter_width _ _⟩

theorem rows_counter (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) :
    counter (2*w+(r+s)) (rows r s w g f P)=WeightedPairSum.build (r+s) (2*w) (leaves r s w g f P) := by
  change build (2*w+(r+s)) _=WeightedPairSum.build (r+s) (2*w)
    (CounterBlockStructure.row (r+s) (fun k => extend (fun i =>
      if P k then EdgeHistogramCertificates.bin r s w g f (k%2^w) (k/2^w) i else .bot)))
  rw [CounterBlockStructure.flatten_rows,Nat.add_comm (r+s) (2*w)]
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hp : i%2^(r+s)<2^(r+s) := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [rows,CounterTransposeCertificates.rows,matrix,BoundaryCountingCertificates.decode,
    Grid.row,Grid.col,Fin.coe_cast,CounterBlockStructure.flat,extend_below _ _ hp]

theorem leaves_value (r s w k : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (P : Nat → Bool) (v : Nat → Bool) :
    pairValue v (leaves r s w g f P k).val=
      if P k then Counting.count (fun i => (EdgeHistogramCertificates.bin r s w g f (k%2^w) (k/2^w) i).beval v) else 0 := by
  simp only [leaves,FiniteCounting.counter_value]
  cases h : P k <;> simp only [h,Bool.false_eq_true,↓reduceIte,Formula.beval]
  exact Counting.sum_zero

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (P : Nat → Bool) : Formula :=
  PermutationCounting.formula (2*w+(r+s)) (rows r s w g f P) (JointHistogramBridge.binAt r s w g f P)

def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (P : Nat → Bool) :
    Proof [] [formula r s w g f P] := CounterTransposeCertificates.prove _ _ _

theorem rows_size (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (P : Nat → Bool) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (i : Fin (2^(2*w+(r+s)))) :
    (rows r s w g f P i).size≤(20*w+3)*K := by
  unfold rows CounterTransposeCertificates.rows matrix
  split
  · exact EdgeHistogramRowCertificates.bin_size _ _ _ _ _ _ _ _ hK hb _
  · exact Nat.mul_pos (by omega) hK

theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (P : Nat → Bool) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f P).symbols≤(2^162*(CountingSplit.splitLeafBudget+1)*(20*w+3))*(2^(2*w+(r+s)))^86*K := by
  have h := CounterTransposeCertificates.prove_symbols (2*w) (r+s) ((20*w+3)*K) (matrix r s w g f P)
    (Nat.mul_pos (by omega) hK) (by
      intro k i
      unfold matrix
      split
      · exact EdgeHistogramRowCertificates.bin_size _ _ _ _ _ _ _ _ hK hb _
      · exact Nat.mul_pos (by omega) hK)
  simpa only [prove,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

end MlkPsim.LK.FilteredEdgeHistogramLayout
