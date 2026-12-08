import MlkPsim.PredicateCutHistogram
import MlkPsim.CounterTransposeCertificates
import MlkPsim.SparseBlockCounterBridge

/-! Separate vertex bins, summed in label-major order, and their exact
port-major histogram layout for an arbitrary predicate of the labels. -/
namespace MlkPsim.LK.VertexHistogramPredicateLayout
open CarrySave BalancedCarrySave PermutationCounting
open ThresholdHistogramCertificates (vertexWords)
open Network

def matrix (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) :
    Fin (2^w) → Fin (2^r) → Formula :=
  fun k i => PredicateHistogramCertificates.filtered w P (f i) k.val

def rows (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) : Family (w+r) :=
  CounterTransposeCertificates.rows w r (matrix r w P f)

def columns (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) : Family (w+r) :=
  CounterTransposeCertificates.columns w r (matrix r w P f)

def tests (r : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) : Family r :=
  fun i => PredicateHistogramCertificates.test P (f i)

def leaves (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (k : Nat) : WeightedPairSum.Leaf r :=
  ⟨counter r (fun i => PredicateHistogramCertificates.filtered w P (f i) k),counter_width _ _⟩

theorem rows_counter (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) :
    counter (w+r) (rows r w P f)=WeightedPairSum.build r w (leaves r w P f) := by
  change build (w+r) _=WeightedPairSum.build r w
    (CounterBlockStructure.row r (fun k => extend (fun i => PredicateHistogramCertificates.filtered w P (f i) k)))
  rw [CounterBlockStructure.flatten_rows,Nat.add_comm r w]
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hp : i%2^r<2^r := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [rows,CounterTransposeCertificates.rows,matrix,BoundaryCountingCertificates.decode,
    Grid.row,Grid.col,Fin.coe_cast,CounterBlockStructure.flat,extend_below _ _ hp]

theorem columns_counter (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) :
    counter (w+r) (columns r w P f)=
      build (w+r) (PredicateHistogramCertificates.histogram w P (vertexWords r w f)) := by
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hp : i/2^w<2^r := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by
    simpa only [Nat.pow_add,Nat.mul_comm] using hi)
  simp only [columns,CounterTransposeCertificates.columns,matrix,BoundaryCountingCertificates.decode,
    Grid.row,Grid.col,Fin.coe_cast,PredicateHistogramCertificates.histogram,
    CounterBlockStructure.flat,vertexWords,dif_pos hp]

theorem selected_tests (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) :
    build (w+r) (GatedHistogramPartition.selectedArray w
      (fun i => PredicateHistogramCertificates.test P (vertexWords r w f i)))=
    build (w+r) (GatedHistogramPartition.selectedArray w (extend (tests r P f))) := by
  apply CounterBlockStructure.build_congr
  intro i hi
  have hp : i/2^w<2^r := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by
    simpa only [Nat.pow_add,Nat.mul_comm] using hi)
  simp only [GatedHistogramPartition.selectedArray,CounterBlockStructure.flat,
    vertexWords,dif_pos hp,extend_below _ _ hp,tests]

theorem leaves_value (r w k : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    pairValue v (leaves r w P f k).val=
      if P k then Counting.count (fun i => (HistogramPartition.label w k (f i)).beval v) else 0 := by
  simp only [leaves,FiniteCounting.counter_value,PredicateHistogramCertificates.filtered]
  cases h : P k <;> simp only [h,Bool.false_eq_true,↓reduceIte,Formula.beval]
  exact Counting.sum_zero

def leafSize (w : Nat) : Nat := 10*w+1+7*2^w

theorem matrix_size (r w K : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀i, Bounded (f i) K) (k : Fin (2^w)) (i : Fin (2^r)) :
    (matrix r w P f k i).size≤leafSize w*K := by
  unfold matrix PredicateHistogramCertificates.filtered
  split
  · exact Nat.le_trans (HistogramPartition.label_size w k.val K (f i) hK (hb i))
      (Nat.mul_le_mul_right K (by unfold leafSize; omega))
  · exact Nat.mul_pos (by unfold leafSize; omega) hK

theorem tests_size (r w K : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word)
    (hf : ∀i, (f i).length=w) (hK : 1≤K) (hb : ∀i, Bounded (f i) K) (i : Fin (2^r)) :
    (tests r P f i).size≤leafSize w*K := by
  have h := BoundedMultiplication.select_size (f i)
    (fun bs => P (BoundedMultiplication.bitsValue bs)) K hK (hb i)
  rw [hf i] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right K (by unfold leafSize; omega))

end MlkPsim.LK.VertexHistogramPredicateLayout
