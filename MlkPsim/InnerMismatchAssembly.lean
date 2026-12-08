import MlkPsim.InnerMismatchBounds

/-! The row transformers are combined by balanced integer summation. Each row
uses its two source expansion proofs once, before the fixed conjunction cost. -/
namespace MlkPsim.LK.InnerMismatchAssembly
open CarrySave BalancedCarrySave PermutationCounting Expander Network
open BoundaryCountingCertificates (encode decode complement cut)

def index (r i : Nat) : Fin (2^r) := ⟨i%2^r,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
def row (r u : Nat) (S : Family (r+u)) (i : Nat) := ColumnRoundingCertificates.row r u S (index r i)
def left (r u t q : Nat) (S : Family (r+u)) (i : Nat) : WeightedPairSum.Leaf (InnerMismatchSyntax.w u t q) :=
  ⟨InnerMismatchSyntax.scale u t q (2^t) (counter u (InnerMismatchCertificates.disagreement u (row r u S i))),
    InnerMismatchSyntax.scale_width _ _ _ _ _⟩
def right (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (i : Nat) : WeightedPairSum.Leaf (InnerMismatchSyntax.w u t q) :=
  ⟨InnerMismatchSyntax.scale u t q b (counter (u+t) (cut u t h (row r u S i))),
    InnerMismatchSyntax.scale_width _ _ _ _ _⟩

def formula (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) :=
  WeightedMonotonicity.comparison (InnerMismatchSyntax.w u t q) r (left r u t q S) (right r u t q b h S)
def rowProof (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (hb : b<2^q)
    (e : ∀T : Family u, Proof [] [EdgeExpansionEncoding.formula u t h b T]) (i : Nat) (_hi : i<2^r) :
    Proof [] [BalancedCountingCertificates.pairLe (1+2*InnerMismatchSyntax.w u t q) (left r u t q S i).val (right r u t q b h S i).val] :=
  InnerMismatchCertificates.prove u t q b h (row r u S i) hb (e (row r u S i)) (e (complement u (row r u S i)))
def prove (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (hb : b<2^q)
    (e : ∀T : Family u, Proof [] [EdgeExpansionEncoding.formula u t h b T]) : Proof [] [formula r u t q b h S] :=
  WeightedMonotonicity.proveUnder (InnerMismatchSyntax.w u t q) r (left r u t q S) (right r u t q b h S) (rowProof r u t q b h S hb e)

theorem sum_rows (r : Nat) (f : Fin (2^r) → Nat) : sumRange (2^r) (fun i => f (index r i))=Counting.sum f := by
  rw [FiniteCounting.sumRange_eq_sum]
  apply Counting.sum_congr
  intro i
  have hi : index r i.val=i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  rw [hi]

theorem row_disagreement (r u : Nat) (S : Family (r+u)) (v : Fin (2^r)) (j : Fin (2^u)) :
    InnerMismatchCertificates.disagreement u (ColumnRoundingCertificates.row r u S v) j=
      ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S (encode r u (v,j)) := by
  simp only [ColumnRoundingCertificates.discrepancy,BoundaryRoundingCertificates.mismatch,
    ColumnRoundingCertificates.lift,BoundaryCountingCertificates.decode_encode]
  rfl

theorem left_value (r u t q : Nat) (S : Family (r+u)) (z : Nat → Bool) :
    pairValue z (WeightedPairSum.build (InnerMismatchSyntax.w u t q) r (left r u t q S))=
      2^t*Counting.count (fun i => (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S i).beval z) := by
  have he : 2^t<2^(t+q+1) := Nat.pow_lt_pow_of_lt (by decide) (by omega)
  have hp (i) : PairWidth (counter u (InnerMismatchCertificates.disagreement u (row r u S i))) (InnerMismatchSyntax.V u t) :=
    CounterPaddingStructure.width_mono _ (by unfold InnerMismatchSyntax.V; omega) (counter_width _ _)
  rw [WeightedPairSum.conservation]
  have hv (i) : pairValue z (left r u t q S i).val=2^t*Counting.count (fun j => (InnerMismatchCertificates.disagreement u (row r u S i) j).beval z) := by
    rw [left,InnerMismatchSyntax.scale_value u t q (2^t) _ (hp i) he,FiniteCounting.counter_value]
  simp only [hv,row]
  rw [sum_rows r (fun v => 2^t*Counting.count (fun j => (InnerMismatchCertificates.disagreement u (ColumnRoundingCertificates.row r u S v) j).beval z)),RotationGraph.sum_mul_left]
  congr 1
  unfold Counting.count
  rw [DyadicTensorGraph.sum_encode r u]
  apply Counting.sum_congr
  intro v
  apply Counting.sum_congr
  intro j
  exact congrArg (fun F : Formula => Counting.bit (F.beval z)) (row_disagreement r u S v j)

theorem right_value (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (hb : b<2^q) (z) :
    pairValue z (WeightedPairSum.build (InnerMismatchSyntax.w u t q) r (right r u t q b h S))=
      b*Counting.count (fun i => (LazyTensorBoundaryCertificates.inner r u t h S i).beval z) := by
  have hb' : b<2^(t+q+1) := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
  rw [WeightedPairSum.conservation]
  simp only [right,InnerMismatchSyntax.scale_value _ _ _ _ _ (counter_width _ _) hb',BoundaryCountingCertificates.counter_value,row]
  rw [sum_rows r (fun v => b*h.boundary (fun j => (ColumnRoundingCertificates.row r u S v j).beval z)),RotationGraph.sum_mul_left,LazyTensorBoundaryCertificates.inner_count]
  rfl

theorem formula_eval (r u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (hb : b<2^q) (z) :
    (formula r u t q b h S).beval z=true ↔
      2^t*Counting.count (fun i => (ColumnRoundingCertificates.discrepancy r u (ColumnRoundingCertificates.majority r u S) S i).beval z)≤
      b*Counting.count (fun i => (LazyTensorBoundaryCertificates.inner r u t h S i).beval z) := by
  rw [formula,WeightedMonotonicity.comparison,BalancedCountingCertificates.pairLe_eval _ _ _ z
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _),left_value,right_value _ _ _ _ _ _ _ hb]

/-- The coefficient of the local proof budget is the number of rows, not
an unnecessarily large polynomial majorant for the structural work. -/
theorem sum_budget_split (w r K P G : Nat) :
    WeightedMonotonicity.budget w r K P G=2^r*P+WeightedMonotonicity.budget w r K 0 G := by
  induction r with
  | zero => simp [WeightedMonotonicity.budget]
  | succ r ih =>
    simp only [WeightedMonotonicity.budget,ih,Nat.pow_succ,Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc]

def leafBound (u t q K : Nat) := InnerMismatchSyntax.scaleBudget (InnerMismatchSyntax.W u t q)*InnerMismatchCertificates.leafBound u t K
def budget (r u t q K E : Nat) := 2^r*InnerMismatchCertificates.budget u t q K E+
  2^(94+49*InnerMismatchSyntax.w u t q)*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49*(leafBound u t q K+1)

theorem prove_symbols (r u t q b K B : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family (r+u)) (hb : b<2^q)
    (e : ∀T : Family u, Proof [] [EdgeExpansionEncoding.formula u t h b T])
    (hK : 1≤K) (hS : ∀i, (S i).size≤K)
    (hE : ∀T, (∀i, (T i).size≤2*K) → (e T).symbols≤B) :
    (prove r u t q b h S hb e).symbols≤budget r u t q K (2*B) := by
  have hM : 1≤InnerMismatchCertificates.leafBound u t K :=
    Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by decide)
      (Nat.le_trans hK (InnerMismatchCertificates.majorityBound_ge u K)))
  have hA : 1≤InnerMismatchSyntax.scaleBudget (InnerMismatchSyntax.W u t q) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))
  have hL : 1≤leafBound u t q K := Nat.mul_pos hA hM
  have hl (i) : PairBounded (left r u t q S i).val (leafBound u t q K) :=
    InnerMismatchSyntax.scale_bounded u t q (2^t) _ _ hM
      (InnerMismatchCertificates.pairs_bounded u t K h (row r u S i) hK (fun _ => hS _) 2)
  have hr (i) : PairBounded (right r u t q b h S i).val (leafBound u t q K) :=
    InnerMismatchSyntax.scale_bounded u t q b _ _ hM
      (InnerMismatchCertificates.pairs_bounded u t K h (row r u S i) hK (fun _ => hS _) 3)
  have hp (i hi) : (rowProof r u t q b h S hb e i hi).symbols≤InnerMismatchCertificates.budget u t q K (2*B) := by
    have hrow : ∀j, (row r u S i j).size≤K := fun _ => hS _
    have h0 := hE (row r u S i) (fun j => by have := hrow j; omega)
    have h1 := hE (complement u (row r u S i)) (TensorMassAssembly.complement_size u K _ hK hrow)
    have hh := InnerMismatchCertificates.prove_symbols u t q b K h (row r u S i) hb
      (e (row r u S i)) (e (complement u (row r u S i))) hK hrow
    rw [InnerMismatchCertificates.budget_split] at hh ⊢
    change (rowProof r u t q b h S hb e i hi).symbols≤_ at hh
    have hm := Nat.mul_le_mul_left 49 (show (e (row r u S i)).symbols+(e (complement u (row r u S i))).symbols≤2*B by omega)
    omega
  have hh := WeightedMonotonicity.proveUnder_symbols (InnerMismatchSyntax.w u t q) r _ _ (rowProof r u t q b h S hb e)
    (leafBound u t q K) (InnerMismatchCertificates.budget u t q K (2*B)) 0 hL (fun i _ => hl i) (fun i _ => hr i) hp (Nat.le_refl _)
  rw [sum_budget_split] at hh
  have hc := WeightedMonotonicity.budget_polynomial (InnerMismatchSyntax.w u t q) r (leafBound u t q K) 0 0
  simp only [Nat.add_zero] at hc
  exact Nat.le_trans hh (Nat.add_le_add_left hc _)

theorem budget_split (r u t q K E : Nat) : budget r u t q K E=(49*2^r)*E+budget r u t q K 0 := by
  unfold budget
  rw [InnerMismatchCertificates.budget_split u t q K E]
  simp only [Nat.mul_add]
  rw [Nat.mul_left_comm (2^r) 49 E]
  simp only [Nat.mul_assoc,Nat.add_assoc]

end MlkPsim.LK.InnerMismatchAssembly
