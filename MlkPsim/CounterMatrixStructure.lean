import MlkPsim.CounterBlockStructure
import MlkPsim.CounterTransposeCertificates

/-! Exact matrix-counter syntax, including both balanced merge orders. -/
namespace MlkPsim.LK.CounterMatrixStructure
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates

theorem sum_congr (w r : Nat) (f g : Nat → WeightedPairSum.Leaf w)
    (h : ∀i, i<2^r → f i=g i) : WeightedPairSum.build w r f=WeightedPairSum.build w r g := by
  induction r generalizing f g with
  | zero => simp only [WeightedPairSum.build,h 0 (by decide)]
  | succ r ih =>
    simp only [WeightedPairSum.build]
    rw [ih f g (by intro i hi; apply h; rw [Nat.pow_succ]; omega)]
    rw [ih (fun i => f (2^r+i)) (fun i => g (2^r+i))
      (by intro i hi; apply h; rw [Nat.pow_succ]; omega)]

def rowLeaf (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) (i : Nat) : WeightedPairSum.Leaf s :=
  ⟨counter s (fun j => if hi : i<2^r then f ⟨i,hi⟩ j else .bot),build_width _ _⟩

theorem rowLeaf_below (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) (i : Nat) (hi : i<2^r) :
    (rowLeaf r s f i).val=counter s (f ⟨i,hi⟩) := by simp only [rowLeaf,hi,↓reduceDIte]

theorem rows_flatten (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) :
    WeightedPairSum.build s r (rowLeaf r s f)=counter (r+s) (CounterTransposeCertificates.rows r s f) := by
  change WeightedPairSum.build s r (CounterBlockStructure.row s
    (fun i j => extend (fun k => if hi : i<2^r then f ⟨i,hi⟩ k else .bot) j))=_
  rw [CounterBlockStructure.flatten_rows]
  rw [Nat.add_comm s r]
  apply CounterBlockStructure.build_congr
  intro i hi
  have hj : i%2^s<2^s := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hv : i/2^s<2^r := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr
    simpa only [Nat.pow_add] using hi
  simp only [CounterBlockStructure.flat,extend_below _ _ hj,hv,↓reduceDIte,
    extend_below _ _ hi,CounterTransposeCertificates.rows,decode,Network.Grid.row,Network.Grid.col,Fin.cast]

theorem columns_flatten (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) :
    WeightedPairSum.build r s (rowLeaf s r (fun j i => f i j))=
      counter (r+s) (CounterTransposeCertificates.columns r s f) := by
  rw [rows_flatten]
  have cast_counter (a b : Nat) (h : a=b) (F : Family a) :
      counter a F=counter b (fun i => F (Fin.cast (congrArg (fun k => 2^k) h.symm) i)) := by
    cases h
    rfl
  rw [cast_counter (s+r) (r+s) (Nat.add_comm s r)]
  rfl

end MlkPsim.LK.CounterMatrixStructure
