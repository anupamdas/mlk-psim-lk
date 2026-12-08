import MlkPsim.TensorExpansionBounds

/-! The outer rotation, viewed as a degree-one graph on the original ports.
Its cut counters have literal identifications with the original formulas. -/
namespace MlkPsim.LK.ReplacementPortGraph
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network
open BoundaryCountingCertificates (encode decode cut)

def move (r s : Nat) (g : RotationGraph (2^r) (2^s)) (i : Fin (2^(r+s))) : Fin (2^(r+s)) :=
  encode r s (g.rotate (decode r s i))
theorem move_move (r s : Nat) (g : RotationGraph (2^r) (2^s)) (i) : move r s g (move r s g i)=i := by
  simp only [move,BoundaryCountingCertificates.decode_encode,g.involutive,BoundaryCountingCertificates.encode_decode]
def graph (r s : Nat) (g : RotationGraph (2^r) (2^s)) : RotationGraph (2^(r+s)) (2^0) where
  rotate p := (move r s g p.1,p.2)
  involutive p := by simp only [move_move]
theorem neighbor (r s : Nat) (g : RotationGraph (2^r) (2^s)) (i : Fin (2^(r+s))) (a : Fin (2^0)) :
    (graph r s g).neighbor i a=move r s g i := rfl
def outer (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+s)) : Family (r+s) :=
  fun i => .conj (S i) (.neg (S (move r s g i)))
theorem decode_zero (R : Nat) (i : Fin (2^(R+0))) : (decode R 0 i).1=i := by
  apply Fin.ext; simp [decode,Grid.row]
theorem outer_counter (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+s)) :
    counter ((r+s)+0) (cut (r+s) 0 (graph r s g) S)=counter (r+s) (outer r s g S) := by
  simp only [Nat.add_zero]
  congr 1
  funext i
  simp only [cut,show ∀p, ((graph r s g).rotate p).1=move r s g p.1 from fun _ => rfl,decode_zero,outer]
theorem lifted_counter (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) :
    counter ((r+s)+0) (cut (r+s) 0 (graph r s g) (ColumnRoundingCertificates.lift r s H))=
      counter (r+s) (cut r s g H) := by
  rw [outer_counter]
  congr 1
  funext i
  simp only [outer,ColumnRoundingCertificates.lift,move,BoundaryCountingCertificates.decode_encode,cut]

def right (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+s)) :=
  BoundaryRoundingLayout.four (1+2*(r+s)) (counter (r+s) (outer r s g S))
    (counter (r+s) (ColumnRoundingCertificates.discrepancy r s H S))
    (counter (r+s) (ColumnRoundingCertificates.discrepancy r s H S))
    (BoundaryRoundingLayout.zero (r+s) 0)
def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+s)) :=
  BalancedCountingCertificates.pairLe (1+2*(r+s+2)) (counter (r+s) (cut r s g H)) (right r s g H S)
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+s)) :
    Proof [] [formula r s g H S] :=
  DAG.castProof rfl (by
    unfold BoundaryPerturbationCertificates.formula BoundaryPerturbationCertificates.conclusion
    rw [lifted_counter,outer_counter]
    rfl)
    (BoundaryPerturbationCertificates.prove (r+s) 0 (graph r s g) (ColumnRoundingCertificates.lift r s H) S)

theorem formula_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+s)) (v) :
    (formula r s g H S).beval v=true ↔
      g.boundary (fun i => (H i).beval v)≤Network.Counting.count (fun i => (outer r s g S i).beval v)+
        2*Network.Counting.count (fun i => (ColumnRoundingCertificates.discrepancy r s H S i).beval v) := by
  have he : formula r s g H S=BoundaryPerturbationCertificates.conclusion (r+s) 0
      (counter (r+s) (cut r s g H)) (counter (r+s) (outer r s g S))
      (counter (r+s) (ColumnRoundingCertificates.discrepancy r s H S)) (counter_width _ _) := rfl
  rw [he]
  have hh := BoundaryPerturbationCertificates.conclusion_eval (r+s) 0
    (counter (r+s) (cut r s g H)) (counter (r+s) (outer r s g S))
    (counter (r+s) (ColumnRoundingCertificates.discrepancy r s H S))
    (by simpa only [Nat.add_zero] using counter_width (r+s) (cut r s g H))
    (by simpa only [Nat.add_zero] using counter_width (r+s) (outer r s g S)) (counter_width _ _) v
  simpa only [BoundaryCountingCertificates.counter_value,FiniteCounting.counter_value,BoundaryCountingCertificates.cut_count,Nat.pow_zero,Nat.mul_one] using hh
end MlkPsim.LK.ReplacementPortGraph
