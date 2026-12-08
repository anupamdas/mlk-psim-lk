import MlkPsim.BoundaryRoundingCertificates
import MlkPsim.LazyTensorBoundaryCertificates

/-! Closed column-rounding certificates, including the actual balanced-counter
majority formula. No rounding inequality or majority property is assumed. -/
namespace MlkPsim.LK.ColumnRoundingCertificates
open CarrySave BalancedCarrySave PermutationCounting Expander Network RotationGraph
open BoundaryCountingCertificates (encode decode)
open DyadicTensorGraph

local notation "roundingCost" => 2^192*(BalancedCountingCertificates.leafBudget+1)*(BoundaryRoundingCertificates.leafCoefficient+LocalBoundaryRounding.leafBudget+1)

def loops (u : Nat) : RotationGraph (2^u) (2^0) where
  rotate p := p
  involutive _ := rfl

def coordinate (r u s : Nat) (g : RotationGraph (2^r) (2^s)) := graph r u s 0 g (loops u)
def lift (r u : Nat) (H : Family r) : Family (r+u) := fun i => H (decode r u i).1

theorem coordinate_boundary (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u)) (z : Nat → Bool) :
    (coordinate r u s g).boundary (fun i => (S i).beval z)=
      Counting.count (fun i => (LazyTensorBoundaryCertificates.column r u s g S i).beval z) := by
  rw [LazyTensorBoundaryCertificates.column_count]
  change Counting.sum (fun i => Counting.sum (fun a => Counting.bit ((S i).beval z &&
    !(S ((coordinate r u s g).neighbor i a)).beval z)))=_
  rw [sum_encode r u]
  apply Counting.sum_congr
  intro v
  apply Counting.sum_congr
  intro w
  rw [sum_encode s 0]
  simp only [coordinate,DyadicTensorGraph.neighbor_encode]
  simp only [loops,neighbor,Counting.sum,Fin.val_zero,Fin.val_succ,Nat.add_zero]

theorem lift_boundary (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (z : Nat → Bool) :
    (coordinate r u s g).boundary (fun i => (lift r u H i).beval z)=2^u*g.boundary (fun i => (H i).beval z) := by
  rw [coordinate_boundary,LazyTensorBoundaryCertificates.column_count]
  simp only [lift,BoundaryCountingCertificates.decode_encode,Counting.sum_const,sum_mul_left]
  rfl

def discrepancy (r u : Nat) (H : Family r) (S : Family (r+u)) : Family (r+u) :=
  BoundaryRoundingCertificates.mismatch (r+u) (lift r u H) S

def formula (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :=
  BoundaryRoundingCertificates.formula (r+u) s (coordinate r u s g) (lift r u H) S

def prove (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) :
    Proof [] [formula r u s g H S] :=
  BoundaryRoundingCertificates.prove (r+u) s (coordinate r u s g) (lift r u H) S

theorem formula_eval (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u)) (z : Nat → Bool) :
    (formula r u s g H S).beval z=true ↔
      2^u*g.boundary (fun i => (H i).beval z)≤
        Counting.count (fun i => (LazyTensorBoundaryCertificates.column r u s g S i).beval z)+
        2*2^s*Counting.count (fun i => (discrepancy r u H S i).beval z) := by
  rw [formula,BoundaryRoundingCertificates.formula_eval,lift_boundary,coordinate_boundary]
  rfl

theorem prove_symbols (r u s K : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u))
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hS : ∀i, (S i).size≤K) :
    (prove r u s g H S).symbols≤roundingCost*(2^(r+u+s))^49*K :=
  BoundaryRoundingCertificates.prove_symbols (r+u) s K _ _ S hK (fun _ => hH _) hS

def row (r u : Nat) (S : Family (r+u)) (v : Fin (2^r)) : Family u := fun w => S (encode r u (v,w))
def majority (r u : Nat) (S : Family (r+u)) : Family r := fun v =>
  BalancedThresholds.pairThreshold (1+2*u) (2^u/2+1) (counter u (row r u S v))

theorem majority_eval (r u : Nat) (S : Family (r+u)) (v : Fin (2^r)) (z : Nat → Bool) :
    (majority r u S v).beval z=RotationGraph.majority (fun p => (S (encode r u p)).beval z) v := by
  apply Bool.eq_iff_iff.mpr
  rw [majority,FiniteCounting.threshold_eval]
  simp only [RotationGraph.majority,portCloud,decide_eq_true_eq,row]
  change _ ↔ 2 * Counting.count (fun i => (S (encode r u (v,i))).beval z) > 2^u
  omega

theorem discrepancy_eval (r u : Nat) (H : Family r) (S : Family (r+u)) (v : Fin (2^r)) (w : Fin (2^u)) (z : Nat → Bool) :
    (discrepancy r u H S (encode r u (v,w))).beval z=
      if (H v).beval z then !(S (encode r u (v,w))).beval z else (S (encode r u (v,w))).beval z := by
  simp only [discrepancy,BoundaryRoundingCertificates.mismatch,lift,BoundaryCountingCertificates.decode_encode,
    LocalBoundaryRounding.mismatch,Formula.beval]
  cases (H v).beval z <;> cases (S (encode r u (v,w))).beval z <;> rfl

def majorityProof (r u s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u)) :
    Proof [] [formula r u s g (majority r u S) S] := prove r u s g (majority r u S) S

theorem majority_size (r u K : Nat) (S : Family (r+u)) (hK : 1≤K) (hS : ∀i, (S i).size≤K) (v) :
    (majority r u S v).size≤2^16*(2^u)^21*K :=
  FiniteCounting.threshold_size_polynomial u _ _ K hK (fun _ => hS _)

theorem majorityProof_symbols (r u s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (majorityProof r u s g S).symbols≤(2^16*roundingCost)*(2^(r+u+s))^70*K := by
  have hC : 1≤2^16*(2^u)^21 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
  have hKK : K≤2^16*(2^u)^21*K := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K hC
  have h := prove_symbols r u s (2^16*(2^u)^21*K) g (majority r u S) S (by omega)
    (majority_size r u K S hK hS) (fun i => Nat.le_trans (hS i) hKK)
  have hm := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (show u≤r+u+s by omega)) 21
  have factor (C N M K : Nat) : C*N^49*(2^16*M*K)=(2^16*C)*(N^49*M)*K := by ac_rfl
  rw [factor] at h
  have hh := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^16*roundingCost)
    (Nat.mul_le_mul_left ((2^(r+u+s))^49) hm))
  rw [←Nat.pow_add] at hh
  exact Nat.le_trans h hh

end MlkPsim.LK.ColumnRoundingCertificates
