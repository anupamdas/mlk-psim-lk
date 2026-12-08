import MlkPsim.LocalBoundaryRounding
import MlkPsim.DyadicTensorGraph

/-! Closed LK boundary perturbation for arbitrary formula-valued cuts.
The literal four-slot local counters and the two balanced forests are retained. -/
namespace MlkPsim.LK.BoundaryRoundingCertificates
open CarrySave BalancedCarrySave BalancedCountingCertificates PermutationCounting Expander Network RotationGraph
open BoundaryCountingCertificates (decode)
attribute [local irreducible] BalancedCountingCertificates.leafBudget

def port (r s i : Nat) : Fin (2^r) × Fin (2^s) := decode r s ⟨i%2^(r+s),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
def left (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (i : Nat) : WeightedPairSum.Leaf 2 :=
  ⟨counter 2 (LocalBoundaryRounding.left (H (port r s i).1) (H (g.rotate (port r s i)).1)),counter_width _ _⟩
def right (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) (i : Nat) : WeightedPairSum.Leaf 2 :=
  ⟨counter 2 (LocalBoundaryRounding.right (H (port r s i).1) (H (g.rotate (port r s i)).1)
    (U (port r s i).1) (U (g.rotate (port r s i)).1)),counter_width _ _⟩
def mismatch (r : Nat) (H U : Family r) : Family r := fun v => LocalBoundaryRounding.mismatch (H v) (U v)

def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) :=
  WeightedMonotonicity.comparison 2 (r+s) (left r s g H) (right r s g H U)
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) : Proof [] [formula r s g H U] :=
  WeightedMonotonicity.proveUnder 2 (r+s) (left r s g H) (right r s g H U)
    (fun i _ => LocalBoundaryRounding.prove (H (port r s i).1) (H (g.rotate (port r s i)).1)
      (U (port r s i).1) (U (g.rotate (port r s i)).1))

theorem sum_ports (r s : Nat) (f : Fin (2^r) × Fin (2^s) → Nat) :
    sumRange (2^(r+s)) (fun i => f (port r s i))=portSum f := by
  rw [FiniteCounting.sumRange_eq_sum]
  have he (i : Fin (2^(r+s))) : port r s i.val=decode r s i := by
    unfold port
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  simp only [he]
  simpa only [Prod.eta] using DyadicTensorGraph.sum_decode r s (fun v a => f (v,a))

theorem left_value (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (v : Nat → Bool) :
    pairValue v (WeightedPairSum.build 2 (r+s) (left r s g H))=g.boundary (fun u => (H u).beval v) := by
  rw [WeightedPairSum.conservation]
  simp only [left,LocalBoundaryRounding.left_value]
  exact sum_ports r s (fun p => Counting.bit ((H p.1).beval v && !(H (g.rotate p).1).beval v))

theorem right_value (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) (v : Nat → Bool) :
    pairValue v (WeightedPairSum.build 2 (r+s) (right r s g H U))=
      g.boundary (fun u => (U u).beval v)+2*2^s*Counting.count (fun u => (mismatch r H U u).beval v) := by
  rw [WeightedPairSum.conservation]
  simp only [right,LocalBoundaryRounding.right_value]
  rw [sum_ports r s (fun p => Counting.bit ((U p.1).beval v && !(U (g.rotate p).1).beval v)+
    Counting.bit ((LocalBoundaryRounding.mismatch (H p.1) (U p.1)).beval v)+Counting.bit ((LocalBoundaryRounding.mismatch (H (g.rotate p).1) (U (g.rotate p).1)).beval v))]
  have hr := portSum_perm g.rotate g.rotate g.involutive g.involutive
    (fun p => Counting.bit ((mismatch r H U p.1).beval v))
  have hs := source_ports (d:=2^s) (fun u => (mismatch r H U u).beval v)
  have hsum (f j : Fin (2^r) × Fin (2^s) → Nat) : portSum (fun p => f p+j p)=portSum f+portSum j := by
    simp only [portSum,Counting.sum_add]
  simp only [mismatch] at hr hs
  rw [hsum,hsum,hr,hs]
  change g.boundary (fun u => (U u).beval v)+_+_=_
  rw [Nat.mul_assoc 2 (2^s)]
  simp only [mismatch]
  omega

theorem formula_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r) (v : Nat → Bool) :
    (formula r s g H U).beval v=true ↔
      g.boundary (fun u => (H u).beval v)≤g.boundary (fun u => (U u).beval v)+
        2*2^s*Counting.count (fun u => (mismatch r H U u).beval v) := by
  rw [formula,WeightedMonotonicity.comparison,BalancedCountingCertificates.pairLe_eval _ _ _ v
    (WeightedPairSum.width _ _ _) (WeightedPairSum.width _ _ _),left_value,right_value]

def leafCoefficient := (2^2)^10*9
def coefficient := 2^192*(BalancedCountingCertificates.leafBudget+1)*(leafCoefficient+LocalBoundaryRounding.leafBudget+1)

private theorem parameter_bound (A B K : Nat) (hK : 1≤K) : A*K+K*B+0+1≤(A+B+1)*K := by
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_comm K B]
  omega

private theorem finish_bound (D B A n K x : Nat) (hK : 1≤K)
    (h : x≤2^(94+49*2)*(D+1)*n^49*(A*K+K*B+0+1)) :
    x≤(2^192*(D+1)*(A+B+1))*n^49*K := by
  have hb := parameter_bound A B K hK
  have hh := Nat.le_trans h (Nat.mul_le_mul_left (2^(94+49*2)*(D+1)*n^49) hb)
  have he : 2^(94+49*2)*(D+1)*n^49*((A+B+1)*K)=(2^192*(D+1)*(A+B+1))*n^49*K := by
    rw [show 94+49*2=192 from rfl]
    ac_rfl
  exact Nat.le_trans hh (Nat.le_of_eq he)

theorem prove_symbols_raw (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r)
    (hK : 1≤K) (hH : ∀v, (H v).size≤K) (hU : ∀v, (U v).size≤K) :
    (prove r s g H U).symbols≤2^(94+49*2)*(BalancedCountingCertificates.leafBudget+1)*(2^(r+s))^49*(leafCoefficient*K+K*LocalBoundaryRounding.leafBudget+0+1) := by
  have hl (i : Nat) : PairBounded (left r s g H i).val (leafCoefficient*K) := by
    have h := FiniteCounting.counter_bounded_polynomial 2 _ (9*K) (by omega)
      (LocalBoundaryRounding.left_size (H (port r s i).1) (H (g.rotate (port r s i)).1) K hK (hH _) (hH _))
    simpa only [left,leafCoefficient,Nat.mul_assoc] using h
  have hr (i : Nat) : PairBounded (right r s g H U i).val (leafCoefficient*K) := by
    have h := FiniteCounting.counter_bounded_polynomial 2 _ (9*K) (by omega)
      (LocalBoundaryRounding.right_size (H (port r s i).1) (H (g.rotate (port r s i)).1) (U (port r s i).1) (U (g.rotate (port r s i)).1) K hK (hH _) (hH _) (hU _) (hU _))
    simpa only [right,leafCoefficient,Nat.mul_assoc] using h
  have hp (i : Nat) := LocalBoundaryRounding.prove_symbols (H (port r s i).1) (H (g.rotate (port r s i)).1)
    (U (port r s i).1) (U (g.rotate (port r s i)).1) K hK (hH _) (hH _) (hU _) (hU _)
  have h : (prove r s g H U).symbols≤
      2^(94+49*2)*(BalancedCountingCertificates.leafBudget+1)*(2^(r+s))^49*
        (leafCoefficient*K+K*LocalBoundaryRounding.leafBudget+0+1) :=
    WeightedMonotonicity.proveUnder_symbols_polynomial 2 (r+s) (left r s g H) (right r s g H U)
    (fun i _ => LocalBoundaryRounding.prove (H (port r s i).1) (H (g.rotate (port r s i)).1)
      (U (port r s i).1) (U (g.rotate (port r s i)).1)) (leafCoefficient*K) (K*LocalBoundaryRounding.leafBudget) 0
    (Nat.mul_pos (by unfold leafCoefficient; decide) hK) (fun i _ => hl i) (fun i _ => hr i) (fun i _ => hp i) (Nat.le_refl _)
  exact h

theorem prove_symbols (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r)
    (hK : 1≤K) (hH : ∀v, (H v).size≤K) (hU : ∀v, (U v).size≤K) :
    (prove r s g H U).symbols≤(2^192*(BalancedCountingCertificates.leafBudget+1)*(leafCoefficient+LocalBoundaryRounding.leafBudget+1))*(2^(r+s))^49*K := by
  exact finish_bound BalancedCountingCertificates.leafBudget LocalBoundaryRounding.leafBudget
    leafCoefficient (2^(r+s)) K (prove r s g H U).symbols hK
    (prove_symbols_raw r s K g H U hK hH hU)

end MlkPsim.LK.BoundaryRoundingCertificates
