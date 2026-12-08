import MlkPsim.WalkReversalCertificates
import MlkPsim.CountPartitionCertificates
import MlkPsim.CounterSumTransport

/-! Actual closed LK certificates for the even-walk boundary/norm identity.
Counters enumerate pairs of half-walks. Their exact meanings, including the
boundary of the original power graph, are checked below. -/
namespace MlkPsim.LK.EvenWalkCertificates
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates
open Expander Network WalkReversalCertificates

def starts (r q : Nat) (S : Family r) : Family ((r+q)+q) :=
  fun i => S (decode r q (decode (r+q) q i).1).1

def ends (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S : Family r) : Family ((r+q)+q) :=
  fun i => S (g.neighbor (g.neighbor (decode r q (decode (r+q) q i).1).1
    (decode r q (decode (r+q) q i).1).2) (decode (r+q) q i).2)

def boundary (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S : Family r) : Family ((r+q)+q) :=
  CountPartitionCertificates.outside (starts r q S) (ends r q g S)

def formula (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S : Family r) : Formula :=
  BalancedSumCertificates.sumEq (1+2*((r+q)+q))
    (counter ((r+q)+q) (boundary r q g S)) (counter ((r+q)+q) (products r q g S S))
    (counter ((r+q)+q) (starts r q S)) (counter ((r+q)+q) (CountPartitionCertificates.zero ((r+q)+q)))

/-- No hypotheses on a cut, expansion, or a numeric summary are supplied. -/
def prove (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S : Family r) :
    Proof [] [formula r q g S] :=
  (CounterSumTransport.countRule ((r+q)+q) (boundary r q g S) (internal r q g S S)
    (starts r q S) (CountPartitionCertificates.zero ((r+q)+q)) (products r q g S S)).applyClosedTwo
    (CountPartitionCertificates.prove ((r+q)+q) (starts r q S) (ends r q g S))
    (WalkReversalCertificates.prove r q g S S)

theorem starts_value (r q : Nat) (S : Family r) (b : Nat → Bool) :
    pairValue b (counter ((r+q)+q) (starts r q S))=
      (2^q)*(2^q)*Counting.count (fun v => (S v).beval b) := by
  rw [FiniteCounting.counter_value]
  unfold Counting.count starts
  rw [sum_decode (r+q) q (fun j _ => Counting.bit ((S (decode r q j).1).beval b))]
  simp only [Counting.sum_const]
  rw [sum_decode r q (fun v _ => 2^q*Counting.bit ((S v).beval b))]
  simp only [Counting.sum_const,RotationGraph.sum_mul_left,Nat.mul_assoc]

theorem zero_value (R : Nat) (b : Nat → Bool) :
    pairValue b (counter R (CountPartitionCertificates.zero R))=0 := by
  rw [FiniteCounting.counter_value]
  simp [CountPartitionCertificates.zero,Counting.count,Formula.beval,Counting.bit,Counting.sum_zero]

theorem boundary_eq_internal (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S : Family r) :
    boundary r q g S=internal r q g S (complement r S) := rfl

theorem power_boundary_dot {n d : Nat} (g : RotationGraph n d) (t : Nat) (S : Fin n → Bool) :
    (g.power t).boundary S=RotationGraph.dot (fun v => Counting.bit (S v))
      (g.iterateStep t (fun v => Counting.bit (!(S v)))) := by
  have he := funext (RotationGraph.step_power g t (fun v => Counting.bit (!(S v))))
  rw [←he]
  simp only [RotationGraph.boundary,RotationGraph.portSum,RotationGraph.dot,RotationGraph.step,
    RotationGraph.bit_and,RotationGraph.sum_mul_left]

/-- Exact interpretation as the cut of g^(2t), not of an assumed graph. -/
theorem halfWalk_boundary_value (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (b : Nat → Bool) :
    pairValue b (counter ((r+s*t)+s*t) (boundary r (s*t) (WalkMassCertificates.dyadicPower s t g) S))=
      (g.power (2*t)).boundary (fun v => (S v).beval b) := by
  rw [boundary_eq_internal,internal_value,power_boundary_dot]
  apply Counting.sum_congr
  intro v
  congr 1
  rw [dyadic_step]
  have he := funext (dyadic_step r s t g (fun v => Counting.bit (((complement r S) v).beval b)))
  rw [he,show 2*t=t+t by omega,RotationGraph.iterateStep_add]
  rfl

def halfWalkFormula (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  formula r (s*t) (WalkMassCertificates.dyadicPower s t g) S

def halfWalkProve (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [halfWalkFormula r s t g S] :=
  prove r (s*t) (WalkMassCertificates.dyadicPower s t g) S

theorem halfWalkFormula_eval (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (b : Nat → Bool) : (halfWalkFormula r s t g S).beval b=true ↔
      (g.power (2*t)).boundary (fun v => (S v).beval b)+
        RotationGraph.dot (g.iterateStep t (fun v => Counting.bit ((S v).beval b)))
          (g.iterateStep t (fun v => Counting.bit ((S v).beval b)))=
            (2^s)^(2*t)*Counting.count (fun v => (S v).beval b) := by
  rw [halfWalkFormula,formula,BalancedSumCertificates.sumEq_eval _ _ _ _ _ b
    (counter_width _ _) (counter_width _ _) (counter_width _ _) (counter_width _ _),
    halfWalk_boundary_value,halfWalk_products_value,starts_value,zero_value,Nat.add_zero]
  have he : 2^(s*t)*2^(s*t)=(2^s)^(2*t) := by
    rw [←Nat.pow_add,←Nat.pow_mul]
    congr 1
    simp only [Nat.mul_assoc,Nat.mul_comm s 2,Nat.two_mul,Nat.mul_add]
  rw [he]

def budgetConstant : Nat := CountPartitionCertificates.leafBudget+CountingSplit.splitLeafBudget+1

theorem products_size (r q K : Nat) (g : RotationGraph (2^r) (2^q)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (i : Fin (2^((r+q)+q))) :
    (products r q g S S i).size≤4*K := by
  have h := internal_size r q K g S S hK hS hS ((permutation r q g).toFun i)
  have he := congrFun (internal_permuted r q g S S) i
  rw [he] at h
  omega

/-- Additive composition of a balanced partition and finite permutation.
The bound includes every symbol in the final tree. -/
theorem prove_symbols (r q K : Nat) (g : RotationGraph (2^r) (2^q)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r q g S).symbols≤2^170*budgetConstant*(2^((r+q)+q))^86*K := by
  let R := (r+q)+q
  have hl := CountPartitionCertificates.prove_symbols R K (starts r q S) (ends r q g S) hK
    (fun _ => hS _) (fun _ => hS _)
  have hp := WalkReversalCertificates.prove_symbols r q K g S S hK hS hS
  have hc := CounterSumTransport.countRule_symbols R (4*K) (boundary r q g S) (internal r q g S S)
    (starts r q S) (CountPartitionCertificates.zero R) (products r q g S S) (by omega)
    (CountPartitionCertificates.outside_size R K _ _ hK (fun _ => hS _) (fun _ => hS _))
    (fun i => by have := internal_size r q K g S S hK hS hS i; omega)
    (fun i => by have := hS (decode r q (decode (r+q) q i).1).1; exact Nat.le_trans this (by omega))
    (fun _ => by change 1≤4*K; omega) (products_size r q K g S hK hS)
  have ht := applyClosedTwo_symbols_le
    (CounterSumTransport.countRule R (boundary r q g S) (internal r q g S S)
      (starts r q S) (CountPartitionCertificates.zero R) (products r q g S S))
    (CountPartitionCertificates.prove R (starts r q S) (ends r q g S))
    (WalkReversalCertificates.prove r q g S S)
  have hBC : 1≤budgetConstant := by unfold budgetConstant; omega
  have h1 : (CountPartitionCertificates.leafBudget+1)*(2^R)^85≤budgetConstant*(2^R)^86 :=
    Nat.mul_le_mul (by unfold budgetConstant; omega)
      (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide))
  have h2 : CountingSplit.splitLeafBudget+1≤budgetConstant := by unfold budgetConstant; omega
  have h3 : (2^R)^84≤budgetConstant*(2^R)^86 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hBC
      (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 84≤86))
  have hl' := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^156) h1)
  have hp' := Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((2^R)^86) (Nat.mul_le_mul_left (2^164) h2))
  have hc' := Nat.mul_le_mul_right (4*K) (Nat.mul_le_mul_left (2^148) h3)
  have hcoef := Nat.mul_le_mul_right (budgetConstant*(2^R)^86*K)
    (by decide : 2^156+2^164+6*(4*2^148)≤2^170)
  change (prove r q g S).symbols≤_ at ht
  change (WalkReversalCertificates.prove r q g S S).symbols≤2^164*(CountingSplit.splitLeafBudget+1)*(2^R)^86*K at hp
  change (prove r q g S).symbols≤2^170*budgetConstant*(2^R)^86*K
  simp only [Nat.mul_assoc,Nat.add_mul,Nat.mul_left_comm (4:Nat)] at hl hp hc hl' hp' hc' hcoef ⊢
  omega

/-- Fixed-degree, fixed-horizon polynomial in the number of vertices. -/
theorem halfWalkProve_symbols_horizon (r s T t K : Nat) (ht : t≤T)
    (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (halfWalkProve r s t g S).symbols≤
      (2^170*budgetConstant*(2^(2*s*T))^86)*(2^r)^86*K := by
  have h := prove_symbols r (s*t) K (WalkMassCertificates.dyadicPower s t g) S hK hS
  have hs := Nat.mul_le_mul_left s ht
  have hn : (r+s*t)+s*t≤r+2*s*T := by
    have he : 2*s*T=s*T+s*T := by rw [Nat.mul_assoc,Nat.two_mul]
    omega
  have hp := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hn) 86
  have hh := Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ hp))
  rw [Nat.pow_add,Nat.mul_pow] at hh
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

end MlkPsim.LK.EvenWalkCertificates
