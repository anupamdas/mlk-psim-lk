import MlkPsim.EvenWalkBoundaryTransport
import MlkPsim.CounterSumFirstTransport

/-! The closed even-walk LK identity with the canonical power-graph cut
counter, ready for use by the graph-expansion certificate interface. -/
namespace MlkPsim.LK.CanonicalEvenWalkCertificates
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates
open Expander Network

def boundaryEquality (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [PermutationCounting.formula ((r+s*t)+s*t) (EvenWalkBoundaryTransport.canonical r s t g S)
      (EvenWalkCertificates.boundary r (s*t) (WalkMassCertificates.dyadicPower s t g) S)] :=
  DAG.castProof rfl (by simp only [EvenWalkBoundaryTransport.formula,PermutationCounting.formula,
    EvenWalkBoundaryTransport.canonical_counter,EvenWalkBoundaryTransport.exponent_eq])
    (EvenWalkBoundaryTransport.prove r s t g S)

def formula (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  BalancedSumCertificates.sumEq (1+2*((r+s*t)+s*t))
    (counter (r+s*(t+t)) (cut r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S))
    (counter ((r+s*t)+s*t) (WalkReversalCertificates.products r (s*t) (WalkMassCertificates.dyadicPower s t g) S S))
    (counter ((r+s*t)+s*t) (EvenWalkCertificates.starts r (s*t) S))
    (counter ((r+s*t)+s*t) (CountPartitionCertificates.zero ((r+s*t)+s*t)))

def prove (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s t g S] :=
  DAG.castProof rfl (by rw [EvenWalkBoundaryTransport.canonical_counter]; rfl)
    ((CounterSumFirstTransport.countRule ((r+s*t)+s*t)
      (EvenWalkCertificates.boundary r (s*t) (WalkMassCertificates.dyadicPower s t g) S)
      (WalkReversalCertificates.products r (s*t) (WalkMassCertificates.dyadicPower s t g) S S)
      (EvenWalkCertificates.starts r (s*t) S) (CountPartitionCertificates.zero ((r+s*t)+s*t))
      (EvenWalkBoundaryTransport.canonical r s t g S)).applyClosedTwo
        (EvenWalkCertificates.halfWalkProve r s t g S) (boundaryEquality r s t g S))

theorem canonical_value (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    pairValue b (counter (r+s*(t+t)) (cut r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S))=
      pairValue b (counter ((r+s*t)+s*t) (EvenWalkCertificates.boundary r (s*t) (WalkMassCertificates.dyadicPower s t g) S)) := by
  rw [←EvenWalkBoundaryTransport.canonical_counter,FiniteCounting.counter_value,FiniteCounting.counter_value]
  let p := EvenWalkBoundaryTransport.permutation r s t
  have h := Counting.sum_perm p.toFun p.invFun p.left_inv p.right_inv
    (fun i => Counting.bit ((EvenWalkBoundaryTransport.canonical r s t g S i).beval b))
  have he := EvenWalkBoundaryTransport.canonical_permuted r s t g S
  change Counting.sum (fun i => Counting.bit (((fun j => EvenWalkBoundaryTransport.canonical r s t g S (p.toFun j)) i).beval b))=_ at h
  rw [he] at h
  exact h.symm

theorem formula_eval (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    (formula r s t g S).beval b=true ↔
      (g.power (2*t)).boundary (fun v => (S v).beval b)+
        RotationGraph.dot (g.iterateStep t (fun v => Counting.bit ((S v).beval b)))
          (g.iterateStep t (fun v => Counting.bit ((S v).beval b)))=
            (2^s)^(2*t)*Counting.count (fun v => (S v).beval b) := by
  rw [←EvenWalkCertificates.halfWalkFormula_eval r s t g S b]
  unfold formula EvenWalkCertificates.halfWalkFormula EvenWalkCertificates.formula
  rw [BalancedSumCertificates.sumEq_eval _ _ _ _ _ b
    (by rw [EvenWalkBoundaryTransport.exponent_eq]; exact counter_width _ _)
    (counter_width _ _) (counter_width _ _) (counter_width _ _),
    BalancedSumCertificates.sumEq_eval _ _ _ _ _ b
    (counter_width _ _) (counter_width _ _) (counter_width _ _) (counter_width _ _),canonical_value]

theorem prove_symbols (r s t K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s t g S).symbols≤2^174*EvenWalkCertificates.budgetConstant*(2^((r+s*t)+s*t))^86*K := by
  let R := (r+s*t)+s*t
  let h := WalkMassCertificates.dyadicPower s t g
  have hraw (i) : (EvenWalkCertificates.boundary r (s*t) h S i).size≤6*K := by
    have hz := CountPartitionCertificates.outside_size R K
      (EvenWalkCertificates.starts r (s*t) S) (EvenWalkCertificates.ends r (s*t) h S) hK
      (fun _ => hS _) (fun _ => hS _) i
    exact Nat.le_trans hz (by omega)
  have hprod (i) : (WalkReversalCertificates.products r (s*t) h S S i).size≤6*K :=
    Nat.le_trans (EvenWalkCertificates.products_size r (s*t) K h S hK hS i) (by omega)
  have hcanon (i) : (EvenWalkBoundaryTransport.canonical r s t g S i).size≤6*K :=
    cut_size r (s*(t+t)) (WalkMassCertificates.dyadicPower s (t+t) g) S K hK hS _
  have hc := CounterSumFirstTransport.countRule_symbols R (6*K)
    (EvenWalkCertificates.boundary r (s*t) h S) (WalkReversalCertificates.products r (s*t) h S S)
    (EvenWalkCertificates.starts r (s*t) S) (CountPartitionCertificates.zero R)
    (EvenWalkBoundaryTransport.canonical r s t g S) (by omega) hraw hprod
    (fun i => Nat.le_trans (hS _) (by omega)) (fun _ => by change 1≤6*K; omega) hcanon
  have he := EvenWalkCertificates.prove_symbols r (s*t) K h S hK hS
  have hb := EvenWalkBoundaryTransport.prove_symbols r s t K g S hK hS
  have ht := applyClosedTwo_symbols_le
    (CounterSumFirstTransport.countRule R (EvenWalkCertificates.boundary r (s*t) h S)
      (WalkReversalCertificates.products r (s*t) h S S) (EvenWalkCertificates.starts r (s*t) S)
      (CountPartitionCertificates.zero R) (EvenWalkBoundaryTransport.canonical r s t g S))
    (EvenWalkCertificates.halfWalkProve r s t g S) (boundaryEquality r s t g S)
  have hbs : (boundaryEquality r s t g S).symbols=(EvenWalkBoundaryTransport.prove r s t g S).symbols := by
    simp only [boundaryEquality,DAG.castProof_symbols]
  rw [hbs] at ht
  have hB : 1≤EvenWalkCertificates.budgetConstant := by unfold EvenWalkCertificates.budgetConstant; omega
  have h1 : CountingSplit.splitLeafBudget+1≤EvenWalkCertificates.budgetConstant := by
    unfold EvenWalkCertificates.budgetConstant; omega
  have h2 : (2^R)^84≤EvenWalkCertificates.budgetConstant*(2^R)^86 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hB
      (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 84≤86))
  have hb' := Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((2^R)^86) (Nat.mul_le_mul_left (2^165) h1))
  have hc' := Nat.mul_le_mul_right (6*K) (Nat.mul_le_mul_left (2^148) h2)
  have hcoef := Nat.mul_le_mul_right (EvenWalkCertificates.budgetConstant*(2^R)^86*K)
    (by decide : 2^170+2^165+6*(6*2^148)≤2^174)
  change (EvenWalkCertificates.halfWalkProve r s t g S).symbols≤2^170*EvenWalkCertificates.budgetConstant*(2^R)^86*K at he
  change (EvenWalkBoundaryTransport.prove r s t g S).symbols≤2^165*(CountingSplit.splitLeafBudget+1)*(2^R)^86*K at hb
  simp only [prove,DAG.castProof_symbols]
  change _≤2^174*EvenWalkCertificates.budgetConstant*(2^R)^86*K
  have hc'' := Nat.le_trans hc hc'
  have hex : 2^148*(EvenWalkCertificates.budgetConstant*(2^R)^86)*(6*K)=
      (6*2^148)*EvenWalkCertificates.budgetConstant*(2^R)^86*K := by ac_rfl
  rw [hex] at hc''
  dsimp only [R,h] at *
  simp only [Nat.mul_assoc,Nat.add_mul] at he hb hb' hc'' hcoef ⊢
  omega

/-- Uniform in vertex count, for a fixed degree and time horizon. -/
theorem prove_symbols_horizon (r s T t K : Nat) (ht : t≤T)
    (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (prove r s t g S).symbols≤
      (2^174*EvenWalkCertificates.budgetConstant*(2^(2*s*T))^86)*(2^r)^86*K := by
  have h := prove_symbols r s t K g S hK hS
  have hs := Nat.mul_le_mul_left s ht
  have hn : (r+s*t)+s*t≤r+2*s*T := by
    have he : 2*s*T=s*T+s*T := by rw [Nat.mul_assoc,Nat.two_mul]
    omega
  have hp := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hn) 86
  have hh := Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ hp))
  rw [Nat.pow_add,Nat.mul_pow] at hh
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

end MlkPsim.LK.CanonicalEvenWalkCertificates
