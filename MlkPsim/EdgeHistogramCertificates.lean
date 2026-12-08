import MlkPsim.PortPairCounting
import MlkPsim.HistogramPartition

/-! Symmetry of actual edge-value histogram bins, as bounded ordinary-LK
proofs. Labels are exact when their displayed range hypotheses hold. -/
namespace MlkPsim.LK.EdgeHistogramCertificates
open CarrySave BalancedCarrySave PermutationCounting
open Expander Network

def bin (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a b : Nat) : Family (r+s) :=
  PortPairCounting.cut r s g (fun i => HistogramPartition.label w a (f i))
    (fun i => HistogramPartition.label w b (f i))

theorem bin_count (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a b : Nat) (ha : a<2^w) (hb : b<2^w)
    (hf : ∀i, (f i).length≤w) (v : Nat → Bool) :
    Counting.count (fun i => (bin r s w g f a b i).beval v)=
      Counting.count (fun i => decide
        (value v (f (BoundaryCountingCertificates.decode r s i).1)=a ∧
         value v (f (g.rotate (BoundaryCountingCertificates.decode r s i)).1)=b)) := by
  apply Counting.sum_congr
  intro i
  have he : (bin r s w g f a b i).beval v=decide
      (value v (f (BoundaryCountingCertificates.decode r s i).1)=a ∧
       value v (f (g.rotate (BoundaryCountingCertificates.decode r s i)).1)=b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bin,PortPairCounting.cut,Formula.beval,Bool.and_eq_true,decide_eq_true_eq,
      HistogramPartition.label_eval _ _ _ v (hf _) ha,
      HistogramPartition.label_eval _ _ _ v (hf _) hb]
  exact congrArg Counting.bit he

def symmetry (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a b : Nat) :
    Proof [] [PermutationCounting.formula (r+s) (bin r s w g f a b) (bin r s w g f b a)] :=
  PortPairCounting.prove r s g (fun i => HistogramPartition.label w a (f i))
    (fun i => HistogramPartition.label w b (f i))

theorem symmetry_symbols (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a b K : Nat) (hK : 1≤K) (hf : ∀i, Bounded (f i) K) :
    (symmetry r s w g f a b).symbols≤
      (2^170*PortPairCounting.budgetConstant*(10*w+1))*(2^(r+s))^86*K := by
  have h := PortPairCounting.prove_symbols r s g _ _ ((10*w+1)*K)
    (Nat.mul_pos (by omega) hK)
    (fun i => HistogramPartition.label_size w a K (f i) hK (hf i))
    (fun i => HistogramPartition.label_size w b K (f i) hK (hf i))
  simpa only [symmetry,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

end MlkPsim.LK.EdgeHistogramCertificates
