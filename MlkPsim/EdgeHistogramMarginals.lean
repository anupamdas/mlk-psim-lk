import MlkPsim.EdgeHistogramCertificates
import MlkPsim.GatedHistogramPartition

/-! Port-major row marginals of the actual edge-value histogram. The local
gate is the source label and the partitioned word is the neighbor's value. -/
namespace MlkPsim.LK.EdgeHistogramMarginals
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting
open Expander Network

def source (r s w : Nat) (f : Fin (2^r) → Word) (a : Nat) : Family (r+s) :=
  fun i => HistogramPartition.label w a (f (BoundaryCountingCertificates.decode r s i).1)

def neighborWords (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (i : Nat) : Word :=
  if hi : i<2^(r+s) then f (g.rotate (BoundaryCountingCertificates.decode r s ⟨i,hi⟩)).1
  else constantWord w 0

theorem neighborWords_length (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (i : Nat) :
    (neighborWords r s w g f i).length=w := by
  unfold neighborWords
  split
  · exact hf _
  · simp

private theorem sum_cast {n m : Nat} (h : n=m) (f : Fin m → Nat) :
    Counting.sum (fun i : Fin n => f (Fin.cast h i))=Counting.sum f := by cases h; rfl

theorem source_count (r s w : Nat) (f : Fin (2^r) → Word) (a : Nat) (v : Nat → Bool) :
    Counting.count (fun i => (source r s w f a i).beval v)=
      2^s*Counting.count (fun i => (HistogramPartition.label w a (f i)).beval v) := by
  let F : Fin (2^r*2^s) → Nat := fun i => Counting.bit
    ((HistogramPartition.label w a (f (Grid.row (Nat.two_pow_pos s) i))).beval v)
  change Counting.sum (fun i => F (Fin.cast (Nat.pow_add 2 r s) i))=_
  rw [sum_cast,RotationGraph.sum_grid (Nat.two_pow_pos s)]
  simp only [F,Grid.row_pair,Counting.sum_const,Nat.mul_comm _ (2^s)]
  exact RotationGraph.sum_mul_left (2^s) _

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) : Formula :=
  GatedHistogramPartition.formula w (r+s) (extend (source r s w f a)) (neighborWords r s w g f)

def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (a : Nat) : Proof [] [formula r s w g f a] :=
  GatedHistogramPartition.prove w (r+s) _ _ (fun i _ => neighborWords_length r s w g f hf i)

/-- The left counter enumerates every actual port and every target label. -/
theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) (v : Nat → Bool) :
    (formula r s w g f a).beval v=true ↔
      pairValue v (build (w+(r+s)) (GatedHistogramPartition.histogram w
        (extend (source r s w f a)) (neighborWords r s w g f)))=
      2^s*Counting.count (fun i => (HistogramPartition.label w a (f i)).beval v) := by
  rw [formula,GatedHistogramPartition.formula_eval,FiniteCounting.sumRange_extend,source_count]

theorem prove_symbols (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) (a K : Nat) (hK : 1≤K)
    (hb : ∀i, Bounded (f i) K) :
    (prove r s w g f hf a).symbols≤
      (2^(153+85*w)*(GatedHistogramPartition.leafBound w+GatedHistogramPartition.localBudget w+1)*
        (10*w+1))*(2^(r+s))^85*K := by
  have hL : K≤(10*w+1)*K := by
    have h := Nat.mul_le_mul_right K (show 1≤10*w+1 by omega)
    simpa only [Nat.one_mul] using h
  have hM : 1≤(10*w+1)*K := Nat.le_trans hK hL
  have hs : ∀i, (source r s w f a i).size≤(10*w+1)*K :=
    fun i => HistogramPartition.label_size w a K _ hK (hb _)
  have hw (i : Nat) : Bounded (neighborWords r s w g f i) ((10*w+1)*K) := by
    unfold neighborWords
    split
    · exact WordArithmetic.bounded_mono (hb _) hL
    · exact constantWord_bounded _ _ _ hM
  have h := GatedHistogramPartition.prove_symbols w (r+s) ((10*w+1)*K)
    (extend (source r s w f a)) (neighborWords r s w g f)
    (fun i _ => neighborWords_length r s w g f hf i) hM
    (fun i _ => extend_bounded _ _ hM hs i) (fun i _ => hw i)
  simpa only [prove,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

end MlkPsim.LK.EdgeHistogramMarginals
