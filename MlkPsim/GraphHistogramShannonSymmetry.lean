import MlkPsim.GraphHistogramPacking
import MlkPsim.PackedEqualityCertificates

/-! Closed proofs of the actual symmetry checks required by the Poincare
assembler. The original edge-bin certificate is used once. -/
namespace MlkPsim.LK.GraphHistogramShannonSymmetry
open CarrySave WordArithmetic BalancedCarrySave HistogramPoincareCertificates
open Expander

def formula (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i j : Fin (2^w)) : Formula :=
  PoincarePremiseAssembly.checkFormula (2^w) ((1+2*(r+s))+1) (2^s) a (GraphHistogramPacking.input r s w g f) (.symmetry i j)

def rule (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i j : Fin (2^w)) :
    Proof [PermutationCounting.formula (r+s) (EdgeHistogramCertificates.bin r s w g f i.val j.val)
      (EdgeHistogramCertificates.bin r s w g f j.val i.val)] [formula r s w a g f i j] :=
  DAG.castProof
    (by simp only [PackedEqualityCertificates.source,HistogramPairPacking.words,GraphHistogramPacking.edge_pair]; rfl)
    rfl
    (PackedEqualityCertificates.rule ((1+2*(r+s))+1) (blocks (2^w))
      (2^w+i.val*2^w+j.val) (2^w+j.val*2^w+i.val)
      (HistogramPairPacking.words (1+2*(r+s)) (GraphHistogramPacking.pairs r s w g f))
      (HistogramSummaryPacking.bin_index_lt _ i j) (HistogramSummaryPacking.bin_index_lt _ j i)
      (fun k _ => HistogramPairPacking.words_length _ _ k))

def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i j : Fin (2^w)) :
    Proof [] [formula r s w a g f i j] :=
  (rule r s w a g f i j).applyClosed (EdgeHistogramCertificates.symmetry r s w g f i.val j.val)

theorem words_bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀i, Bounded (f i) K) (k : Nat) :
    Bounded (HistogramPairPacking.words (1+2*(r+s)) (GraphHistogramPacking.pairs r s w g f) k)
      (GraphHistogramPacking.inputBound r s w K) := by
  have H := HistogramPairPacking.words_bounded (1+2*(r+s)) ((2^(r+s))^10*((20*w+3)*K))
    (GraphHistogramPacking.pairs r s w g f) k
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK))
    (GraphHistogramPacking.pairs_bounded r s w K g f hK hf k)
  have h26 : 26^((1+2*(r+s))+1)≤2^10*(2^(r+s))^10 := by
    simpa only [show (1+2*(r+s))+1=2*(r+s)+2 by omega] using GlobalConservationBounds.pow26_affine (r+s) 2 2
  apply bounded_mono _ _ H
  have h := Nat.mul_le_mul_right ((2^(r+s))^10*((20*w+3)*K)) h26
  simpa only [GraphHistogramPacking.inputBound,show (20:Nat)=10+10 from rfl,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem rule_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i j : Fin (2^w))
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    (rule r s w a g f i j).symbols≤
      (2^(30+6*blocks (2^w))*(20*w+3))*(2^(r+s))^(6*blocks (2^w)+20)*K := by
  have H := PackedEqualityCertificates.rule_symbols ((1+2*(r+s))+1) (blocks (2^w))
    (2^w+i.val*2^w+j.val) (2^w+j.val*2^w+i.val) (GraphHistogramPacking.inputBound r s w K)
    (HistogramPairPacking.words (1+2*(r+s)) (GraphHistogramPacking.pairs r s w g f))
    (HistogramSummaryPacking.bin_index_lt _ i j) (HistogramSummaryPacking.bin_index_lt _ j i)
    (fun k _ => HistogramPairPacking.words_length _ _ k)
    (GraphHistogramPacking.inputBound_pos r s w K hK) (words_bounded r s w K g f hK hf)
  have H' := Nat.le_trans H (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : (2^14:Nat)≤2^20)))
  have he := GraphHistogramPacking.summary_budget_polynomial (blocks (2^w)) 0 (r+s) (20*w+3) K
  simp only [Nat.mul_zero,Nat.zero_add] at he
  unfold GraphHistogramPacking.inputBound at H'
  rw [he] at H'
  simp only [rule,DAG.castProof_symbols]
  simpa only [Nat.mul_assoc] using H'

def coefficient (w : Nat) : Nat :=
  2^170*PortPairCounting.budgetConstant*(10*w+1)+3*(2^(30+6*blocks (2^w))*(20*w+3))

theorem prove_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i j : Fin (2^w))
    (hK : 1≤K) (hf : ∀v, Bounded (f v) K) :
    (prove r s w a g f i j).symbols≤coefficient w*(2^(r+s))^(106+6*blocks (2^w))*K := by
  have hs := EdgeHistogramCertificates.symmetry_symbols r s w g f i.val j.val K hK hf
  have hr := rule_symbols r s w a K g f i j hK hf
  have raise (C d : Nat) (hd : d≤106+6*blocks (2^w)) :
      C*(2^(r+s))^d*K≤C*(2^(r+s))^(106+6*blocks (2^w))*K :=
    Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd))
  have hs' := Nat.le_trans hs (raise _ _ (by omega))
  have hr' := Nat.le_trans hr (raise _ _ (by omega))
  have he := (rule r s w a g f i j).endSize_le_symbols
  have hc := Proof.applyClosed_symbols (rule r s w a g f i j) (EdgeHistogramCertificates.symmetry r s w g f i.val j.val)
  change (prove r s w a g f i j).symbols=_ at hc
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at he
  have H : (prove r s w a g f i j).symbols≤
      (EdgeHistogramCertificates.symmetry r s w g f i.val j.val).symbols+3*(rule r s w a g f i j).symbols := by omega
  have hsum := Nat.add_le_add hs' (Nat.mul_le_mul_left 3 hr')
  exact Nat.le_trans H (by simpa only [coefficient,Nat.add_mul,Nat.mul_assoc] using hsum)

end MlkPsim.LK.GraphHistogramShannonSymmetry
