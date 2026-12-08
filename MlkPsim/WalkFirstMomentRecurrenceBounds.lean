import MlkPsim.WalkFirstMomentRecurrence

namespace MlkPsim.LK.WalkFirstMomentRecurrence
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander

def wordBound (r s T K : Nat) :=
  7*2^(HistogramPoincareCertificates.blocks (2^w s T)*HistogramMomentCertificates.graphWidth r s)*
    GraphHistogramPacking.inputBound r s (w s T) (WalkLabelWords.wordBound (s+1) T K)
def commonBound (r s T K : Nat) := wordBound r s T K+(2^r)^10*K+1

theorem bounded (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : ∀k, PairBounded (pairs r s T t g S k) (commonBound r s T K) := by
  have hB : 1≤commonBound r s T K := by unfold commonBound; omega
  have hl := WalkLabelWords.wordBound_pos (s+1) T K hK
  have hi (u : Nat) (hu : u≤T) := GraphHistogramPacking.input_bounded r s (w s T) (WalkLabelWords.wordBound (s+1) T K)
    g (WalkMomentCertificates.labels r s T u g S) hl (WalkLabelWords.padded_bounded (s+1) T u K hu _ S hK hS)
  have hip := GraphHistogramPacking.inputBound_pos r s (w s T) (WalkLabelWords.wordBound (s+1) T K) hl
  have hm (u : Nat) (hu : u≤T) (k : Nat) : Bounded (WalkMomentCertificates.word r s T u k g S) (commonBound r s T K) :=
    bounded_mono _ (by unfold commonBound wordBound w; omega)
      (HistogramMomentWords.word_bounded _ _ k _ _ hip (hi u hu))
  have hw (u : Nat) (hu : u≤T) (weight : Nat → Nat) :
      Bounded (WeightedMomentWords.graphWord r s (w s T) weight g (WalkMomentCertificates.labels r s T u g S)) (commonBound r s T K) :=
    bounded_mono _ (by unfold commonBound wordBound w; omega)
      (WeightedMomentWords.word_bounded _ _ _ weight _ hip (hi u hu))
  have hs (k : Nat) : Bounded (summary r s T t g S k) (commonBound r s T K) := by
    have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ 8≤k := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
    · exact constantWord_bounded _ _ _ hB
    · exact hw t (by omega) id
    · exact hw (t+1) ht id
    · exact hw t (by omega) (fun i => i^2)
    · exact hw (t+1) ht (fun i => i^2)
    · exact hm t (by omega) 1
    · exact hm (t+1) ht 1
    · exact hm t (by omega) 2
    · have h : k=(k-8)+8 := by omega
      rw [h]; change Bounded [] _; intro f hf; cases hf
  intro k
  unfold pairs
  split
  · have hc := FiniteCounting.counter_bounded_polynomial r S K hK hS
    exact ⟨bounded_mono _ (by unfold commonBound; omega) hc.1,bounded_mono _ (by unfold commonBound; omega) hc.2⟩
  · exact ⟨hs k,by intro f hf; cases hf⟩

def ruleBudget (r s T t K : Nat) := FirstMomentRecurrenceCheck.polynomialCoefficient ((s+1)*t) s*
  (2^R r s T t)^68*commonBound r s T K

theorem rule_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (rule r s T t g S).symbols≤ruleBudget r s T t K := by
  have h := FirstMomentRecurrenceCheck.rule_symbols r ((s+1)*t) s (W r s T t) (E r s T t) (E r s T (t+1)) (commonBound r s T K)
    (pairs r s T t g S) (widths r s T t g S)
    (by unfold E W R WalkFirstMomentTransport.W; omega) (by unfold E W R WalkFirstMomentTransport.W; omega)
    (by unfold commonBound; omega) (bounded r s T t K ht g S hK hS)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (FirstMomentRecurrenceCheck.proofBudget_polynomial (R r s T t) ((s+1)*t) s))

theorem bundle_symbols (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (bundle r s T t ht g S).symbols≤2*(WalkFirstMomentTransport.lazyMassProof r s T t (by omega) g S).symbols+
      2*(WalkFirstMomentTransport.lazyMassProof r s T (t+1) ht g S).symbols+1 := by
  have h0 := (WalkFirstMomentTransport.lazyMassProof r s T t (by omega) g S).endSize_le_symbols
  have h1 := (WalkFirstMomentTransport.lazyMassProof r s T (t+1) ht g S).endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h0 h1
  simp only [bundle,DAG.castProof_symbols,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
  omega

def budget (r s T t K : Nat) := 4*WalkFirstMomentTransport.horizonBudget r s (s+1) T K+1+3*ruleBudget r s T t K

theorem prove_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤budget r s T t K := by
  have h0 := WalkFirstMomentTransport.lazyMassProof_symbols r s T t K (by omega) g S hK hS
  have h1 := WalkFirstMomentTransport.lazyMassProof_symbols r s T (t+1) K ht g S hK hS
  have hb := bundle_symbols r s T t ht g S
  have hr := rule_symbols r s T t K ht g S hK hS
  have hc := SumEqualityWidth.applyClosed_symbols_le (rule r s T t g S) (bundle r s T t ht g S)
  change (prove r s T t ht g S).symbols≤_ at hc
  unfold budget; omega

end MlkPsim.LK.WalkFirstMomentRecurrence
