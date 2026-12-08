import MlkPsim.InitialVarianceCertificates
import MlkPsim.WalkMomentCertificates

/-! Full ordinary-tree bounds and the exact time-zero lazy-walk instance. -/
namespace MlkPsim.LK.InitialVarianceCertificates
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting Expander
open HistogramPoincareCertificates InitialVarianceSyntax

def binBudget (r w K : Nat) (hw : 2≤w) := 2+InitialHistogramBins.coefficient w hw*(2^r)^85*K

theorem checkProof_symbols (r s w K : Nat) (hw : 2≤w) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (k : Nat) (hk : k<2^w) :
    (checkProof r s w hw g S k hk).symbols≤binBudget r w K hw := by
  unfold checkProof
  split
  · simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
    unfold binBudget
    omega
  · simp only [DAG.castProof_symbols]
    exact Nat.le_trans (InitialHistogramBins.prove_symbols r w K hw ⟨k,hk⟩ _ S hK hS) (Nat.le_add_left _ _)

theorem binProof_symbols (r s w K : Nat) (hw : 2≤w) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (binProof r s w hw g S).symbols≤(2^w+1)^2*(binBudget r w K hw+2) := by
  simpa only [binProof,List.length_range] using ClosedConjunction.prove_symbols _ _ _ (binBudget r w K hw)
    (fun k hk => checkProof_symbols r s w K hw g S hK hS k (List.mem_range.mp hk))

def massBudget (r s w K : Nat) :=
  HistogramMassSummaryCertificates.coefficient w*(2^(r+s+2*w))^(HistogramMassSummaryCertificates.exponent w)*(676*K)

theorem massProof_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (massProof r s w g S).symbols≤massBudget r s w K := by
  simp only [massProof,DAG.castProof_symbols]
  exact HistogramMassSummaryCertificates.prove_symbols r s w (676*K) g (labels r w S)
    (fun v => InitialHistogramBins.word_length w (S v)) (Nat.mul_pos (by decide) hK)
    (fun v => InitialHistogramBins.word_bounded w K (S v) hK (hS v))

def pairBound (r s w K : Nat) := (2^(r+s))^10*((20*w+3)*(676*K))
theorem pairBound_pos (r s w K : Nat) (hK : 1≤K) : 1≤pairBound r s w K :=
  Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) (Nat.mul_pos (by decide) hK))

theorem pairs_bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (k : Nat) : PairBounded (pairs r s w g S k) (pairBound r s w K) := by
  unfold pairs
  split
  · have h := FiniteCounting.counter_bounded_polynomial r S K hK hS
    have hm : (2^r)^10*K≤pairBound r s w K := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r≤r+s)) 10)
      (Nat.le_trans (Nat.le_mul_of_pos_left K (by decide : 0<676)) (Nat.le_mul_of_pos_left _ (by omega)))
    exact ⟨bounded_mono _ hm h.1,bounded_mono _ hm h.2⟩
  · exact GraphHistogramPacking.pairs_bounded r s w (676*K) g (labels r w S) (Nat.mul_pos (by decide) hK)
      (fun v => InitialHistogramBins.word_bounded w K (S v) hK (hS v)) k

def ruleBudget (r s w K : Nat) := HistogramCheckBounds.proofBudget (InitialVarianceRule.count w)
  (InitialVarianceRule.height r s w)*pairBound r s w K

def budget (r s w K : Nat) (hw : 2≤w) :=
  2*massBudget r s w K+2*((2^w+1)^2*(binBudget r w K hw+2))+2+3*ruleBudget r s w K

theorem prove_symbols (r s w K : Nat) (hw : 2≤w) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s w hw g S).symbols≤budget r s w K hw := by
  let hr := Nat.lt_of_lt_of_le (by decide : 1<2^2) (Nat.pow_le_pow_right (by decide) hw)
  let rule := InitialVarianceRule.rule r s w hr (pairs r s w g S) (widths r s w g S) (extra_width r s w g S)
  have hRule : rule.symbols≤ruleBudget r s w K := InitialVarianceRule.rule_symbols r s w (pairBound r s w K) hr _
    (widths r s w g S) (extra_width r s w g S) (pairBound_pos r s w K hK) (pairs_bounded r s w K g S hK hS)
  have hm := massProof_symbols r s w K g S hK hS
  have hb := binProof_symbols r s w K hw g S hK hS
  have hem := (massProof r s w g S).endSize_le_symbols
  have heb := (binProof r s w hw g S).endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at hem heb
  have hs : (sourceProof r s w hw g S).symbols≤2*(massProof r s w g S).symbols+2*(binProof r s w hw g S).symbols+2 := by
    simp only [sourceProof,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
    omega
  have h := SumEqualityWidth.applyClosed_symbols_le rule (sourceProof r s w hw g S)
  change (prove r s w hw g S).symbols≤_ at h
  unfold budget
  omega

def lazyFormula (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  formula r s (WalkLabelWords.commonWidth (s+1) T) g S
def lazyProve (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [lazyFormula r s T g S] :=
  prove r s (WalkLabelWords.commonWidth (s+1) T) (by unfold WalkLabelWords.commonWidth; omega) g S

theorem lazyFormula_eval (r s T : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    (lazyFormula r s T g S).beval b=true ↔
      value b (WalkMomentCertificates.word r s T 0 1 g S)=
        Network.Counting.count (fun v => (S v).beval b)*(2^r-Network.Counting.count (fun v => (S v).beval b)) := by
  rw [lazyFormula,formula_eval]
  rfl

theorem lazyProve_symbols (r s T K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (lazyProve r s T g S).symbols≤budget r s (WalkLabelWords.commonWidth (s+1) T) K (by unfold WalkLabelWords.commonWidth; omega) :=
  prove_symbols _ _ _ K _ g S hK hS

end MlkPsim.LK.InitialVarianceCertificates
