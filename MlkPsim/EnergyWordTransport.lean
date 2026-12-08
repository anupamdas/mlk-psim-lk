import MlkPsim.GraphEnergyCopies

/-! Exact edge-copy counter to the original binary histogram energy word. -/
namespace MlkPsim.LK.EnergyWordTransport
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open GraphEnergyCopies (total bins)

def moment (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Pair :=
  (HistogramMomentCertificates.graphWord r s w 2 g f,[])
def H (r s w : Nat) := EnergyHistogramSyntax.height r s w
def V (r s w : Nat) := 1+2*H r s w

theorem widths (r s w : Nat) : 1+2*(r+LocalEdgeEnergy.height s w)≤V r s w := by
  unfold V H EnergyHistogramSyntax.height LocalEdgeEnergy.height EnergyWeightCopies.height EnergyWeightCopies.bins EnergyWeightCopies.copies
  omega
theorem total_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : PairWidth (total r s w g f) (V r s w) :=
  CounterPaddingStructure.width_mono _ (widths r s w) (counter_width _ _)
theorem bins_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : PairWidth (bins r s w g f) (V r s w) :=
  EnergyHistogramSyntax.counter_width _ _ _ _ _
theorem moment_width (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : PairWidth (moment r s w g f) (V r s w) :=
  EnergyHistogramSyntax.word_width _ _ _ _

def histogramProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [] [pairEq (V r s w) (bins r s w g f) (moment r s w g f)] :=
  EnergyHistogramCertificates.prove r s w (GraphHistogramPacking.pairs r s w g f) (HistogramRowSyntax.graph_widths r s w g f)
def widenRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  PairEqualityWidth.rule (1+2*(r+LocalEdgeEnergy.height s w)) (V r s w) (widths r s w) (total r s w g f) (bins r s w g f)
    (counter_width _ _) (by rw [GraphEnergyCopies.bins_flatten]; simpa only [LocalEdgeEnergy.height,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using counter_width _ (CounterTripleTranspose.cols r s (EnergyWeightCopies.height w) (GraphEnergyCopies.cell r s w g f)))
def finalRule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  transRule (V r s w) (total r s w g f) (bins r s w g f) (moment r s w g f)
    (total_width _ _ _ _ _) (bins_width _ _ _ _ _) (moment_width _ _ _ _ _)
def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  pairEq (V r s w) (total r s w g f) (moment r s w g f)
def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Proof [] [formula r s w g f] :=
  (finalRule r s w g f).applyClosedTwo ((widenRule r s w g f).applyClosed (GraphEnergyCopies.transposeProof r s w g f))
    (histogramProof r s w g f)

def histogramCoefficient (s w : Nat) :=
  2^(104+6*HistogramPoincareCertificates.blocks (2^w))*(2^(2*s+5*w+4))^(70+8*HistogramPoincareCertificates.blocks (2^w))*2^(10*s)*(20*w+3)
def histogramExponent (w : Nat) := 150+16*HistogramPoincareCertificates.blocks (2^w)
theorem histogramProof_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (histogramProof r s w g f).symbols≤histogramCoefficient s w*(2^r)^(histogramExponent w)*K := by
  have h := EnergyHistogramCertificates.prove_symbols r s w ((2^(r+s))^10*((20*w+3)*K))
    (GraphHistogramPacking.pairs r s w g f) (HistogramRowSyntax.graph_widths r s w g f)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK))
    (GraphHistogramPacking.pairs_bounded r s w K g f hK hb)
  have he : HistogramCheckBounds.proofBudget (HistogramPoincareCertificates.blocks (2^w)) (H r s w)*((2^(r+s))^10*((20*w+3)*K))=
      histogramCoefficient s w*(2^r)^(histogramExponent w)*K := by
    unfold HistogramCheckBounds.proofBudget H EnergyHistogramSyntax.height histogramCoefficient histogramExponent
    rw [show 2*(r+s)+5*w+4=2*r+(2*s+5*w+4) by omega,
      show 150+16*HistogramPoincareCertificates.blocks (2^w)=2*(70+8*HistogramPoincareCertificates.blocks (2^w))+10 by omega]
    have hf := GraphWeightedMoments.polynomial_factor r s (2*s+5*w+4) (70+8*HistogramPoincareCertificates.blocks (2^w))
    calc
      _ = 2^(104+6*HistogramPoincareCertificates.blocks (2^w))*((2^(2*r+(2*s+5*w+4)))^(70+8*HistogramPoincareCertificates.blocks (2^w))*(2^(r+s))^10)*((20*w+3)*K) := by ac_rfl
      _ = _ := by rw [hf]; ac_rfl
  change (histogramProof r s w g f).symbols≤HistogramCheckBounds.proofBudget (HistogramPoincareCertificates.blocks (2^w)) (H r s w)*((2^(r+s))^10*((20*w+3)*K)) at h
  rw [he] at h
  exact h

def copyBound (r s w K : Nat) := (2^(r+LocalEdgeEnergy.height s w))^10*((20*w+3)*K)
def wordBound (r s w K : Nat) :=
  7*2^(HistogramPoincareCertificates.blocks (2^w)*HistogramMomentCertificates.graphWidth r s)*GraphHistogramPacking.inputBound r s w K
def commonBound (r s w K : Nat) := copyBound r s w K+wordBound r s w K

theorem commonBound_pos (r s w K : Nat) (hK : 1≤K) : 1≤commonBound r s w K := by
  have h : 1≤copyBound r s w K := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK)
  unfold commonBound; omega

theorem bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    PairBounded (total r s w g f) (commonBound r s w K) ∧
    PairBounded (bins r s w g f) (commonBound r s w K) ∧
    PairBounded (moment r s w g f) (commonBound r s w K) := by
  have hl : copyBound r s w K≤commonBound r s w K := by unfold commonBound; omega
  have hw : wordBound r s w K≤commonBound r s w K := by unfold commonBound; omega
  have hc := FiniteCounting.counter_bounded_polynomial (r+LocalEdgeEnergy.height s w) (GraphEnergyCopies.family r s w g f)
    ((20*w+3)*K) (Nat.mul_pos (by omega) hK) (fun i => GraphEnergyCopies.cell_size r s w K g f hK hb _ _ _)
  have hb' : PairBounded (bins r s w g f) (copyBound r s w K) := by
    rw [GraphEnergyCopies.bins_flatten]
    have h := FiniteCounting.counter_bounded_polynomial (EnergyWeightCopies.height w+(r+s)) (CounterTripleTranspose.cols r s (EnergyWeightCopies.height w) (GraphEnergyCopies.cell r s w g f))
      ((20*w+3)*K) (Nat.mul_pos (by omega) hK) (fun i => GraphEnergyCopies.cell_size r s w K g f hK hb _ _ _)
    simpa only [copyBound,LocalEdgeEnergy.height,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have hm := HistogramMomentWords.word_bounded w (HistogramMomentCertificates.graphWidth r s) 2
    (GraphHistogramPacking.inputBound r s w K) (GraphHistogramPacking.input r s w g f)
    (GraphHistogramPacking.inputBound_pos r s w K hK) (GraphHistogramPacking.input_bounded r s w K g f hK hb)
  exact ⟨⟨bounded_mono _ hl hc.1,bounded_mono _ hl hc.2⟩,
    ⟨bounded_mono _ hl hb'.1,bounded_mono _ hl hb'.2⟩,
    ⟨bounded_mono _ hw hm,by intro F hF; cases hF⟩⟩

def transposeBudget (r s w K : Nat) := 2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+LocalEdgeEnergy.height s w))^86*((20*w+3)*K)
def widthBudget (r s w K : Nat) := commonBound r s w K*BalancedSumCertificates.mergeBudget (V r s w)
def transBudget (r s w K : Nat) := commonBound r s w K*CountingEquality.transBudget (V r s w)
def budget (r s w K : Nat) := transposeBudget r s w K+histogramCoefficient s w*(2^r)^(histogramExponent w)*K+3*widthBudget r s w K+6*transBudget r s w K

theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) : (prove r s w g f).symbols≤budget r s w K := by
  have hb' := bounded r s w K g f hK hb
  have hp := commonBound_pos r s w K hK
  have h1 : (widenRule r s w g f).symbols≤widthBudget r s w K :=
    PairEqualityWidth.rule_symbols _ _ _ _ _ _ hp _ _ hb'.1 hb'.2.1
  have h2 : (finalRule r s w g f).symbols≤transBudget r s w K :=
    transRule_symbols _ _ _ _ _ hp _ _ _ hb'.1 hb'.2.1 hb'.2.2
  have ht := GraphEnergyCopies.transposeProof_symbols r s w K g f hK hb
  have hm := histogramProof_symbols r s w K g f hK hb
  have c1 := SumEqualityWidth.applyClosed_symbols_le (widenRule r s w g f) (GraphEnergyCopies.transposeProof r s w g f)
  have c2 := applyClosedTwo_symbols_le (finalRule r s w g f)
    ((widenRule r s w g f).applyClosed (GraphEnergyCopies.transposeProof r s w g f)) (histogramProof r s w g f)
  change (prove r s w g f).symbols≤_ at c2
  unfold budget transposeBudget
  omega
def powerBudget (r s w K : Nat) := transposeBudget r s w K+histogramCoefficient s w*(2^r)^(histogramExponent w)*K+
  3*(2^148*(2^H r s w)^74*commonBound r s w K)+6*(2^46*(2^H r s w)^34*commonBound r s w K)
theorem budget_le_power (r s w K : Nat) : budget r s w K≤powerBudget r s w K := by
  have h1 := Nat.mul_le_mul_left (commonBound r s w K) (GlobalConservationBounds.mergeBudget_polynomial (H r s w))
  have h2 := Nat.mul_le_mul_left (commonBound r s w K) (GlobalConservationBounds.transBudget_polynomial (H r s w))
  change widthBudget r s w K≤_ at h1
  change transBudget r s w K≤_ at h2
  have h1' : widthBudget r s w K≤2^148*(2^H r s w)^74*commonBound r s w K := by simpa only [Nat.mul_comm,Nat.mul_assoc] using h1
  have h2' : transBudget r s w K≤2^46*(2^H r s w)^34*commonBound r s w K := by simpa only [Nat.mul_comm,Nat.mul_assoc] using h2
  unfold budget powerBudget; omega
end MlkPsim.LK.EnergyWordTransport
