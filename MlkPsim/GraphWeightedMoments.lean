import MlkPsim.WeightedMomentCertificates

/-! The weighted-moment LK conversion specialized to the original graph bins.
No correctness or expansion premise is supplied to these proof constructors. -/
namespace MlkPsim.LK.GraphWeightedMoments
open CarrySave BalancedCarrySave CountingEquality Expander
open WeightedHistogramSyntax HistogramRowSyntax HistogramPoincareCertificates

theorem weighted_congr (r w u : Nat) (weight : Nat → Nat) (p q : Nat → WeightedPairSum.Leaf r)
    (h : ∀k, k<2^w → (p k).val=(q k).val) :
    HistogramCopiesTranspose.weighted r w u weight p=HistogramCopiesTranspose.weighted r w u weight q := by
  apply HistogramRowSyntax.build_congr
  intro j hj
  dsimp only [HistogramCopiesTranspose.weightedLeaf]
  rw [dif_pos hj]
  split
  · exact h _ (BoundaryCountingCertificates.decode w u ⟨j,hj⟩).1.isLt
  · rfl

theorem counter_exact (r s w : Nat) (weight : Nat → Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) :
    counter r s w weight (GraphHistogramPacking.pairs r s w g f) (graph_widths r s w g f)=
      HistogramCopiesTranspose.weighted r w (2*w) weight (HistogramCopiesTranspose.bin r w f) := by
  apply weighted_congr
  intro k hk
  dsimp only [WeightedHistogramSyntax.leaves]
  rw [dif_pos hk]
  exact (HistogramCopiesTranspose.bin_graph_pair r s w g f ⟨k,hk⟩).symm

def formula (r s w : Nat) (weight : Nat → Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) : Formula :=
  pairEq (1+2*height r s w) (HistogramCopiesTranspose.weighted r w (2*w) weight (HistogramCopiesTranspose.bin r w f))
    (WeightedMomentWords.graphWord r s w weight g f,[])

def prove (r s w : Nat) (weight : Nat → Nat) (hw : weightBound w weight)
    (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Proof [] [formula r s w weight g f] :=
  DAG.castProof rfl (by unfold WeightedHistogramSyntax.formula; rw [counter_exact]; rfl)
    (WeightedMomentCertificates.prove r s w weight hw (GraphHistogramPacking.pairs r s w g f) (graph_widths r s w g f))

def coefficient (s w : Nat) : Nat :=
  2^(104+6*blocks (2^w))*(2^(2*s+3*w+3))^(70+8*blocks (2^w))*2^(10*s)*(20*w+3)
def exponent (w : Nat) : Nat := 150+16*blocks (2^w)

theorem polynomial_factor (r s a d : Nat) :
    (2^(2*r+a))^d*(2^(r+s))^10=(2^a)^d*2^(10*s)*(2^r)^(2*d+10) := by
  rw [Nat.pow_add 2 (2*r) a,Nat.mul_pow,Nat.pow_add 2 r s,Nat.mul_pow,
    Nat.mul_comm 2 r,Nat.pow_mul 2 r 2,←Nat.pow_mul,
    Nat.pow_add (2^r) (2*d) 10,Nat.mul_comm 10 s,Nat.pow_mul 2 s 10]
  ac_rfl

theorem prove_symbols (r s w K : Nat) (weight : Nat → Nat) (hw : weightBound w weight)
    (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w weight hw g f).symbols≤coefficient s w*(2^r)^(exponent w)*K := by
  have h := WeightedMomentCertificates.prove_symbols r s w ((2^(r+s))^10*((20*w+3)*K)) weight hw
    (GraphHistogramPacking.pairs r s w g f) (graph_widths r s w g f)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK))
    (GraphHistogramPacking.pairs_bounded r s w K g f hK hb)
  have he : HistogramCheckBounds.proofBudget (blocks (2^w)) (height r s w)*((2^(r+s))^10*((20*w+3)*K))=
      coefficient s w*(2^r)^(exponent w)*K := by
    unfold HistogramCheckBounds.proofBudget height coefficient exponent
    rw [show 2*(r+s)+3*w+3=2*r+(2*s+3*w+3) by omega,
      show 150+16*blocks (2^w)=2*(70+8*blocks (2^w))+10 by omega]
    have hf := polynomial_factor r s (2*s+3*w+3) (70+8*blocks (2^w))
    calc
      _ = 2^(104+6*blocks (2^w))*((2^(2*r+(2*s+3*w+3)))^(70+8*blocks (2^w))*(2^(r+s))^10)*((20*w+3)*K) := by ac_rfl
      _ = _ := by rw [hf]; ac_rfl
  simpa only [prove,DAG.castProof_symbols,he] using h

end MlkPsim.LK.GraphWeightedMoments
