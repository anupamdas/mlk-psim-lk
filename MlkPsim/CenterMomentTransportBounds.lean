import MlkPsim.CenterMomentTransport

namespace MlkPsim.LK.CenterMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalCenterSquare (shift)

def forestCoefficient (s w : Nat) :=
  2^(152+85*WeightedDyadicScale.offset (LocalLazyDissipation.height s w) (LocalWordHistogram.height w) (shift s))*
    (LocalCenterSquare.leafCoefficient s w+LocalCenterSquare.proofBudget s w+1)

private theorem bound_factor (m n C K : Nat) : m*n*(C*K)=(m*C)*n*K := by ac_rfl

theorem forestProof_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (forestProof r s w g f hf).symbols≤forestCoefficient s w*(2^r)^340*K := by
  have H (i : Nat) := LocalCenterSquare.bounds s w K
    (GraphLazyDissipation.input s w g f (GraphLazyDissipation.vertex r i))
    (GraphLazyDissipation.input_length _ _ _ _ _) hK (GraphLazyDissipation.input_bounded s w K g f hK hb _)
  have hp (i : Nat) : (leafProof r s w g f hf i).symbols≤LocalCenterSquare.proofBudget s w*K := by
    simp only [leafProof,DAG.castProof_symbols]
    exact LocalCenterSquare.prove_symbols s w K _ (GraphLazyDissipation.input_length _ _ _ _ _) hK
      (GraphLazyDissipation.input_bounded s w K g f hK hb _)
  have ht := WeightedDyadicScale.prove_symbols (LocalLazyDissipation.height s w) (LocalWordHistogram.height w) (shift s) r
    (GraphDissipationSplit.partLeaf false true r s w g f) (GlobalWordHistogram.leftLeaf r w (fun k => k^2) f)
    (fun i _ => leafProof r s w g f hf i) (LocalCenterSquare.leafCoefficient s w*K) (LocalCenterSquare.proofBudget s w*K)
    (Nat.mul_pos (LocalCenterSquare.leafCoefficient_pos s w) hK) (fun i _ => (H i).1)
    (fun i _ => by simpa only [LocalCenterSquare.square,LocalCenterSquare.input_take s w g f hf] using (H i).2)
    (fun i _ => hp i)
  have Hpoly := Nat.le_trans ht (WeightedDyadicScale.budget_polynomial _ _ _ _ _ _)
  have hm : LocalCenterSquare.leafCoefficient s w*K+LocalCenterSquare.proofBudget s w*K+1≤
      (LocalCenterSquare.leafCoefficient s w+LocalCenterSquare.proofBudget s w+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  exact Nat.le_trans Hpoly (Nat.le_trans (Nat.mul_le_mul_left _ hm) (Nat.le_of_eq (bound_factor _ _ _ _)))

def sourceBound (r s w K : Nat) := (2^r)^10*(LocalLazyDissipation.leafCoefficient s w*K)
def commonBound (r s w K : Nat) := sourceBound r s w K+WordMomentTransport.commonBound r s w K

theorem commonBound_pos (r s w K : Nat) (hK : 1≤K) : 1≤commonBound r s w K := by
  have := WordMomentTransport.commonBound_pos r s w K hK
  unfold commonBound; omega

theorem bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    PairBounded (source r s w g f) (commonBound r s w K) ∧ PairBounded (scalar r w f) (commonBound r s w K) ∧
      PairBounded (moment r s w g f) (commonBound r s w K) := by
  have hs := GraphDissipationSplit.part_bounded false true r s w K g f hK hb
  have H := WordMomentTransport.bounded r s w K (fun k => k^2) g f hf hK hb
  have h1 : sourceBound r s w K≤commonBound r s w K := by unfold commonBound; omega
  have h2 : WordMomentTransport.commonBound r s w K≤commonBound r s w K := by unfold commonBound; omega
  exact ⟨⟨bounded_mono _ h1 hs.1,bounded_mono _ h1 hs.2⟩,
    ⟨bounded_mono _ h2 H.1.1,bounded_mono _ h2 H.1.2⟩,
    ⟨bounded_mono _ h2 H.2.2.2.1,bounded_mono _ h2 H.2.2.2.2⟩⟩

def widthBudget (r s w K : Nat) := commonBound r s w K*BalancedSumCertificates.mergeBudget (W r s w)
def scaleBudget (r s w K : Nat) := commonBound r s w K*BalancedSumCertificates.mergeBudget (DyadicScaleEquality.ambient (V r s w) (shift s))
def transBudget (r s w K : Nat) := commonBound r s w K*CountingEquality.transBudget (W r s w)
def budget (r s w K : Nat) := forestCoefficient s w*(2^r)^340*K+WordMomentTransport.budget r s w K+
  6*widthBudget r s w K+3*scaleBudget r s w K+6*transBudget r s w K

theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f hf).symbols≤budget r s w K := by
  let M := commonBound r s w K
  have hm : 1≤M := commonBound_pos r s w K hK
  have H := bounded r s w K g f hf hK hb
  have hs := DyadicScale.bounded (shift s) M (scalar r w f) hm H.2.1
  have ht := DyadicScale.bounded (shift s) M (moment r s w g f) hm H.2.2
  have h1 : (firstRule r s w g f).symbols≤widthBudget r s w K :=
    PairEqualityWidth.rule_symbols _ _ M (widths r s w).1 _ _ hm _ _ H.1 hs
  have h2 : (secondRule r s w g f).symbols≤widthBudget r s w K :=
    PairEqualityWidth.rule_symbols _ _ M (widths r s w).2.1 _ _ hm _ _ hs ht
  have h3 : (scaleRule r s w g f).symbols≤scaleBudget r s w K :=
    DyadicScaleEquality.rule_symbols _ _ M _ _ hm _ _ H.2.1 H.2.2
  have h4 : (finalRule r s w g f).symbols≤transBudget r s w K :=
    transRule_symbols _ M _ _ _ hm (final_widths r s w g f).1 (final_widths r s w g f).2.1 (final_widths r s w g f).2.2 H.1 hs ht
  have hfP := forestProof_symbols r s w K g f hf hK hb
  have hwP := WordMomentTransport.prove_symbols r s w K (fun k => k^2) (HistogramWeightCopies.square_weight_bound w) g f hf hK hb
  have c1 := SumEqualityWidth.applyClosed_symbols_le (firstRule r s w g f) (forestProof r s w g f hf)
  have c2 := SumEqualityWidth.applyClosed_symbols_le (scaleRule r s w g f)
    (WordMomentTransport.prove r s w (fun k => k^2) (HistogramWeightCopies.square_weight_bound w) g f hf)
  change (scaledMomentProof r s w g f hf).symbols≤_ at c2
  have c3 := SumEqualityWidth.applyClosed_symbols_le (secondRule r s w g f) (scaledMomentProof r s w g f hf)
  have c4 := applyClosedTwo_symbols_le (finalRule r s w g f)
    ((firstRule r s w g f).applyClosed (forestProof r s w g f hf))
    ((secondRule r s w g f).applyClosed (scaledMomentProof r s w g f hf))
  change (prove r s w g f hf).symbols≤_ at c4
  unfold budget
  omega

/-- Expanded power bound: every exponent involving r is affine for fixed s,w. -/
def powerBudget (r s w K : Nat) := forestCoefficient s w*(2^r)^340*K+WordMomentTransport.budget r s w K+
  6*(2^148*(2^finalHeight r s w)^74*commonBound r s w K)+
  3*(2^148*(2^(V r s w+shift s+2))^74*commonBound r s w K)+
  6*(2^46*(2^finalHeight r s w)^34*commonBound r s w K)

theorem prove_symbols_power (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f hf).symbols≤powerBudget r s w K := by
  have h := prove_symbols r s w K g f hf hK hb
  have h1 := Nat.mul_le_mul_left (commonBound r s w K) (GlobalConservationBounds.mergeBudget_polynomial (finalHeight r s w))
  have h2 := Nat.mul_le_mul_left (commonBound r s w K) (GlobalConservationBounds.mergeBudget_polynomial (V r s w+shift s+2))
  have h3 := Nat.mul_le_mul_left (commonBound r s w K) (GlobalConservationBounds.transBudget_polynomial (finalHeight r s w))
  change widthBudget r s w K≤_ at h1
  change scaleBudget r s w K≤_ at h2
  change transBudget r s w K≤_ at h3
  have h1' : widthBudget r s w K≤2^148*(2^finalHeight r s w)^74*commonBound r s w K := by simpa only [Nat.mul_comm,Nat.mul_assoc] using h1
  have h2' : scaleBudget r s w K≤2^148*(2^(V r s w+shift s+2))^74*commonBound r s w K := by simpa only [Nat.mul_comm,Nat.mul_assoc] using h2
  have h3' : transBudget r s w K≤2^46*(2^finalHeight r s w)^34*commonBound r s w K := by simpa only [Nat.mul_comm,Nat.mul_assoc] using h3
  unfold budget at h
  unfold powerBudget
  omega

def walkProve (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  prove r s (WalkLabelWords.commonWidth (s+1) T) g (WalkMomentCertificates.labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _)
theorem walkProve_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (walkProve r s T t g S).symbols≤budget r s (WalkLabelWords.commonWidth (s+1) T) (WalkLabelWords.wordBound (s+1) T K) :=
  prove_symbols _ _ _ _ _ _ _ (WalkLabelWords.wordBound_pos _ _ _ hK) (WalkLabelWords.padded_bounded _ _ _ K ht _ S hK hS)
theorem walkMoment_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    moment r s (WalkLabelWords.commonWidth (s+1) T) g (WalkMomentCertificates.labels r s T t g S)=
      (EvenWalkMomentCertificates.word r s (s+1) T t (LazyDyadicGraph.graph r s g) g S,[]) := rfl

end MlkPsim.LK.CenterMomentTransport
