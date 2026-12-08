import MlkPsim.NeighborMomentTransport

namespace MlkPsim.LK.NeighborMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalNeighborSquare (height shift)
open NeighborSquareCopies (source total)

def sourceBound (r s w K : Nat) := (2^r)^10*(LocalLazyDissipation.leafCoefficient s w*K)
def copyBound (r s w K : Nat) := (2^(r+height s w))^10*((10*w+1)*K)
def commonBound (r s w K : Nat) := sourceBound r s w K+copyBound r s w K+CenterMomentTransport.commonBound r s w K
theorem commonBound_pos (r s w K : Nat) (hK : 1≤K) : 1≤commonBound r s w K := by
  have := CenterMomentTransport.commonBound_pos r s w K hK
  unfold commonBound; omega
private theorem mono (p : Pair) (K M : Nat) (h : K≤M) (hp : PairBounded p K) : PairBounded p M :=
  ⟨bounded_mono _ h hp.1,bounded_mono _ h hp.2⟩
theorem bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (∀c, PairBounded (source c r s w g f) (commonBound r s w K)) ∧
    (∀c, PairBounded (total c r s w g f) (commonBound r s w K)) ∧
    (∀c, PairBounded (scaled c r s w g f) (commonBound r s w K)) ∧
    PairBounded (moment r s w g f) (commonBound r s w K) := by
  have hs (c) := mono _ _ (commonBound r s w K) (by unfold commonBound sourceBound; omega)
    (GraphDissipationSplit.part_bounded false c r s w K g f hK hb)
  have ht (c) := mono _ _ (commonBound r s w K) (by unfold commonBound copyBound; omega)
    (FiniteCounting.counter_bounded_polynomial (r+height s w) (NeighborSquareCopies.family c r s w g f)
      ((10*w+1)*K) (Nat.mul_pos (by omega) hK) (NeighborSquareCopies.family_size c r s w K g f hK hb))
  have hm := mono _ _ (commonBound r s w K) (by unfold commonBound; omega) (CenterMomentTransport.bounded r s w K g f hf hK hb).2.2
  exact ⟨hs,ht,(fun c => DyadicScale.bounded _ _ _ (commonBound_pos r s w K hK) (ht c)),
    DyadicScale.bounded _ _ _ (commonBound_pos r s w K hK) hm⟩

def forestBudget (r s w K : Nat) := NeighborSquareCopies.coefficient s w*(2^r)^340*K
def permutationBudget (r s w K : Nat) := 2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+height s w))^86*((10*w+1)*K)
def widthBudget (r s w K : Nat) := commonBound r s w K*BalancedSumCertificates.mergeBudget (W r s w)
def scaleBudget (r s w K : Nat) := commonBound r s w K*BalancedSumCertificates.mergeBudget (DyadicScaleEquality.ambient (D r s w) (shift s))
def transBudget (r s w K : Nat) := commonBound r s w K*CountingEquality.transBudget (W r s w)
def centerBudget (r s w K : Nat) := 2*forestBudget r s w K+permutationBudget r s w K+9*widthBudget r s w K+3*scaleBudget r s w K+12*transBudget r s w K
def budget (r s w K : Nat) := centerBudget r s w K+CenterMomentTransport.budget r s w K+3*widthBudget r s w K+6*transBudget r s w K

theorem centerProof_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (centerProof r s w g f hf).symbols≤centerBudget r s w K := by
  let M := commonBound r s w K
  have hm := commonBound_pos r s w K hK
  have H := bounded r s w K g f hf hK hb
  have hl (c) : (localRule c r s w g f).symbols≤widthBudget r s w K :=
    PairEqualityWidth.rule_symbols _ _ M _ _ _ hm _ _ (H.1 c) (H.2.2.1 c)
  have hs : (scaleRule r s w g f).symbols≤scaleBudget r s w K :=
    DyadicScaleEquality.rule_symbols _ _ M _ _ hm _ _ (H.2.1 false) (H.2.1 true)
  have hr : (rotationRule r s w g f).symbols≤widthBudget r s w K :=
    PairEqualityWidth.rule_symbols _ _ M _ _ _ hm _ _ (H.2.2.1 false) (H.2.2.1 true)
  have ht : (firstRule r s w g f).symbols≤transBudget r s w K :=
    transRule_symbols _ M _ _ _ hm _ _ _ (H.1 false) (H.2.2.1 false) (H.2.2.1 true)
  have hj : (joinRule r s w g f).symbols≤transBudget r s w K :=
    CountingEqualityJoin.joinRule_symbols _ M _ _ _ hm _ _ _ (H.1 false) (H.2.2.1 true) (H.1 true)
  have hp := NeighborSquareCopies.rotationProof_symbols r s w K g f hK hb
  have hc (c) := NeighborSquareCopies.prove_symbols c r s w K g f hf hK hb
  have c1 (c) := SumEqualityWidth.applyClosed_symbols_le (localRule c r s w g f) (NeighborSquareCopies.prove c r s w g f hf)
  have c2 := SumEqualityWidth.applyClosed_symbols_le (scaleRule r s w g f) (NeighborSquareCopies.rotationProof r s w g f)
  have c3 := SumEqualityWidth.applyClosed_symbols_le (rotationRule r s w g f)
    ((scaleRule r s w g f).applyClosed (NeighborSquareCopies.rotationProof r s w g f))
  change (rotationProof r s w g f).symbols≤_ at c3
  have c4 := applyClosedTwo_symbols_le (firstRule r s w g f) (localProof false r s w g f hf) (rotationProof r s w g f)
  change (firstProof r s w g f hf).symbols≤_ at c4
  have c5 := applyClosedTwo_symbols_le (joinRule r s w g f) (firstProof r s w g f hf) (localProof true r s w g f hf)
  change (centerProof r s w g f hf).symbols≤_ at c5
  have c1f := c1 false
  have c1t := c1 true
  change (localProof false r s w g f hf).symbols≤_ at c1f
  change (localProof true r s w g f hf).symbols≤_ at c1t
  have hfP := hc false
  have htP := hc true
  have hfR := hl false
  have htR := hl true
  change (NeighborSquareCopies.rotationProof r s w g f).symbols≤permutationBudget r s w K at hp
  change (NeighborSquareCopies.prove false r s w g f hf).symbols≤forestBudget r s w K at hfP
  change (NeighborSquareCopies.prove true r s w g f hf).symbols≤forestBudget r s w K at htP
  unfold centerBudget
  omega

theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f hf).symbols≤budget r s w K := by
  have hm := commonBound_pos r s w K hK
  have H := bounded r s w K g f hf hK hb
  have h1 : (momentRule r s w g f).symbols≤widthBudget r s w K :=
    PairEqualityWidth.rule_symbols _ _ _ _ _ _ hm _ _ (H.1 true) H.2.2.2
  have h2 : (finalRule r s w g f).symbols≤transBudget r s w K :=
    transRule_symbols _ _ _ _ _ hm _ _ _ (H.1 false) (H.1 true) H.2.2.2
  have h3 := centerProof_symbols r s w K g f hf hK hb
  have h4 := CenterMomentTransport.prove_symbols r s w K g f hf hK hb
  have c1 := SumEqualityWidth.applyClosed_symbols_le (momentRule r s w g f) (CenterMomentTransport.prove r s w g f hf)
  have c2 := applyClosedTwo_symbols_le (finalRule r s w g f) (centerProof r s w g f hf)
    ((momentRule r s w g f).applyClosed (CenterMomentTransport.prove r s w g f hf))
  change (prove r s w g f hf).symbols≤_ at c2
  unfold budget
  omega

/-- Explicit power bound, polynomial in 2^r for each fixed s,w. -/
def powerBudget (r s w K : Nat) := 2*forestBudget r s w K+permutationBudget r s w K+CenterMomentTransport.powerBudget r s w K+
  12*(2^148*(2^R r s w)^74*commonBound r s w K)+
  3*(2^148*(2^(D r s w+shift s+2))^74*commonBound r s w K)+
  18*(2^46*(2^R r s w)^34*commonBound r s w K)

theorem prove_symbols_power (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f hf).symbols≤powerBudget r s w K := by
  have hm := commonBound_pos r s w K hK
  have H := bounded r s w K g f hf hK hb
  have h1 : (momentRule r s w g f).symbols≤widthBudget r s w K :=
    PairEqualityWidth.rule_symbols _ _ _ _ _ _ hm _ _ (H.1 true) H.2.2.2
  have h2 : (finalRule r s w g f).symbols≤transBudget r s w K :=
    transRule_symbols _ _ _ _ _ hm _ _ _ (H.1 false) (H.1 true) H.2.2.2
  have h3 := centerProof_symbols r s w K g f hf hK hb
  have h4 := CenterMomentTransport.prove_symbols_power r s w K g f hf hK hb
  have c1 := SumEqualityWidth.applyClosed_symbols_le (momentRule r s w g f) (CenterMomentTransport.prove r s w g f hf)
  have c2 := applyClosedTwo_symbols_le (finalRule r s w g f) (centerProof r s w g f hf)
    ((momentRule r s w g f).applyClosed (CenterMomentTransport.prove r s w g f hf))
  change (prove r s w g f hf).symbols≤_ at c2
  have b1 : widthBudget r s w K≤2^148*(2^R r s w)^74*commonBound r s w K := by
    have h := Nat.mul_le_mul_left (commonBound r s w K) (GlobalConservationBounds.mergeBudget_polynomial (R r s w))
    change widthBudget r s w K≤_ at h
    simpa only [Nat.mul_comm,Nat.mul_assoc] using h
  have b2 : scaleBudget r s w K≤2^148*(2^(D r s w+shift s+2))^74*commonBound r s w K := by
    have h := Nat.mul_le_mul_left (commonBound r s w K) (GlobalConservationBounds.mergeBudget_polynomial (D r s w+shift s+2))
    change scaleBudget r s w K≤_ at h
    simpa only [Nat.mul_comm,Nat.mul_assoc] using h
  have b3 : transBudget r s w K≤2^46*(2^R r s w)^34*commonBound r s w K := by
    have h := Nat.mul_le_mul_left (commonBound r s w K) (GlobalConservationBounds.transBudget_polynomial (R r s w))
    change transBudget r s w K≤_ at h
    simpa only [Nat.mul_comm,Nat.mul_assoc] using h
  unfold centerBudget at h3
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
      DyadicScale.pair (LocalCenterSquare.shift s)
        (EvenWalkMomentCertificates.word r s (s+1) T t (LazyDyadicGraph.graph r s g) g S,[]) := rfl
end MlkPsim.LK.NeighborMomentTransport
