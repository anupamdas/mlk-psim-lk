import MlkPsim.NextMomentTransport

namespace MlkPsim.LK.NextMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalNextMoment (w)

def forestCoefficient (s T : Nat) :=
  2^(152+85*WeightedDyadicScale.offset (LocalLazyDissipation.height s (w s T)) (LocalWordHistogram.height (w s T)) 0)*
    (LocalNextMoment.leafCoefficient s T+LocalNextMoment.proofBudget s T+1)
theorem forestProof_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (forestProof r s T t ht g S).symbols≤forestCoefficient s T*(2^r)^340*K := by
  have H (i) := LocalNextMoment.bounds r s T t K ht g S (GraphLazyDissipation.vertex r i) hK hS
  have h := WeightedDyadicScale.prove_symbols (LocalLazyDissipation.height s (w s T)) (LocalWordHistogram.height (w s T)) 0 r
    (GraphDissipationSplit.partLeaf true true r s (w s T) g (WalkMomentCertificates.labels r s T t g S))
    (GlobalWordHistogram.leftLeaf r (w s T) (fun k => k^2) (WalkMomentCertificates.labels r s T (t+1) g S))
    (fun i _ => LocalNextMoment.prove r s T t ht g S (GraphLazyDissipation.vertex r i))
    (LocalNextMoment.leafCoefficient s T*K) (LocalNextMoment.proofBudget s T*K)
    (Nat.mul_pos (LocalNextMoment.leafCoefficient_pos s T) hK) (fun i _ => (H i).1) (fun i _ => (H i).2)
    (fun i _ => LocalNextMoment.prove_symbols r s T t K ht g S (GraphLazyDissipation.vertex r i) hK hS)
  have hp := Nat.le_trans h (WeightedDyadicScale.budget_polynomial _ _ _ _ _ _)
  have hm : LocalNextMoment.leafCoefficient s T*K+LocalNextMoment.proofBudget s T*K+1≤
      (LocalNextMoment.leafCoefficient s T+LocalNextMoment.proofBudget s T+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  have factor (m n C K : Nat) : m*n*(C*K)=(m*C)*n*K := by ac_rfl
  exact Nat.le_trans hp (Nat.le_trans (Nat.mul_le_mul_left _ hm) (Nat.le_of_eq (factor _ _ _ _)))

def labelBound (s T K : Nat) := WalkLabelWords.wordBound (s+1) T K
def sourceBound (r s T K : Nat) := (2^r)^10*(LocalLazyDissipation.leafCoefficient s (w s T)*labelBound s T K)
def commonBound (r s T K : Nat) := sourceBound r s T K+WordMomentTransport.commonBound r s (w s T) (labelBound s T K)
theorem commonBound_pos (r s T K : Nat) (hK : 1≤K) : 1≤commonBound r s T K := by
  have := WordMomentTransport.commonBound_pos r s (w s T) (labelBound s T K) (WalkLabelWords.wordBound_pos _ _ _ hK)
  unfold commonBound; omega
theorem bounded (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    PairBounded (source r s T t g S) (commonBound r s T K) ∧ PairBounded (scalar r s T t g S) (commonBound r s T K) ∧
    PairBounded (moment r s T t g S) (commonBound r s T K) := by
  have hm := WalkLabelWords.wordBound_pos (s+1) T K hK
  have hs := GraphDissipationSplit.part_bounded true true r s (w s T) (labelBound s T K) g (WalkMomentCertificates.labels r s T t g S) hm
    (WalkLabelWords.padded_bounded (s+1) T t K (by omega) (LazyDyadicGraph.graph r s g) S hK hS)
  have H := WordMomentTransport.bounded r s (w s T) (labelBound s T K) (fun k => k^2) g
    (WalkMomentCertificates.labels r s T (t+1) g S) (WalkLabelWords.padded_length _ _ _ _ _) hm
    (WalkLabelWords.padded_bounded (s+1) T (t+1) K ht (LazyDyadicGraph.graph r s g) S hK hS)
  have m1 : sourceBound r s T K≤commonBound r s T K := by unfold commonBound; omega
  have m2 : WordMomentTransport.commonBound r s (w s T) (labelBound s T K)≤commonBound r s T K := by unfold commonBound; omega
  exact ⟨⟨bounded_mono _ m1 hs.1,bounded_mono _ m1 hs.2⟩,
    ⟨bounded_mono _ m2 H.1.1,bounded_mono _ m2 H.1.2⟩,
    ⟨bounded_mono _ m2 H.2.2.2.1,bounded_mono _ m2 H.2.2.2.2⟩⟩
def widthBudget (r s T K : Nat) := commonBound r s T K*BalancedSumCertificates.mergeBudget (W r s T)
def transBudget (r s T K : Nat) := commonBound r s T K*CountingEquality.transBudget (W r s T)
def budget (r s T K : Nat) := forestCoefficient s T*(2^r)^340*K+
  WordMomentTransport.budget r s (w s T) (labelBound s T K)+6*widthBudget r s T K+6*transBudget r s T K

theorem prove_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤budget r s T K := by
  have hm := commonBound_pos r s T K hK
  have H := bounded r s T t K ht g S hK hS
  have h1 : (firstRule r s T t g S).symbols≤widthBudget r s T K := PairEqualityWidth.rule_symbols _ _ _ _ _ _ hm _ _ H.1 H.2.1
  have h2 : (secondRule r s T t g S).symbols≤widthBudget r s T K := PairEqualityWidth.rule_symbols _ _ _ _ _ _ hm _ _ H.2.1 H.2.2
  have h3 : (finalRule r s T t g S).symbols≤transBudget r s T K := transRule_symbols _ _ _ _ _ hm _ _ _ H.1 H.2.1 H.2.2
  have hf := forestProof_symbols r s T t K ht g S hK hS
  have hw := WordMomentTransport.walkSecond_symbols r s T (t+1) K ht g S hK hS
  change (WordMomentTransport.walkSecond r s T (t+1) g S).symbols≤WordMomentTransport.budget r s (w s T) (labelBound s T K) at hw
  have c1 := SumEqualityWidth.applyClosed_symbols_le (firstRule r s T t g S) (forestProof r s T t ht g S)
  have c2 := SumEqualityWidth.applyClosed_symbols_le (secondRule r s T t g S) (WordMomentTransport.walkSecond r s T (t+1) g S)
  have c3 := applyClosedTwo_symbols_le (finalRule r s T t g S)
    ((firstRule r s T t g S).applyClosed (forestProof r s T t ht g S))
    ((secondRule r s T t g S).applyClosed (WordMomentTransport.walkSecond r s T (t+1) g S))
  change (prove r s T t ht g S).symbols≤_ at c3
  unfold budget
  omega

def powerBudget (r s T K : Nat) := forestCoefficient s T*(2^r)^340*K+
  WordMomentTransport.budget r s (w s T) (labelBound s T K)+
  6*(2^148*(2^R r s T)^74*commonBound r s T K)+6*(2^46*(2^R r s T)^34*commonBound r s T K)
theorem prove_symbols_power (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤powerBudget r s T K := by
  have h := prove_symbols r s T t K ht g S hK hS
  have h1 := Nat.mul_le_mul_left (commonBound r s T K) (GlobalConservationBounds.mergeBudget_polynomial (R r s T))
  have h2 := Nat.mul_le_mul_left (commonBound r s T K) (GlobalConservationBounds.transBudget_polynomial (R r s T))
  change widthBudget r s T K≤_ at h1
  change transBudget r s T K≤_ at h2
  have h1' : widthBudget r s T K≤2^148*(2^R r s T)^74*commonBound r s T K := by simpa only [Nat.mul_comm,Nat.mul_assoc] using h1
  have h2' : transBudget r s T K≤2^46*(2^R r s T)^34*commonBound r s T K := by simpa only [Nat.mul_comm,Nat.mul_assoc] using h2
  unfold budget at h
  unfold powerBudget
  omega
end MlkPsim.LK.NextMomentTransport
