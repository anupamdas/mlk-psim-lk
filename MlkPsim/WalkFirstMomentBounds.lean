import MlkPsim.WalkFirstMomentTransport

namespace MlkPsim.LK.WalkFirstMomentTransport
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander

def labelBound (s T K : Nat) := WalkLabelWords.wordBound s T K
def rawBound (r s t K : Nat) := (2^(r+s*t))^10*K
def massBound (r s t K : Nat) := (2^(s*t))^10*((2^r)^10*K)
def commonBound (r u s T t K : Nat) := rawBound r s t K+massBound r s t K+
  WordMomentTransport.commonBound r u (w s T) (labelBound s T K)+1

theorem commonBound_pos (r u s T t K : Nat) : 1≤commonBound r u s T t K := by unfold commonBound; omega

theorem bounded (r u s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    PairBounded (WalkMassCertificates.total r s t g S) (commonBound r u s T t K) ∧
    PairBounded (scalar r s T t g S) (commonBound r u s T t K) ∧
    PairBounded (moment r u s T t g h S) (commonBound r u s T t K) ∧
    PairBounded (mass r s t S) (commonBound r u s T t K) := by
  have hr : PairBounded (WalkMassCertificates.total r s t g S) (rawBound r s t K) := by
    rw [←WalkMassCertificates.endpoints_counter]
    exact FiniteCounting.counter_bounded_polynomial _ _ K hK (fun _ => hS _)
  have hm := PortReplicationCertificates.repeated_bounded r (s*t) ((2^r)^10*K) (counter r S) (counter_width r S)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK) (FiniteCounting.counter_bounded_polynomial r S K hK hS)
  have hw := WordMomentTransport.bounded r u (w s T) (labelBound s T K) id h (WalkLabelWords.padded s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) (WalkLabelWords.wordBound_pos s T K hK)
    (WalkLabelWords.padded_bounded s T t K ht g S hK hS)
  have lift {p : Pair} {B : Nat} (hB : B≤commonBound r u s T t K) (hb : PairBounded p B) :
      PairBounded p (commonBound r u s T t K) := ⟨bounded_mono _ hB hb.1,bounded_mono _ hB hb.2⟩
  exact ⟨lift (by unfold commonBound; omega) hr,lift (by unfold commonBound; omega) hw.1,
    lift (by unfold commonBound; omega) hw.2.2.2,lift (by unfold commonBound massBound; omega) hm⟩

def forestBudget (r s T t K : Nat) (ht : t≤T) :=
  2^(152+85*WeightedDyadicScale.offset (s*t) (LocalWordHistogram.height (w s T)) 0)*(2^r)^340*
    (LocalFirstMoment.coefficient (s*t) (w s T)*K+K*LocalFirstMoment.budget (s*t) (w s T) (fits s T t ht)+1)

theorem forestProof_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (forestProof r s T t ht g S).symbols≤forestBudget r s T t K ht := by
  have hl (i : Nat) (hi : i<2^r) := LocalFirstMoment.bounds (s*t) (w s T) K
    (WalkLabelWords.paths s t g S ⟨i,hi⟩) hK (fun _ => hS _)
  have h0 (i : Nat) (hi : i<2^r) : PairBounded (WalkMassCertificates.leaves r s t g S i).val (LocalFirstMoment.coefficient (s*t) (w s T)*K) := by
    rw [WalkMassCertificates.leaf_below r s t g S i hi]
    exact (hl i hi).1
  have h1 (i : Nat) (hi : i<2^r) : PairBounded
      (GlobalWordHistogram.leftLeaf r (w s T) id (WalkLabelWords.padded s T t g S) i).val
      (LocalFirstMoment.coefficient (s*t) (w s T)*K) := by
    simp only [GlobalWordHistogram.leftLeaf,GraphLazyDissipation.vertex_below r ⟨i,hi⟩]
    exact (hl i hi).2
  have hp (i : Nat) (hi : i<2^r) : (leafProof r s T t ht g S i hi).symbols≤K*LocalFirstMoment.budget (s*t) (w s T) (fits s T t ht) := by
    simpa only [leafProof,DAG.castProof_symbols] using LocalFirstMoment.prove_symbols (s*t) (w s T) K (fits s T t ht)
      (WalkLabelWords.paths s t g S ⟨i,hi⟩) hK (fun _ => hS _)
  exact Nat.le_trans (WeightedDyadicScale.prove_symbols _ _ _ r _ _ (leafProof r s T t ht g S) _ _
    (Nat.mul_pos (LocalFirstMoment.coefficient_pos _ _) hK) h0 h1 hp) (WeightedDyadicScale.budget_polynomial _ _ _ _ _ _)

def widenBudget (r u s T t K : Nat) := 2^148*(2^R r u s T t)^74*commonBound r u s T t K
def transBudget' (r u s T t K : Nat) := 2^46*(2^R r u s T t)^34*commonBound r u s T t K
def reflBudget' (r u s T t K : Nat) := 2^37*(2^R r u s T t)^26*commonBound r u s T t K
def budget (r u s T t K : Nat) (ht : t≤T) := forestBudget r s T t K ht+
  WordMomentTransport.budget r u (w s T) (labelBound s T K)+6*widenBudget r u s T t K+6*transBudget' r u s T t K

theorem rules_bounded (r u s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (firstRule r u s T t g S).symbols≤widenBudget r u s T t K ∧
    (secondRule r u s T t g h S).symbols≤widenBudget r u s T t K ∧
    (finalRule r u s T t g h S).symbols≤transBudget' r u s T t K := by
  have hb := bounded r u s T t K ht g h S hK hS
  have hB := commonBound_pos r u s T t K
  have hw := widths r u s T t g h S
  refine ⟨?_,?_,?_⟩
  · exact PairEqualityWidth.rule_symbols_polynomial _ _ _ _ _ _ hB _ _ hb.1 hb.2.1
  · exact PairEqualityWidth.rule_symbols_polynomial _ _ _ _ _ _ hB _ _ hb.2.1 hb.2.2.1
  · have H := transRule_symbols (W r u s T t) _ _ _ _ hB hw.1 hw.2.1 hw.2.2.1 hb.1 hb.2.1 hb.2.2.1
    exact Nat.le_trans H (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (commonBound r u s T t K) (GlobalConservationBounds.transBudget_polynomial (R r u s T t)))

theorem prove_symbols (r u s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r u s T t ht g h S).symbols≤budget r u s T t K ht := by
  have h0 := forestProof_symbols r s T t K ht g S hK hS
  have h1 : (momentProof r u s T t g h S).symbols≤WordMomentTransport.budget r u (w s T) (labelBound s T K) :=
    WordMomentTransport.prove_symbols _ _ _ _ _ _ _ _ _ (WalkLabelWords.wordBound_pos s T K hK)
      (WalkLabelWords.padded_bounded s T t K ht g S hK hS)
  have H := rules_bounded r u s T t K ht g h S hK hS
  have h2 := SumEqualityWidth.applyClosed_symbols_le (firstRule r u s T t g S) (forestProof r s T t ht g S)
  have h3 := SumEqualityWidth.applyClosed_symbols_le (secondRule r u s T t g h S) (momentProof r u s T t g h S)
  have h4 := applyClosedTwo_symbols_le (finalRule r u s T t g h S)
    ((firstRule r u s T t g S).applyClosed (forestProof r s T t ht g S))
    ((secondRule r u s T t g h S).applyClosed (momentProof r u s T t g h S))
  change (prove r u s T t ht g h S).symbols≤_ at h4
  unfold budget; omega

def massBudget (r u s T t K : Nat) (ht : t≤T) := budget r u s T t K ht+
  2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+s*t))^86*K+
  reflBudget' r u s T t K+12*transBudget' r u s T t K+3*widenBudget r u s T t K

theorem massProof_symbols (r u s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (massProof r u s T t ht g h S).symbols≤massBudget r u s T t K ht := by
  have hb := bounded r u s T t K ht g h S hK hS
  have hw := widths r u s T t g h S
  have hB := commonBound_pos r u s T t K
  have hm : (massRule r u s T t g S).symbols≤widenBudget r u s T t K :=
    PairEqualityWidth.rule_symbols_polynomial _ _ _ _ _ _ hB _ _ hb.1 hb.2.2.2
  have hj : (reverseRule r u s T t g h S).symbols≤transBudget' r u s T t K :=
    Nat.le_trans (CountingEqualityJoin.joinRule_symbols _ _ _ _ _ hB hw.2.2.1 hw.2.2.1 hw.1 hb.2.2.1 hb.2.2.1 hb.1)
      (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (commonBound r u s T t K) (GlobalConservationBounds.transBudget_polynomial (R r u s T t)))
  have hc : (conservationRule r u s T t g h S).symbols≤transBudget' r u s T t K :=
    Nat.le_trans (transRule_symbols _ _ _ _ _ hB hw.2.2.1 hw.1 hw.2.2.2 hb.2.2.1 hb.1 hb.2.2.2)
      (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (commonBound r u s T t K) (GlobalConservationBounds.transBudget_polynomial (R r u s T t)))
  have he : (reflRule (W r u s T t) (moment r u s T t g h S) hw.2.2.1).symbols≤reflBudget' r u s T t K :=
    Nat.le_trans (reflRule_symbols _ _ _ hB hw.2.2.1 hb.2.2.1)
      (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (commonBound r u s T t K) (GlobalConservationBounds.reflBudget_polynomial (R r u s T t)))
  have hp := prove_symbols r u s T t K ht g h S hK hS
  have hm0 := WalkMassCertificates.prove_symbols r s t K g S hK hS
  have h1 := applyClosedTwo_symbols_le (reverseRule r u s T t g h S)
    (reflRule (W r u s T t) (moment r u s T t g h S) hw.2.2.1) (prove r u s T t ht g h S)
  have h2 := SumEqualityWidth.applyClosed_symbols_le (massRule r u s T t g S) (WalkMassCertificates.prove r s t g S)
  have h3 := applyClosedTwo_symbols_le (conservationRule r u s T t g h S) (reverseProof r u s T t ht g h S)
    ((massRule r u s T t g S).applyClosed (WalkMassCertificates.prove r s t g S))
  change (reverseProof r u s T t ht g h S).symbols≤_ at h1
  change (massProof r u s T t ht g h S).symbols≤_ at h3
  unfold massBudget; omega
/-- One explicit finite sum bounds every time in the chosen horizon. Each
summand is polynomial in 2^r for fixed u,s,T, including its local proof cost. -/
def horizonBudget (r u s T K : Nat) := Network.Counting.sum
  (fun t : Fin (T+1) => massBudget r u s T t.val K (by have := t.isLt; omega))

theorem massProof_symbols_horizon (r u s T t K : Nat) (ht : t≤T)
    (g : RotationGraph (2^r) (2^s)) (h : RotationGraph (2^r) (2^u)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (massProof r u s T t ht g h S).symbols≤horizonBudget r u s T K :=
  Nat.le_trans (massProof_symbols r u s T t K ht g h S hK hS)
    (FiniteMedian.le_sum (fun j : Fin (T+1) => massBudget r u s T j.val K (by have := j.isLt; omega)) ⟨t,by omega⟩)

def lazyMassProof (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  massProof r s (s+1) T t ht (LazyDyadicGraph.graph r s g) g S

theorem lazy_moment_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (moment r s (s+1) T t (LazyDyadicGraph.graph r s g) g S).1=
      WeightedMomentWords.graphWord r s (WalkLabelWords.commonWidth (s+1) T) id g
        (WalkMomentCertificates.labels r s T t g S) := rfl

theorem lazyMassProof_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    (lazyMassProof r s T t ht g S).symbols≤horizonBudget r s (s+1) T K :=
  massProof_symbols_horizon r s (s+1) T t K ht (LazyDyadicGraph.graph r s g) g S hK hS

end MlkPsim.LK.WalkFirstMomentTransport
