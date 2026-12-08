import MlkPsim.WalkTerminalVariance
import MlkPsim.TerminalPairBounds

namespace MlkPsim.LK.WalkTerminalVariance
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open WalkFirstMomentRecurrence (w H first second)

def counterBound (r s t K : Nat) := (2^((r+q s t)+q s t))^10*(6*K)
def leafBound (r s T t K : Nat) := counterBound r s t K+WalkFirstMomentRecurrence.wordBound r s T K+1

theorem bounded (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : ∀k, PairBounded (pairs r s T t g S k) (leafBound r s T t K) := by
  have hB : 1≤leafBound r s T t K := by unfold leafBound; omega
  have hc (a : Nat) (ha : a≤(r+q s t)+q s t) (f : Family a) (hf : ∀i, (f i).size≤6*K) :
      PairBounded (counter a f) (leafBound r s T t K) := by
    have hh := FiniteCounting.counter_bounded_polynomial a f (6*K) (by omega) hf
    have hm := Nat.mul_le_mul_right (6*K) (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) ha) 10)
    have hb : (2^a)^10*(6*K)≤leafBound r s T t K := Nat.le_trans hm (by unfold leafBound counterBound; omega)
    exact ⟨bounded_mono _ hb hh.1,bounded_mono _ hb hh.2⟩
  have hl := WalkLabelWords.wordBound_pos (s+1) T K hK
  have hi := GraphHistogramPacking.input_bounded r s (w s T) (WalkLabelWords.wordBound (s+1) T K)
    g (WalkMomentCertificates.labels r s T t g S) hl (WalkLabelWords.padded_bounded (s+1) T t K ht _ S hK hS)
  have hip := GraphHistogramPacking.inputBound_pos r s (w s T) (WalkLabelWords.wordBound (s+1) T K) hl
  have hw (weight : Nat → Nat) : Bounded (WeightedMomentWords.graphWord r s (w s T) weight g (WalkMomentCertificates.labels r s T t g S)) (leafBound r s T t K) :=
    bounded_mono _ (by unfold leafBound WalkFirstMomentRecurrence.wordBound w; omega)
      (WeightedMomentWords.word_bounded _ _ _ weight _ hip hi)
  have hv : Bounded (WalkMomentCertificates.word r s T t 1 g S) (leafBound r s T t K) :=
    bounded_mono _ (by unfold leafBound WalkFirstMomentRecurrence.wordBound w; omega)
      (HistogramMomentWords.word_bounded _ _ 1 _ _ hip hi)
  intro k
  cases k with
  | zero => exact hc r (by omega) S (fun i => by have := hS i; omega)
  | succ k => cases k with
    | zero =>
      apply hc (r+(s+1)*(t+t))
      · unfold q; rw [Nat.mul_add]; omega
      · exact BoundaryCountingCertificates.cut_size _ _ _ S K hK hS
    | succ k => cases k with
      | zero => exact ⟨hw id,by intro f hf; cases hf⟩
      | succ k => cases k with
        | zero => exact ⟨hw (fun i => i^2),by intro f hf; cases hf⟩
        | succ k => cases k with
          | zero => exact ⟨hv,by intro f hf; cases hf⟩
          | succ k => cases k with
            | zero => exact hc _ (Nat.le_refl _) _ (fun i => by have := hS (BoundaryCountingCertificates.decode r (q s t) (BoundaryCountingCertificates.decode (r+q s t) (q s t) i).1).1; change (S _).size≤_; dsimp only [q] at *; omega)
            | succ k => cases k with
              | zero => exact hc _ (by omega) _ (fun i => by have := hS (BoundaryCountingCertificates.decode r (q s t) i).1; change (S _).size≤_; dsimp only [q] at *; omega)
              | succ k => exact ⟨(by intro f hf; cases hf),(by intro f hf; cases hf)⟩

def sourceBudget (r s T t K : Nat) :=
  EvenWalkMomentCertificates.budget r s (s+1) T t K+
  WalkFirstMomentTransport.horizonBudget r s (s+1) T K+
  FixedVertexVariance.budget r s (w s T) (WalkLabelWords.wordBound (s+1) T K)+
  2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+q s t))^86*K+
  2^162*(CountingSplit.splitLeafBudget+1)*(2^((r+q s t)+q s t))^86*K

theorem sources_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (k : Nat) (hk : k∈List.range 5) :
    (sources r s T t ht g S k hk).symbols≤sourceBudget r s T t K := by
  have h0 := EvenWalkMomentCertificates.prove_symbols r s (s+1) T t K ht (LazyDyadicGraph.graph r s g) g S hK hS
  have h1 := WalkFirstMomentTransport.lazyMassProof_symbols r s T t K ht g S hK hS
  have h2 := FixedVertexVariance.prove_symbols r s (w s T) (WalkLabelWords.wordBound (s+1) T K) g
    (WalkMomentCertificates.labels r s T t g S) (WalkLabelWords.padded_length _ _ _ _ _)
    (WalkLabelWords.wordBound_pos (s+1) T K hK) (WalkLabelWords.padded_bounded (s+1) T t K ht _ S hK hS)
  have h3 := PortReplicationCertificates.prove_symbols r (q s t) K S hK hS
  have h4 := PortReplicationCertificates.prove_symbols (r+q s t) (q s t) K (PortReplicationCertificates.ports r (q s t) S) hK (fun i => hS _)
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by simp only [List.mem_range] at hk; omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals simp only [sources,show ¬(1:Nat)=0 by decide,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,show ¬(3:Nat)=0 by decide,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,show ¬(4:Nat)=0 by decide,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=2 by decide,show ¬(4:Nat)=3 by decide,↓reduceDIte,DAG.castProof_symbols]
  all_goals unfold sourceBudget; omega

def budget (r s T t K : Nat) := 36*(sourceBudget r s T t K+2)+3*(2^117*(2^R r s T t)^110*leafBound r s T t K)

theorem prove_symbols (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤budget r s T t K :=
  TerminalPairAssembly.proveFromSources_symbols r (q s t) (E r s T) (F r s T t) (H r s T) (R r s T t)
    (leafBound r s T t K) (sourceBudget r s T t K) (pairs r s T t g S) (widths r s T t ht g S)
    (sources r s T t ht g S) (by unfold R; omega) (by unfold R; omega) (by unfold R; omega)
    (by unfold leafBound; omega) (bounded r s T t K ht g S hK hS) (sources_symbols r s T t K ht g S hK hS)

def horizonBudget (r s T K : Nat) := Network.Counting.sum (fun t : Fin (T+1) => budget r s T t.val K)
theorem prove_symbols_horizon (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤horizonBudget r s T K :=
  Nat.le_trans (prove_symbols r s T t K ht g S hK hS)
    (FiniteMedian.le_sum (fun j : Fin (T+1) => budget r s T j.val K) ⟨t,by omega⟩)

theorem R_affine (r s T t : Nat) : R r s T t=15*r+12*s+22*w s T+4*((s+1)*t)+25 := by
  unfold R E F H EvenWalkMomentCertificates.height WeightedHistogramSyntax.height
    WalkFirstMomentTransport.W WalkFirstMomentTransport.R LocalWordHistogram.height WordMomentTransport.highHeight
    WalkFirstMomentTransport.w w q
  unfold WeightedHistogramSyntax.height
  omega

end MlkPsim.LK.WalkTerminalVariance
