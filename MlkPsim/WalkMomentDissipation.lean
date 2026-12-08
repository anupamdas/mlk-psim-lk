import MlkPsim.FourCounterOrderTransport
import MlkPsim.EdgeEnergyTransportBounds
import MlkPsim.NextMomentBounds
import MlkPsim.NeighborMomentBounds
import MlkPsim.SeparatedLazyDissipation

/-! Closed lazy-walk dissipation on the original moment and energy words.
All four representation transports are composed into the original inequality. -/
namespace MlkPsim.LK.WalkMomentDissipation
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open LocalNextMoment (w)

def A (r s T : Nat) := 1+2*(LocalLazyDissipation.height s (w s T)+r)
def e (r s T : Nat) : Nat → Nat
  | 0 => NextMomentTransport.W r s T
  | 1 => EdgeEnergyTransport.W r s (w s T)
  | 2 => CenterMomentTransport.W r s (w s T)
  | _ => NeighborMomentTransport.W r s (w s T)
def R (r s T : Nat) := LocalLazyDissipation.height s (w s T)+r+
  NextMomentTransport.R r s T+EdgeEnergyTransport.finalHeight r s (w s T)+
  CenterMomentTransport.finalHeight r s (w s T)+NeighborMomentTransport.R r s (w s T)+4
def U (r s T : Nat) := 1+2*R r s T

def pairs (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Nat → Pair
  | 0 => GraphDissipationSplit.part true true r s (w s T) g (WalkMomentCertificates.labels r s T t g S)
  | 1 => GraphDissipationSplit.part true false r s (w s T) g (WalkMomentCertificates.labels r s T t g S)
  | 2 => GraphDissipationSplit.part false true r s (w s T) g (WalkMomentCertificates.labels r s T t g S)
  | 3 => GraphDissipationSplit.part false false r s (w s T) g (WalkMomentCertificates.labels r s T t g S)
  | 4 => NextMomentTransport.moment r s T t g S
  | 5 => DyadicScale.pair s (EdgeEnergyTransport.moment r s (w s T) g (WalkMomentCertificates.labels r s T t g S))
  | 6 => NeighborMomentTransport.moment r s (w s T) g (WalkMomentCertificates.labels r s T t g S)
  | 7 => NeighborMomentTransport.moment r s (w s T) g (WalkMomentCertificates.labels r s T t g S)
  | _ => ([],[])

theorem width_le (r s T : Nat) : A r s T≤U r s T ∧ ∀k, k<4 → A r s T≤e r s T k ∧ e r s T k≤U r s T := by
  have hs : A r s T≤U r s T := by unfold A U R; omega
  refine ⟨hs,?_⟩
  intro k hk
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  all_goals simp only [e]
  all_goals simp only [A,U,R,NextMomentTransport.W,NextMomentTransport.R,EdgeEnergyTransport.W,EdgeEnergyTransport.finalHeight,CenterMomentTransport.W,CenterMomentTransport.finalHeight,NeighborMomentTransport.W,NeighborMomentTransport.R]
  all_goals omega

theorem widths (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    FourCounterOrderTransport.Widths (A r s T) (U r s T) (e r s T) (pairs r s T t g S) := by
  have hs (k : Nat) (hk : k<4) : PairWidth (pairs r s T t g S k) (A r s T) := by
    have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    all_goals exact GraphDissipationSplit.part_width _ _ _ _ _ _ _
  have ht (k : Nat) (hk : k<4) : PairWidth (pairs r s T t g S (k+4)) (e r s T k) := by
    have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact (NextMomentTransport.widths r s T t g S).2.2
    · exact (EdgeEnergyTransport.final_widths r s (w s T) g (WalkMomentCertificates.labels r s T t g S)).2.2
    · exact (CenterMomentTransport.final_widths r s (w s T) g (WalkMomentCertificates.labels r s T t g S)).2.2
    · exact NeighborMomentTransport.moment_width _ _ _ _ _
  refine ⟨?_,hs,fun k hk => CounterPaddingStructure.width_mono _ ((width_le r s T).2 k hk).1 (hs k hk),ht⟩
  intro k
  by_cases hk : k<4
  · exact CounterPaddingStructure.width_mono _ (width_le r s T).1 (hs k hk)
  · by_cases hk8 : k<8
    · have hj : k-4<4 := by omega
      have hh := CounterPaddingStructure.width_mono _ ((width_le r s T).2 (k-4) hj).2 (ht (k-4) hj)
      simpa only [Nat.sub_add_cancel (by omega : 4≤k)] using hh
    · have hc : k=(k-8)+8 := by omega
      rw [hc]
      change PairWidth ([],[]) _
      constructor <;> exact Nat.zero_le _

def certificates (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) : List CertificateBatch.Certificate :=
  [⟨NextMomentTransport.formula r s T t g S,NextMomentTransport.prove r s T t ht g S⟩,
   ⟨EdgeEnergyTransport.formula r s (w s T) g (WalkMomentCertificates.labels r s T t g S),EdgeEnergyTransport.walkProve r s T t g S⟩,
   ⟨CenterMomentTransport.formula r s (w s T) g (WalkMomentCertificates.labels r s T t g S),CenterMomentTransport.walkProve r s T t g S⟩,
   ⟨NeighborMomentTransport.formula r s (w s T) g (WalkMomentCertificates.labels r s T t g S),NeighborMomentTransport.walkProve r s T t g S⟩,
   ⟨SeparatedLazyDissipation.formula r s (w s T) g (WalkMomentCertificates.labels r s T t g S),SeparatedLazyDissipation.walkProve r s T t g S⟩]

def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  FourCounterOrderTransport.conclusion (U r s T) (pairs r s T t g S)
def rule (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  FourCounterOrderTransport.rule (A r s T) (U r s T) (e r s T) (pairs r s T t g S) (widths r s T t g S)
def prove (r s T t : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s T t g S] :=
  (rule r s T t g S).applyClosed (CertificateBatch.prove (certificates r s T t ht g S))

theorem formula_eval (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (b : Nat → Bool) :
    (formula r s T t g S).beval b=true ↔
      value b (EvenWalkMomentCertificates.word r s (s+1) T (t+1) (LazyDyadicGraph.graph r s g) g S)+
        2^s*value b (WalkMomentCertificates.word r s T t 2 g S)≤
      (2*2^s)^2*value b (EvenWalkMomentCertificates.word r s (s+1) T t (LazyDyadicGraph.graph r s g) g S) := by
  rw [formula,FourCounterOrderTransport.conclusion,SplitOrderTransport.sumLe_eval _ _ _ _ _ b
    ((widths r s T t g S).all 4) ((widths r s T t g S).all 5)
    ((widths r s T t g S).all 6) ((widths r s T t g S).all 7)]
  simp only [pairs,NeighborMomentTransport.moment,DyadicScale.pair_value,←LocalCenterSquare.factor]
  have he (d x : Nat) : (2*d)*d*x+(2*d)*d*x=(2*d)^2*x := by
    simp only [Nat.pow_two,Nat.two_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  change _+2^s*value b (WalkMomentCertificates.word r s T t 2 g S)≤
    (2*2^s)*2^s*value b (EvenWalkMomentCertificates.word r s (s+1) T t (LazyDyadicGraph.graph r s g) g S)+
    (2*2^s)*2^s*value b (EvenWalkMomentCertificates.word r s (s+1) T t (LazyDyadicGraph.graph r s g) g S) ↔ _
  rw [he]
  rfl
end MlkPsim.LK.WalkMomentDissipation
