import MlkPsim.TerminalPairAssembly
import MlkPsim.EvenWalkMomentCertificates

/-! Closed terminal variance for the original lazy walk. The boundary and cut
remain their original two-row counters; all moment words are the existing
binary words. No graph-specific LK premise is supplied by the caller. -/
namespace MlkPsim.LK.WalkTerminalVariance
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open WalkFirstMomentRecurrence (w H first second)

def q (s t : Nat) := (s+1)*t
def E (r s T : Nat) := 1+2*EvenWalkMomentCertificates.height r s (s+1) T
def F (r s T t : Nat) := WalkFirstMomentTransport.W r s (s+1) T t
def R (r s T t : Nat) := E r s T+F r s T t+H r s T+r+2*q s t+1
def U (r s T t : Nat) := 1+2*R r s T t

def pairs (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Nat → Pair
  | 0 => counter r S
  | 1 => EvenWalkHistogramCertificates.boundary r (s+1) t (LazyDyadicGraph.graph r s g) S
  | 2 => (first r s T t g S,[])
  | 3 => (second r s T t g S,[])
  | 4 => (WalkMomentCertificates.word r s T t 1 g S,[])
  | 5 => EvenWalkHistogramCertificates.mass r (s+1) t S
  | 6 => counter (r+q s t) (PortReplicationCertificates.ports r (q s t) S)
  | _ => ([],[])

theorem zero_exact (r q : Nat) :
    counter ((r+q)+q) (CountPartitionCertificates.zero ((r+q)+q))=TerminalPairAssembly.zero r q := by
  unfold PermutationCounting.counter TerminalPairAssembly.zero
  congr 1
  funext i
  simp [extend,CountPartitionCertificates.zero]

theorem widths (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    TerminalPairAssembly.Widths r (q s t) (E r s T) (F r s T t) (H r s T) (U r s T t) (pairs r s T t g S) := by
  have he : 1+2*((r+q s t)+q s t)≤E r s T := by
    have h := EvenWalkHistogramCertificates.height_le r (s+1) T t ht
    have h' := EvenWalkMomentCertificates.height_le r s (s+1) T
    unfold q E; omega
  have hm := EvenWalkMomentCertificates.widths r s (s+1) T t ht (LazyDyadicGraph.graph r s g) S
  have hw : 1+2*EvenWalkHistogramCertificates.height r (s+1) T≤E r s T := by
    have h := EvenWalkMomentCertificates.height_le r s (s+1) T; unfold E; omega
  have hh : (second r s T t g S).length≤E r s T :=
    (WeightedHistogramSyntax.word_width r s (w s T) _ _).1
  have hf := (WalkFirstMomentTransport.widths r s (s+1) T t (LazyDyadicGraph.graph r s g) g S).2.2.1.1
  refine ⟨?_,counter_width r S,counter_width _ _,counter_width _ _,
    CounterPaddingStructure.width_mono _ hw hm.1,hh,CounterPaddingStructure.width_mono _ he (counter_width _ _),he,hf,
    (WalkFirstMomentTransport.width_le r s (s+1) T t).2.2,?_,?_⟩
  · intro k
    have huH : H r s T≤U r s T t := by unfold U R; omega
    have huE : E r s T≤U r s T t := by unfold U R; omega
    cases k with
    | zero => exact CounterPaddingStructure.width_mono _ (by unfold U R; omega) (counter_width r S)
    | succ k => cases k with
      | zero => exact CounterPaddingStructure.width_mono _ (Nat.le_trans hw huE) hm.1
      | succ k => cases k with
        | zero => exact ⟨Nat.le_trans (Nat.le_of_eq (WalkFirstMomentRecurrence.first_length _ _ _ _ _ _)) huH,Nat.zero_le _⟩
        | succ k => cases k with
          | zero => exact ⟨Nat.le_trans hh huE,Nat.zero_le _⟩
          | succ k => cases k with
            | zero => exact ⟨Nat.le_trans (Nat.le_of_eq (WalkMomentCertificates.word_length _ _ _ _ _ _ _)) huH,Nat.zero_le _⟩
            | succ k => cases k with
              | zero => exact CounterPaddingStructure.width_mono _ (Nat.le_trans he huE) (counter_width _ _)
              | succ k => cases k with
                | zero => exact CounterPaddingStructure.width_mono _ (by unfold U R; omega) (counter_width _ _)
                | succ k => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · intro k hk
    rcases hk with rfl | rfl | rfl
    · exact Nat.le_of_eq (WalkFirstMomentRecurrence.first_length _ _ _ _ _ _)
    · exact WalkFirstMomentRecurrence.summary_length r s T t 3 g S
    · exact Nat.le_of_eq (WalkMomentCertificates.word_length _ _ _ _ _ _ _)
  · unfold H; omega

theorem variance_exact (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    TerminalPairAssembly.variance r (H r s T) (pairs r s T t g S)=
      FixedVertexVariance.target r s (w s T) (GraphHistogramPacking.input r s (w s T) g (WalkMomentCertificates.labels r s T t g S)) := by
  have hv : FixedVertexVariance.V r s (w s T)=H r s T := (WalkVarianceCheck.height_exact r s T).symm
  unfold TerminalPairAssembly.variance FixedVertexVariance.target
  simp only [hv]
  congr 1
  apply SummaryPackingSyntax.pack_congr
  intro k hk
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  all_goals simp only [FixedVertexVariance.words,hv] <;> rfl

def sources (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (k : Nat) (hk : k∈List.range 5) :
    Proof [] [TerminalPairAssembly.source r (q s t) (E r s T) (F r s T t) (H r s T) (U r s T t)
      (pairs r s T t g S) (widths r s T t ht g S) k] :=
  if h0 : k=0 then by
    subst k
    exact DAG.castProof rfl (by
      simp only [TerminalPairAssembly.source,↓reduceIte]
      unfold EvenWalkMomentCertificates.formula
      rw [show EvenWalkHistogramCertificates.zero r (s+1) t=TerminalPairAssembly.zero r (q s t) from zero_exact r (q s t)]
      rfl) (EvenWalkMomentCertificates.prove r s (s+1) T t ht (LazyDyadicGraph.graph r s g) g S)
  else if h1 : k=1 then by
    subst k
    exact WalkFirstMomentTransport.lazyMassProof r s T t ht g S
  else if h2 : k=2 then by
    subst k
    exact DAG.castProof rfl (by change [_]=[TerminalPairAssembly.variance r (H r s T) (pairs r s T t g S)]; rw [variance_exact])
      (FixedVertexVariance.prove r s (w s T) g (WalkMomentCertificates.labels r s T t g S) (WalkLabelWords.padded_length _ _ _ _ _))
  else if h3 : k=3 then by
    subst k
    exact PortReplicationCertificates.prove r (q s t) S
  else by
    have h4 : k=4 := by simp only [List.mem_range] at hk; omega
    subst k
    exact PortReplicationCertificates.prove (r+q s t) (q s t) (PortReplicationCertificates.ports r (q s t) S)

def formula (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  TerminalPairAssembly.target r (q s t) (U r s T t) (pairs r s T t g S)
def prove (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Proof [] [formula r s T t g S] :=
  TerminalPairAssembly.proveFromSources r (q s t) (E r s T) (F r s T t) (H r s T) (U r s T t)
    (pairs r s T t g S) (widths r s T t ht g S) (sources r s T t ht g S)

theorem formula_eval (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Nat → Bool) :
    (formula r s T t g S).beval v=true ↔
      2^r*pairValue v (EvenWalkHistogramCertificates.boundary r (s+1) t (LazyDyadicGraph.graph r s g) S)+
        value v (WalkMomentCertificates.word r s T t 1 g S)=
      (2^((s+1)*t))^2*Network.Counting.count (fun u => (S u).beval v)*(2^r-Network.Counting.count (fun u => (S u).beval v)) := by
  rw [formula,TerminalPairAssembly.target_eval _ _ _ _ (widths r s T t ht g S).all]
  change _ ↔ 2^r*pairValue v (pairs r s T t g S 1)+value v (pairs r s T t g S 4).1=_
  rw [show pairs r s T t g S 0=counter r S from rfl,FiniteCounting.counter_value]
  rfl

theorem graph_eval (r s T t : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r) (v : Nat → Bool) :
    (formula r s T t g S).beval v=true ↔
      2^r*((LazyDyadicGraph.graph r s g).power (2*t)).boundary (fun u => (S u).beval v)+
        RotationGraph.variance (g.lazyGraph.iterateStep t (fun u => Network.Counting.bit ((S u).beval v)))=
      (2*2^s)^(2*t)*Network.Counting.count (fun u => (S u).beval v)*(2^r-Network.Counting.count (fun u => (S u).beval v)) := by
  rw [formula_eval r s T t ht g S v,WalkMomentCertificates.variance_value r s T t ht]
  unfold EvenWalkHistogramCertificates.boundary
  rw [CanonicalEvenWalkCertificates.canonical_value,EvenWalkCertificates.halfWalk_boundary_value]
  have he : (2^((s+1)*t))^2=(2*2^s)^(2*t) := by
    rw [LazyDyadicGraph.degree_eq,←Nat.pow_mul,←Nat.pow_mul]
    congr 1
    ac_rfl
  rw [he]

end MlkPsim.LK.WalkTerminalVariance
