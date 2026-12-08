import MlkPsim.WalkMomentDissipation

namespace MlkPsim.LK.WalkMomentDissipation
open CarrySave BalancedCarrySave PermutationCounting Expander
open LocalNextMoment (w)
def labelBound (s T K : Nat) := WalkLabelWords.wordBound (s+1) T K
def commonBound (r s T K : Nat) := NextMomentTransport.commonBound r s T K+
  EdgeEnergyTransport.commonBound r s (w s T) (labelBound s T K)+
  CenterMomentTransport.commonBound r s (w s T) (labelBound s T K)+1

theorem commonBound_pos (r s T K : Nat) : 1≤commonBound r s T K := by unfold commonBound; omega

theorem bounded (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : ∀k, PairBounded (pairs r s T t g S k) (commonBound r s T K) := by
  have hp := WalkLabelWords.wordBound_pos (s+1) T K hK
  have hf := WalkLabelWords.padded_bounded (s+1) T t K (by omega : t≤T) (LazyDyadicGraph.graph r s g) S hK hS
  have hn := NextMomentTransport.bounded r s T t K ht g S hK hS
  have he := EdgeEnergyTransport.bounded r s (w s T) (labelBound s T K) g (WalkMomentCertificates.labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) hp hf
  have hc := CenterMomentTransport.bounded r s (w s T) (labelBound s T K) g (WalkMomentCertificates.labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) hp hf
  have mn : NextMomentTransport.commonBound r s T K≤commonBound r s T K := by unfold commonBound; omega
  have me : EdgeEnergyTransport.commonBound r s (w s T) (labelBound s T K)≤commonBound r s T K := by unfold commonBound; omega
  have mc : CenterMomentTransport.commonBound r s (w s T) (labelBound s T K)≤commonBound r s T K := by unfold commonBound; omega
  have ms : (2^r)^10*(LocalLazyDissipation.leafCoefficient s (w s T)*labelBound s T K)≤commonBound r s T K := by
    have hh : (2^r)^10*(LocalLazyDissipation.leafCoefficient s (w s T)*labelBound s T K)≤NextMomentTransport.commonBound r s T K := by
      unfold NextMomentTransport.commonBound NextMomentTransport.sourceBound labelBound NextMomentTransport.labelBound; omega
    exact Nat.le_trans hh mn
  have lift {p : Pair} {M : Nat} (hm : M≤commonBound r s T K) (hb : PairBounded p M) : PairBounded p (commonBound r s T K) :=
    ⟨bounded_mono _ hm hb.1,bounded_mono _ hm hb.2⟩
  intro k
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ 8≤k := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
  · exact lift ms (GraphDissipationSplit.part_bounded true true _ _ _ _ g _ hp hf)
  · exact lift ms (GraphDissipationSplit.part_bounded true false _ _ _ _ g _ hp hf)
  · exact lift ms (GraphDissipationSplit.part_bounded false true _ _ _ _ g _ hp hf)
  · exact lift ms (GraphDissipationSplit.part_bounded false false _ _ _ _ g _ hp hf)
  · exact lift mn hn.2.2
  · exact DyadicScale.bounded s _ _ (commonBound_pos _ _ _ _) (lift me he.2.2)
  · exact DyadicScale.bounded (LocalCenterSquare.shift s) _ _ (commonBound_pos _ _ _ _) (lift mc hc.2.2)
  · exact DyadicScale.bounded (LocalCenterSquare.shift s) _ _ (commonBound_pos _ _ _ _) (lift mc hc.2.2)
  · have h : k=(k-8)+8 := by omega
    rw [h]
    change PairBounded ([],[]) _
    constructor <;> intro F hF <;> cases hF

def certificateBudget (r s T K : Nat) := NextMomentTransport.powerBudget r s T K+
  EdgeEnergyTransport.powerBudget r s (w s T) (labelBound s T K)+
  CenterMomentTransport.powerBudget r s (w s T) (labelBound s T K)+
  NeighborMomentTransport.powerBudget r s (w s T) (labelBound s T K)+
  SeparatedLazyDissipation.walkCoefficient s T*(2^r)^85*K

theorem certificates_bounded (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) :
    ∀c, c∈certificates r s T t ht g S → c.proof.symbols≤certificateBudget r s T K := by
  have hp := WalkLabelWords.wordBound_pos (s+1) T K hK
  have hf := WalkLabelWords.padded_bounded (s+1) T t K (by omega : t≤T) (LazyDyadicGraph.graph r s g) S hK hS
  have h0 := NextMomentTransport.prove_symbols_power r s T t K ht g S hK hS
  have h1 := EdgeEnergyTransport.prove_symbols_power r s (w s T) (labelBound s T K) g (WalkMomentCertificates.labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) hp hf
  have h2 := CenterMomentTransport.prove_symbols_power r s (w s T) (labelBound s T K) g (WalkMomentCertificates.labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) hp hf
  have h3 := NeighborMomentTransport.prove_symbols_power r s (w s T) (labelBound s T K) g (WalkMomentCertificates.labels r s T t g S)
    (WalkLabelWords.padded_length _ _ _ _ _) hp hf
  have h4 := SeparatedLazyDissipation.walkProve_symbols r s T t K (by omega) g S hK hS
  intro c hc
  simp only [certificates,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals unfold certificateBudget
  · omega
  · exact Nat.le_trans h1 (by omega)
  · exact Nat.le_trans h2 (by omega)
  · exact Nat.le_trans h3 (by omega)
  · omega

def ruleBudget (r s T K : Nat) := 2^90*(2^R r s T)^74*commonBound r s T K
def budget (r s T K : Nat) := 35*certificateBudget r s T K+42+3*ruleBudget r s T K

theorem rule_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (rule r s T t g S).symbols≤ruleBudget r s T K := by
  have h := FourCounterOrderTransport.rule_symbols (A r s T) (U r s T) (commonBound r s T K) (e r s T) (pairs r s T t g S)
    (widths r s T t g S) (width_le r s T).1 (fun k hk => ((width_le r s T).2 k hk).2)
    (commonBound_pos _ _ _ _) (bounded r s T t K ht g S hK hS)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (FourCounterOrderTransport.proofBudget_polynomial (R r s T)))

theorem prove_symbols (r s T t K : Nat) (ht : t+1≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : (prove r s T t ht g S).symbols≤budget r s T K := by
  have hb := certificates_bounded r s T t K ht g S hK hS
  have hc := CertificateBatch.prove_symbols_bounded (certificates r s T t ht g S) (certificateBudget r s T K) (certificateBudget r s T K)
    hb (fun c hc => Nat.le_trans c.formula_le_symbols (hb c hc))
  have hr := rule_symbols r s T t K ht g S hK hS
  have h := SumEqualityWidth.applyClosed_symbols_le (rule r s T t g S) (CertificateBatch.prove (certificates r s T t ht g S))
  change (prove r s T t ht g S).symbols≤_ at h
  have hlen : (certificates r s T t ht g S).length=5 := rfl
  rw [hlen] at hc
  unfold budget
  omega
end MlkPsim.LK.WalkMomentDissipation
