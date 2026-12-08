import MlkPsim.WalkPoweringAssembly
import MlkPsim.PoweringAssemblyBounds
import MlkPsim.WalkTerminalBounds

/-! Full tree-size accounting for the powering transformer. All time steps,
original expansion calls, substituted leaves, and assembly cuts are charged. -/
namespace MlkPsim.LK.WalkPoweringAssembly
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open PoweringAssemblySyntax (steps)
open WalkFirstMomentRecurrence (w H)

def leafBound (r s a K : Nat) := WalkTerminalVariance.leafBound r s (steps a) (steps a) K

theorem timeWord_bounded (r s T t K : Nat) (ht : t≤T) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (k : Nat) :
    Bounded (timeWord r s T t g S k) (WalkFirstMomentRecurrence.wordBound r s T K) := by
  have hl := WalkLabelWords.wordBound_pos (s+1) T K hK
  have hi := GraphHistogramPacking.input_bounded r s (w s T) (WalkLabelWords.wordBound (s+1) T K)
    g (WalkMomentCertificates.labels r s T t g S) hl (WalkLabelWords.padded_bounded (s+1) T t K ht _ S hK hS)
  have hip := GraphHistogramPacking.inputBound_pos r s (w s T) (WalkLabelWords.wordBound (s+1) T K) hl
  have hm (j : Nat) : Bounded (WalkMomentCertificates.word r s T t j g S) (WalkFirstMomentRecurrence.wordBound r s T K) :=
    HistogramMomentWords.word_bounded _ _ j _ _ hip hi
  have hw (weight : Nat → Nat) : Bounded (WeightedMomentWords.graphWord r s (w s T) weight g (WalkMomentCertificates.labels r s T t g S)) (WalkFirstMomentRecurrence.wordBound r s T K) :=
    WeightedMomentWords.word_bounded _ _ _ weight _ hip hi
  cases k with
  | zero => exact hm 0
  | succ k => cases k with
    | zero => exact hw id
    | succ k => cases k with
      | zero => exact hw (fun i => i^2)
      | succ k => cases k <;> exact hm _

theorem bounded (r s a K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) : ∀k, PairBounded (pairs r s a g S k) (leafBound r s a K) := by
  have h := WalkTerminalVariance.bounded r s (steps a) (steps a) K (Nat.le_refl _) g S hK hS
  intro k
  unfold pairs
  split
  · exact h 0
  · split
    · exact h 1
    · split
      · exact h 5
      · split
        · exact h 6
        · split
          · rename_i ht
            exact ⟨bounded_mono _ (by unfold leafBound WalkTerminalVariance.leafBound; omega)
              (timeWord_bounded r s (steps a) _ K ht g S hK hS _),by intro f hf; cases hf⟩
          · exact ⟨(by intro f hf; cases hf),(by intro f hf; cases hf)⟩

theorem D_le (r s a t : Nat) (ht : t<steps a) : D r s a t≤U r s a := by
  have hh : WalkFirstMomentRecurrence.R r s (steps a) t≤WalkFirstMomentRecurrence.R r s (steps a) (steps a) := by
    rw [WalkFirstMomentRecurrence.R_affine,WalkFirstMomentRecurrence.R_affine]
    have hm := Nat.mul_le_mul_left (s+1) (show 2*t+1≤2*steps a+1 by omega)
    omega
  unfold D U R WalkFirstMomentRecurrence.W
  omega

def poincareBudget (r s a K E : Nat) := 3*WalkPoincareCertificates.sourceCoefficient (s+1) (steps a)*E+
  FixedMassMomentCertificates.lazyCoefficient s (steps a)*(2^(r+s))^(WalkMomentCertificates.exponent s (steps a))*K

def sourceBudget (r s a K E : Nat) :=
  InitialVarianceCertificates.budget r s (w s (steps a)) K (by unfold w WalkLabelWords.commonWidth; omega)+
  WalkTerminalVariance.budget r s (steps a) (steps a) K+
  poincareBudget r s a K E+WalkCenteredDissipation.horizonBudget r s (steps a) K

theorem sources_symbols (r s a K E : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (e : SourceProofs r s a g S)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (he : ∀t ht B, (e t ht B).symbols≤E)
    (k : Nat) (hk : k∈List.range (PoweringAssemblySyntax.checks a)) :
    (sources r s a g S e k hk).symbols≤sourceBudget r s a K E := by
  unfold sources
  split
  · rename_i h0
    subst k
    simp only [DAG.castProof_symbols]
    have h := InitialVarianceCertificates.lazyProve_symbols r s (steps a) K g S hK hS
    unfold sourceBudget w; omega
  · split
    · rename_i h0 h1
      subst k
      simp only [DAG.castProof_symbols]
      have h := WalkTerminalVariance.prove_symbols r s (steps a) (steps a) K (Nat.le_refl _) g S hK hS
      unfold sourceBudget; omega
    · split
      · rename_i h0 h1 ht
        simp only [DAG.castProof_symbols]
        have hi : k-2<steps a := by omega
        have h := FixedMassMomentCertificates.lazyProve_symbols r s (steps a) (k-2) a K E (by omega) g S (e (k-2) hi) hK hS (he (k-2) hi)
        unfold sourceBudget poincareBudget; omega
      · rename_i h0 h1 ht
        simp only [DAG.castProof_symbols]
        have hi : k-(2+steps a)+1≤steps a := by simp only [List.mem_range,PoweringAssemblySyntax.checks] at hk; omega
        have h := WalkCenteredDissipation.prove_symbols_horizon r s (steps a) (k-(2+steps a)) K hi g S hK hS
        unfold sourceBudget; omega

def budget (r s a K E : Nat) :=
  (PoweringAssemblySyntax.checks a+1)^2*(sourceBudget r s a K E+2)+
    3*(PoweringAssemblySyntax.polyCoefficient a*(2^R r s a)^(PoweringAssemblySyntax.polyDegree a)*leafBound r s a K)

theorem prove_symbols (r s a K E : Nat) (ha : 1≤a) (g : RotationGraph (2^r) (2^s)) (S : Family r) (e : SourceProofs r s a g S)
    (hK : 1≤K) (hS : ∀v, (S v).size≤K) (he : ∀t ht B, (e t ht B).symbols≤E) :
    (prove r s a ha g S e).symbols≤budget r s a K E :=
  PoweringAssemblySyntax.proveFromSources_symbols r s a (H r s (steps a)) (A r s a) (R r s a)
    (leafBound r s a K) (sourceBudget r s a K E) (D r s a) (pairs r s a g S) (widths r s a g S) ha
    (sources r s a g S e) (by unfold R; omega) (by unfold A WalkTerminalVariance.U R; omega)
    (D_le r s a) (by unfold R; omega) (by unfold leafBound WalkTerminalVariance.leafBound; omega)
    (bounded r s a K g S hK hS) (sources_symbols r s a K E g S e hK hS he)

theorem R_affine (r s a : Nat) : R r s a=31*r+25*s+42*w s (steps a)+8*((s+1)*steps a)+50 := by
  unfold R
  rw [WalkTerminalVariance.R_affine,WalkFirstMomentRecurrence.R_affine]
  unfold H
  have hm : s*(2*steps a)=2*(s*steps a) := by ac_rfl
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  omega

/-- Every original expansion call is charged, including tree duplication. -/
def inputCoefficient (s a : Nat) :=
  (PoweringAssemblySyntax.checks a+1)^2*(3*WalkPoincareCertificates.sourceCoefficient (s+1) (steps a))

theorem budget_split (r s a K E : Nat) :
    budget r s a K E=inputCoefficient s a*E+budget r s a K 0 := by
  unfold budget sourceBudget poincareBudget inputCoefficient
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc]
  omega

end MlkPsim.LK.WalkPoweringAssembly
