import MlkPsim.PoweringAssemblyRule
import MlkPsim.WalkCenteredDissipation

/-! Assemble the actual walk certificates into the original expansion
formula of the canonical powered lazy graph. Only original graph-expansion
certificates remain transformer inputs. -/
namespace MlkPsim.LK.WalkPoweringAssembly
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting Expander
open PoweringAssemblySyntax (steps slot)
open WalkFirstMomentRecurrence (w H first second)

def A (r s a : Nat) := WalkTerminalVariance.U r s (steps a) (steps a)
def D (r s a t : Nat) := WalkFirstMomentRecurrence.W r s (steps a) t
def R (r s a : Nat) := WalkTerminalVariance.R r s (steps a) (steps a)+
  WalkFirstMomentRecurrence.R r s (steps a) (steps a)+H r s (steps a)+r+(s+1)*(steps a+steps a)+1
def U (r s a : Nat) := 1+2*R r s a

def timeWord (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Nat → Word
  | 0 => WalkMomentCertificates.word r s T t 0 g S
  | 1 => first r s T t g S
  | 2 => second r s T t g S
  | 3 => WalkMomentCertificates.word r s T t 1 g S
  | _ => WalkMomentCertificates.word r s T t 2 g S

def pairs (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (k : Nat) : Pair :=
  if k=0 then counter r S
  else if k=1 then WalkTerminalVariance.pairs r s (steps a) (steps a) g S 1
  else if k=2 then WalkTerminalVariance.pairs r s (steps a) (steps a) g S 5
  else if k=3 then WalkTerminalVariance.pairs r s (steps a) (steps a) g S 6
  else if (k-4)/5≤steps a then (timeWord r s (steps a) ((k-4)/5) g S ((k-4)%5),[]) else ([],[])

theorem slot_pair (r s a t k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (ht : t≤steps a) (hk : k<5) :
    pairs r s a g S (slot t k)=(timeWord r s (steps a) t g S k,[]) := by
  have h0 : slot t k≠0 := by unfold slot; omega
  have h1 : slot t k≠1 := by unfold slot; omega
  have h2 : slot t k≠2 := by unfold slot; omega
  have h3 : slot t k≠3 := by unfold slot; omega
  have hd : (slot t k-4)/5=t := by unfold slot; omega
  have hm : (slot t k-4)%5=k := by unfold slot; omega
  simp only [pairs,h0,h1,h2,h3,hd,hm,ht,↓reduceIte]
theorem slot_word (r s a t k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (ht : t≤steps a) (hk : k<5) :
    PoweringAssemblySyntax.word (pairs r s a g S) t k=timeWord r s (steps a) t g S k := by
  rw [PoweringAssemblySyntax.word,slot_pair r s a t k g S ht hk]

theorem timeWord_length (r s T t k : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (timeWord r s T t g S k).length≤H r s T := by
  cases k with
  | zero => exact Nat.le_of_eq (WalkMomentCertificates.word_length _ _ _ _ _ _ _)
  | succ k => cases k with
    | zero => exact Nat.le_of_eq (WalkFirstMomentRecurrence.first_length _ _ _ _ _ _)
    | succ k => cases k with
      | zero => exact WalkFirstMomentRecurrence.summary_length r s T t 3 g S
      | succ k => cases k <;> exact Nat.le_of_eq (WalkMomentCertificates.word_length _ _ _ _ _ _ _)

theorem terminalPairs_exact (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PoweringAssemblySyntax.terminalPairs (steps a) (pairs r s a g S)=WalkTerminalVariance.pairs r s (steps a) (steps a) g S := by
  funext k
  have h (j) (hj : j<5) := slot_pair r s a (steps a) j g S (Nat.le_refl _) hj
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ 7≤k := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
  · rfl
  · rfl
  · simpa only [PoweringAssemblySyntax.terminalPairs,PoweringAssemblySyntax.terminalIndex,show (2:Nat)<7 by decide,↓reduceIte] using h 1 (by decide)
  · simpa only [PoweringAssemblySyntax.terminalPairs,PoweringAssemblySyntax.terminalIndex,show (3:Nat)<7 by decide,↓reduceIte] using h 2 (by decide)
  · simpa only [PoweringAssemblySyntax.terminalPairs,PoweringAssemblySyntax.terminalIndex,show (4:Nat)<7 by decide,↓reduceIte] using h 3 (by decide)
  · rfl
  · rfl
  · rw [show k=(k-7)+7 by omega]
    simp only [PoweringAssemblySyntax.terminalPairs,show ¬(k-7+7)<7 by omega,↓reduceIte]
    rfl

theorem centerWords_exact (r s a t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (ht : t<steps a) :
    PoweringAssemblySyntax.centerWords r (H r s (steps a)) t (pairs r s a g S)=WalkFirstMomentRecurrence.summary r s (steps a) t g S := by
  funext k
  have h (u j) (hu : u≤steps a) (hj : j<5) := slot_word r s a u j g S hu hj
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ 8≤k := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
  · rfl
  · exact h t 1 (by omega) (by decide)
  · exact h (t+1) 1 (by omega) (by decide)
  · exact h t 2 (by omega) (by decide)
  · exact h (t+1) 2 (by omega) (by decide)
  · exact h t 3 (by omega) (by decide)
  · exact h (t+1) 3 (by omega) (by decide)
  · exact h t 4 (by omega) (by decide)
  · rw [show k=(k-8)+8 by omega]; rfl

theorem widths (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PoweringAssemblySyntax.Widths r s a (H r s (steps a)) (A r s a) (U r s a) (D r s a) (pairs r s a g S) := by
  have ht := WalkTerminalVariance.widths r s (steps a) (steps a) (Nat.le_refl _) g S
  have hAU : A r s a≤U r s a := by unfold A U R WalkTerminalVariance.U; omega
  have hHU : H r s (steps a)≤U r s a := by unfold U R; omega
  refine ⟨?_,counter_width r S,?_,?_,?_,?_,?_,?_⟩
  · intro k
    unfold pairs
    split
    · exact CounterPaddingStructure.width_mono _ (by unfold U R; omega) (counter_width r S)
    · split
      · exact CounterPaddingStructure.width_mono _ hAU (ht.all 1)
      · split
        · exact CounterPaddingStructure.width_mono _ hAU (ht.all 5)
        · split
          · exact CounterPaddingStructure.width_mono _ hAU (ht.all 6)
          · split
            · exact ⟨Nat.le_trans (timeWord_length _ _ _ _ _ _ _) hHU,Nat.zero_le _⟩
            · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact counter_width _ _
  · intro t ht k hk
    rw [slot_word r s a t k g S ht hk]
    exact timeWord_length _ _ _ _ _ _ _
  · unfold H; omega
  · unfold H; omega
  · rw [terminalPairs_exact]; exact ht.all
  · intro t _
    unfold D WalkFirstMomentRecurrence.W WalkFirstMomentRecurrence.R
    omega

theorem initial_exact (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    PoweringAssemblySyntax.initial r (H r s (steps a)) (pairs r s a g S)=InitialVarianceCertificates.lazyFormula r s (steps a) g S := by
  have hh : InitialVarianceSyntax.width r s (w s (steps a))=H r s (steps a) := (WalkVarianceCheck.height_exact r s (steps a)).symm
  unfold InitialVarianceCertificates.lazyFormula InitialVarianceCertificates.formula InitialVarianceSyntax.target
  change _=ShortSummaryCertificates.formula (2*InitialVarianceSyntax.width r s (w s (steps a)))
    (HistogramSummaryPacking.pack (InitialVarianceSyntax.width r s (w s (steps a))) 2 (InitialVarianceSyntax.words r s (w s (steps a)) (InitialVarianceCertificates.pairs r s (w s (steps a)) g S))) _
  simp only [w] at hh ⊢
  rw [hh]
  unfold PoweringAssemblySyntax.initial
  congr 1
  apply SummaryPackingSyntax.pack_congr
  intro k hk
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with rfl | rfl
  · simp only [PoweringAssemblySyntax.initialWords,InitialVarianceSyntax.words,↓reduceIte,InitialVarianceSyntax.varianceWord,InitialVarianceCertificates.input_exact]
    rw [slot_word r s a 0 3 g S (Nat.zero_le _) (by decide)]
    rfl
  · simp only [PoweringAssemblySyntax.initialWords,InitialVarianceSyntax.words,show ¬(1:Nat)=0 by decide,↓reduceIte,
      InitialVarianceSyntax.cutWord,HistogramPairPacking.words,InitialVarianceCertificates.extra]
    rfl

theorem poincare_exact (r s a t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (ht : t≤steps a) :
    PoweringAssemblySyntax.poincare r s a (H r s (steps a)) t (pairs r s a g S)=FixedMassMomentCertificates.lazyFormula r s (steps a) t a g S := by
  have hh := (WalkVarianceCheck.height_exact r s (steps a)).symm
  unfold FixedMassMomentCertificates.lazyFormula FixedMassMomentCertificates.graphFormula FixedMassMomentCertificates.formula SummaryReencoding.target
  change _=ShortSummaryCertificates.formula (3*HistogramMomentWords.width (w s (steps a)) (HistogramMomentCertificates.graphWidth r s)) _ _
  unfold PoweringAssemblySyntax.poincare SummaryReencoding.output
  simp only [w] at hh ⊢
  rw [hh]
  congr 1
  apply SummaryPackingSyntax.pack_congr
  intro k hk
  have hc : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [show (if (0:Nat)=0 then 0 else if (0:Nat)=1 then 3 else 4)=0 from rfl,slot_word r s a t 0 g S ht (by decide)]
    rw [←hh]; rfl
  · rw [show (if (1:Nat)=0 then 0 else if (1:Nat)=1 then 3 else 4)=3 from rfl,slot_word r s a t 3 g S ht (by decide)]
    rw [←hh]; rfl
  · rw [show (if (2:Nat)=0 then 0 else if (2:Nat)=1 then 3 else 4)=4 from rfl,slot_word r s a t 4 g S ht (by decide)]
    rw [←hh]; rfl

def SourceProofs (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  (t : Nat) → t<steps a → WalkMomentCertificates.SourceProofs r s (steps a) t a g S

def sources (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) (e : SourceProofs r s a g S)
    (k : Nat) (hk : k∈List.range (PoweringAssemblySyntax.checks a)) :
    Proof [] [PoweringAssemblySyntax.source r s a (H r s (steps a)) (A r s a) (D r s a) (pairs r s a g S) k] :=
  if h0 : k=0 then by
    subst k
    exact DAG.castProof rfl (by change [_]=[PoweringAssemblySyntax.initial r (H r s (steps a)) (pairs r s a g S)]; rw [initial_exact])
      (InitialVarianceCertificates.lazyProve r s (steps a) g S)
  else if h1 : k=1 then by
    subst k
    exact DAG.castProof rfl (by
      change [_]=[PoweringAssemblySyntax.terminal r s a (A r s a) (pairs r s a g S)]
      rw [PoweringAssemblySyntax.terminal,terminalPairs_exact]; rfl)
      (WalkTerminalVariance.prove r s (steps a) (steps a) (Nat.le_refl _) g S)
  else if ht : k<2+steps a then by
    have hi : k-2<steps a := by omega
    exact DAG.castProof rfl (by
      simp only [PoweringAssemblySyntax.source,h0,h1,ht,↓reduceIte]
      rw [poincare_exact r s a (k-2) g S (by omega)])
      (FixedMassMomentCertificates.lazyProve r s (steps a) (k-2) a g S (e (k-2) hi))
  else by
    have hi : k-(2+steps a)<steps a := by simp only [List.mem_range,PoweringAssemblySyntax.checks] at hk; omega
    exact DAG.castProof rfl (by
      simp only [PoweringAssemblySyntax.source,h0,h1,ht,↓reduceIte,PoweringAssemblySyntax.centered]
      rw [centerWords_exact r s a _ g S hi]; rfl)
      (WalkCenteredDissipation.prove r s (steps a) (k-(2+steps a)) (by omega) g S)

def graph (r s a : Nat) (g : RotationGraph (2^r) (2^s)) :=
  WalkMassCertificates.dyadicPower (s+1) (steps a+steps a) (LazyDyadicGraph.graph r s g)
def formula (r s a : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  EdgeExpansionEncoding.formula r ((s+1)*(steps a+steps a)) (graph r s a g) 4 S
def prove (r s a : Nat) (ha : 1≤a) (g : RotationGraph (2^r) (2^s)) (S : Family r) (e : SourceProofs r s a g S) :
    Proof [] [formula r s a g S] :=
  PoweringAssemblySyntax.proveFromSources r s a (H r s (steps a)) (A r s a) (U r s a) (D r s a) (pairs r s a g S)
    (widths r s a g S) ha (sources r s a g S e)

end MlkPsim.LK.WalkPoweringAssembly
