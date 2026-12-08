import MlkPsim.CoverEmbeddingCertificates
import MlkPsim.FiniteVertexIterationSubstitution
import MlkPsim.HalverNumericCertificates
import MlkPsim.HalverRounding

namespace MlkPsim.LK.FiniteIterationHalverRule
open CarrySave BalancedCarrySave CountingEquality PermutationCounting
open BalancedCountingCertificates HistogramSummaryPacking

def V (r : Nat) := 1+2*(r+1)
def A (r s : Nat) := FiniteVertexIterationSyntax.W r s+V r
def Widths (r s : Nat) (P : Nat → Pair) := FiniteVertexIterationSyntax.Widths r s P

def target (r a q k : Nat) (P : Nat → Pair) :=
  HalverNumericCertificates.expansion (V r) q k (P 0) (P (8*FiniteVertexIterationSyntax.time a q))
def template (r s n a q k : Nat) (P : Nat → Pair) :=
  implies (FiniteVertexIterationSyntax.target r s n a q k (HistogramPairProxy.proxy (A r s) P))
    (target r a q k (HistogramPairProxy.proxy (A r s) P))
theorem proxy_widths (r s : Nat) (P : Nat → Pair) (hp : Widths r s P) :
    FiniteVertexIterationSyntax.Widths r s (HistogramPairProxy.proxy (A r s) P) :=
  fun i => HistogramPairProxy.width _ _ _ _ (hp i)
theorem wide_widths (r s : Nat) (P : Nat → Pair) (hp : Widths r s P) : ∀i, PairWidth (P i) (A r s) :=
  fun i => CounterPaddingStructure.width_mono _ (by unfold A; omega) (hp i)
theorem template_valid (r s n a q k : Nat) (hq : 1≤q) (hk : k≤n) (P : Nat → Pair) (hp : Widths r s P)
    (h0 : PairWidth (P 0) (V r)) (hT : PairWidth (P (8*FiniteVertexIterationSyntax.time a q)) (V r)) (v) :
    (template r s n a q k P).beval v=true := by
  have hm (h : (FiniteVertexIterationSyntax.target r s n a q k (HistogramPairProxy.proxy (A r s) P)).beval v=true) :
      (target r a q k (HistogramPairProxy.proxy (A r s) P)).beval v=true := by
    rw [FiniteVertexIterationSyntax.target_eval _ _ _ _ _ _ _ (proxy_widths r s P hp) v] at h
    rw [target,HalverNumericCertificates.expansion_eval _ _ _ _ _ v
      (HistogramPairProxy.width _ _ _ _ h0) (HistogramPairProxy.width _ _ _ _ hT),
      Network.Bipartite.Halver.excess_iff q k _ hq,Network.Bipartite.Halver.expansion_cutoff_iff q k _ hq]
    exact h hk
  cases hx : (FiniteVertexIterationSyntax.target r s n a q k (HistogramPairProxy.proxy (A r s) P)).beval v <;>
    simp_all [template,implies,Formula.beval]
theorem template_atoms (r s n a q k : Nat) (P : Nat → Pair) (hp : Widths r s P) :
    (template r s n a q k P).AllAtoms (fun i => i<(16*(FiniteVertexIterationSyntax.time a q+1))*A r s) := by
  have ha (i : Nat) (hi : i<8*(FiniteVertexIterationSyntax.time a q+1)) :=
    HistogramPairProxy.atoms (A r s) (8*(FiniteVertexIterationSyntax.time a q+1)) P i hi (wide_widths r s P hp i)
  have he : 2*(8*(FiniteVertexIterationSyntax.time a q+1))=16*(FiniteVertexIterationSyntax.time a q+1) := by omega
  rw [he] at ha
  constructor
  · apply BoundedMultiplication.select_atoms
    apply pad_allAtoms
    apply SummaryPackingSyntax.pack_atoms
    intro i hi
    unfold HistogramPairProxy.inputs; split
    · exact (ha (i/2) (by omega)).1
    · exact (ha (i/2) (by omega)).2
  · exact HalverNumericCertificates.expansion_atoms _ _ _ _ _ _ (ha 0 (by omega)) (ha _ (by omega))
theorem target_subst (σ : Nat → Formula) (r a q k : Nat) (P : Nat → Pair) :
    (target r a q k P).subst σ=target r a q k (fun i => substPair σ (P i)) :=
  HalverNumericCertificates.expansion_subst _ _ _ _ _ _

def templateProof (r s n a q k : Nat) (hq : 1≤q) (hk : k≤n) (P : Nat → Pair) (hp : Widths r s P)
    (h0 : PairWidth (P 0) (V r)) (hT : PairWidth (P (8*FiniteVertexIterationSyntax.time a q)) (V r)) : Proof [] [template r s n a q k P] :=
  tautology _ ((16*(FiniteVertexIterationSyntax.time a q+1))*A r s)
    (template_atoms r s n a q k P hp) (template_valid r s n a q k hq hk P hp h0 hT)
def templateRule (r s n a q k : Nat) (hq : 1≤q) (hk : k≤n) (P : Nat → Pair) (hp : Widths r s P)
    (h0 : PairWidth (P 0) (V r)) (hT : PairWidth (P (8*FiniteVertexIterationSyntax.time a q)) (V r)) :=
  useImp _ _ (templateProof r s n a q k hq hk P hp h0 hT)
def rule (r s n a q k : Nat) (hq : 1≤q) (hk : k≤n) (P : Nat → Pair) (hp : Widths r s P)
    (h0 : PairWidth (P 0) (V r)) (hT : PairWidth (P (8*FiniteVertexIterationSyntax.time a q)) (V r)) :
    Proof [FiniteVertexIterationSyntax.target r s n a q k P] [target r a q k P] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,FiniteVertexIterationSyntax.target_subst,
      HistogramPairProxy.subst_all _ P (wide_widths r s P hp)])
    (by simp only [List.map_cons,List.map_nil,target_subst,HistogramPairProxy.subst_all _ P (wide_widths r s P hp)])
    ((templateRule r s n a q k hq hk P hp h0 hT).subst (blockSubst (A r s) (HistogramPairProxy.inputs P)))

def formulaBudget (r s T : Nat) := 7*2^((16*(T+1))*FiniteVertexIterationSyntax.W r s)+
  2*((15*(V r+1)+1)*26^(V r+1))+4
def proofBudget (r s T : Nat) := truthBudget ((16*(T+1))*A r s) (formulaBudget r s T)+12*formulaBudget r s T

theorem template_size (r s n a q k : Nat) (P : Nat → Pair) :
    (template r s n a q k P).size≤formulaBudget r s (FiniteVertexIterationSyntax.time a q) := by
  let z := HistogramPairProxy.proxy (A r s) P
  have hb (i) : CarrySave.Bounded (HistogramPairProxy.inputs z i) 1 := by
    unfold HistogramPairProxy.inputs; split
    · exact (HistogramPairProxy.bounded (A r s) P _).1
    · exact (HistogramPairProxy.bounded (A r s) P _).2
  have hs := BoundedMultiplication.select_size
    (pad ((16*(FiniteVertexIterationSyntax.time a q+1))*FiniteVertexIterationSyntax.W r s)
      (pack (FiniteVertexIterationSyntax.W r s) (16*(FiniteVertexIterationSyntax.time a q+1)) (HistogramPairProxy.inputs z)))
    (FiniteVertexIterationSyntax.predicate r s n a q k) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (pack_bounded _ _ _ _ (by decide) (fun i _ => hb i)))
  simp only [pad_length,Nat.mul_one] at hs
  change (FiniteVertexIterationSyntax.target r s n a q k z).size≤_ at hs
  have ht := HalverNumericCertificates.expansion_size (V r) q k 1 _ _ (by decide)
    (HistogramPairProxy.bounded (A r s) P 0) (HistogramPairProxy.bounded (A r s) P (8*FiniteVertexIterationSyntax.time a q))
  simp only [Nat.mul_one] at ht
  change (target r a q k z).size≤_ at ht
  dsimp only [z] at hs ht
  simp only [template,implies,Formula.size]
  unfold formulaBudget
  omega

theorem rule_symbols (r s n a q k K : Nat) (hq : 1≤q) (hk : k≤n) (P : Nat → Pair) (hp : Widths r s P)
    (h0 : PairWidth (P 0) (V r)) (hT : PairWidth (P (8*FiniteVertexIterationSyntax.time a q)) (V r))
    (hK : 1≤K) (hP : ∀i, PairBounded (P i) K) :
    (rule r s n a q k hq hk P hp h0 hT).symbols≤K*proofBudget r s (FiniteVertexIterationSyntax.time a q) := by
  have hs := template_size r s n a q k P
  have ht := tautology_symbols _ _ _ (template_atoms r s n a q k P hp) (template_valid r s n a q k hq hk P hp h0 hT) hs
  have hu := useImp_symbols _ _ (templateProof r s n a q k hq hk P hp h0 hT)
  change (templateProof r s n a q k hq hk P hp h0 hT).symbols≤_ at ht
  change (templateRule r s n a q k hq hk P hp h0 hT).symbols≤_ at hu
  have hh : (FiniteVertexIterationSyntax.target r s n a q k (HistogramPairProxy.proxy (A r s) P)).size+
      (target r a q k (HistogramPairProxy.proxy (A r s) P)).size+1≤formulaBudget r s (FiniteVertexIterationSyntax.time a q) := by
    simp only [template,implies,Formula.size] at hs
    omega
  have hrule : (templateRule r s n a q k hq hk P hp h0 hT).symbols≤proofBudget r s (FiniteVertexIterationSyntax.time a q) :=
    Nat.le_trans hu (Nat.add_le_add ht (Nat.mul_le_mul_left 12 hh))
  simp only [rule,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded (A r s) K P hK hP) _) (Nat.mul_le_mul_left K hrule)

end MlkPsim.LK.FiniteIterationHalverRule
