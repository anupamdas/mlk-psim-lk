import MlkPsim.FiniteVertexIterationRule

namespace MlkPsim.LK.FiniteVertexIterationSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open HistogramSummaryPacking BalancedCountingCertificates

def sourceBudget (W : Nat) := 7*2^(16*W)+eqBudget W
def formulaBudget (T W : Nat) := (2*T+1)*(sourceBudget W+1)+7*2^((16*(T+1))*W)+2
def proofBudget (T W : Nat) := truthBudget ((16*(T+1))*W) (formulaBudget T W)+12*formulaBudget T W

theorem source_size (r s n a q : Nat) (P : Nat → Pair) (k) :
    (source r s n a q (HistogramPairProxy.proxy (W r s) P) k).size≤sourceBudget (W r s) := by
  let z := HistogramPairProxy.proxy (W r s) P
  have hb (t j : Nat) : Bounded (HistogramPairProxy.inputs (row z t) j) 1 := by
    unfold HistogramPairProxy.inputs row; split
    · exact (HistogramPairProxy.bounded (W r s) P _).1
    · exact (HistogramPairProxy.bounded (W r s) P _).2
  unfold source
  split
  · rename_i ht
    have h := BoundedMultiplication.select_size
      (pad (16*W r s) (pack (W r s) 16 (HistogramPairProxy.inputs (row z k)))) (FiniteVertexGrowthSyntax.predicate r s n a) 1 (by decide)
      (pad_bounded _ _ _ (by decide) (pack_bounded _ _ _ _ (by decide) (fun j _ => hb k j)))
    simp only [pad_length,Nat.mul_one] at h
    change (FiniteVertexGrowthSyntax.target r s n a (row z k)).size≤_ at h
    dsimp only [z] at h
    unfold sourceBudget; omega
  · have h := pairEq_size (W r s) 1
      (z (8*(k-time a q)+5)) (z (8*((k-time a q)+1))) (by decide)
      (HistogramPairProxy.bounded (W r s) P (8*(k-time a q)+5))
      (HistogramPairProxy.bounded (W r s) P (8*((k-time a q)+1)))
    simp only [Nat.mul_one] at h
    change _≤eqBudget (W r s) at h
    dsimp only [z] at h
    unfold sourceBudget; omega

theorem template_size (r s n a q k : Nat) (P : Nat → Pair) :
    (template r s n a q k P).size≤formulaBudget (time a q) (W r s) := by
  let z := HistogramPairProxy.proxy (W r s) P
  have hs := SummaryConjunctionCertificates.conjunction_size (source r s n a q z) (List.range (2*time a q))
    (sourceBudget (W r s)) (fun j _ => source_size r s n a q P j)
  have hb (j) : Bounded (HistogramPairProxy.inputs z j) 1 := by
    unfold HistogramPairProxy.inputs; split
    · exact (HistogramPairProxy.bounded (W r s) P _).1
    · exact (HistogramPairProxy.bounded (W r s) P _).2
  have ht := BoundedMultiplication.select_size
    (pad ((16*(time a q+1))*W r s) (pack (W r s) (16*(time a q+1)) (HistogramPairProxy.inputs z))) (predicate r s n a q k) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (pack_bounded _ _ _ _ (by decide) (fun j _ => hb j)))
  simp only [pad_length,Nat.mul_one,List.length_range] at ht hs
  change (antecedent r s n a q z).size≤_ at hs
  change (target r s n a q k z).size≤_ at ht
  dsimp only [z] at hs ht
  simp only [template,implies,Formula.size]
  unfold formulaBudget
  omega

theorem rule_symbols (r s n a q k K : Nat) (ha : 1≤a) (hq : 1≤q) (P : Nat → Pair) (hp : Widths r s P)
    (hK : 1≤K) (hP : ∀j, PairBounded (P j) K) :
    (rule r s n a q k ha hq P hp).symbols≤proofBudget (time a q) (W r s)*K := by
  have hs := template_size r s n a q k P
  have ht := tautology_symbols _ _ _ (template_atoms r s n a q k P hp) (template_valid r s n a q k ha hq P hp) hs
  have hu := useImp_symbols _ _ (templateProof r s n a q k ha hq P hp)
  change (templateProof r s n a q k ha hq P hp).symbols≤_ at ht
  change (templateRule r s n a q k ha hq P hp).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hs
  have hh : (templateRule r s n a q k ha hq P hp).symbols≤proofBudget (time a q) (W r s) := by unfold proofBudget; omega
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded (W r s) K P hK hP) _)
    (Nat.mul_le_mul_left K hh)
  simpa only [Nat.mul_comm] using h

theorem proveFromSources_symbols (r s n a q k K M : Nat) (ha : 1≤a) (hq : 1≤q) (P : Nat → Pair) (hp : Widths r s P)
    (h : ∀j, j∈List.range (2*time a q) → Proof [] [source r s n a q P j])
    (hK : 1≤K) (hP : ∀j, PairBounded (P j) K) (hM : ∀j hj, (h j hj).symbols≤M) :
    (proveFromSources r s n a q k ha hq P hp h).symbols≤
      (2*time a q+1)^2*(M+2)+3*(proofBudget (time a q) (W r s)*K) := by
  have hr := rule_symbols r s n a q k K ha hq P hp hK hP
  have hc := ClosedConjunction.prove_symbols _ (List.range (2*time a q)) h M hM
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule r s n a q k ha hq P hp) (ClosedConjunction.prove _ _ h)
  simp only [List.length_range] at hc
  change (proveFromSources r s n a q k ha hq P hp h).symbols≤_ at hh
  omega

end MlkPsim.LK.FiniteVertexIterationSyntax
