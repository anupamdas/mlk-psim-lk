import MlkPsim.FiniteVertexGrowthRule

namespace MlkPsim.LK.FiniteVertexGrowthSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramSummaryPacking
open FinitePartitionSyntax (constant partition)

def orderBudget (W : Nat) := (15*(W+2)+1)*26^(2*W+3)
def expansionBudget (W : Nat) := 7*2^(2*W+2)*26^(W+1)
def sourceBudget (W : Nat) := (orderBudget W+expansionBudget W)*(2*(2^W)^10)
def formulaBudget (W : Nat) := 9*(sourceBudget W+1)+7*2^(16*W)+2
def proofBudget (W : Nat) := truthBudget (16*W) (formulaBudget W)+12*formulaBudget W

theorem source_size (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) (k : Nat) :
    (source r s n a (HistogramPairProxy.proxy (U r s) p) (proxy_widths r s p hp) k).size≤sourceBudget (U r s) := by
  let W := U r s
  let z := HistogramPairProxy.proxy W p
  let hz := proxy_widths r s p hp
  let D := 2*(2^W)^10
  have hD : 1≤D := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos W))
  have hb (j) : PairBounded (z j) D :=
    ⟨bounded_mono _ hD (HistogramPairProxy.bounded W p j).1,bounded_mono _ hD (HistogramPairProxy.bounded W p j).2⟩
  have hr : r≤W := by dsimp [W,U,R]; omega
  have hs : s≤W := by dsimp [W,U,R]; omega
  have hbase : 1+2*r≤W := by dsimp [W,U,R]; omega
  have hports : 1+2*(r+s)≤W := Nat.le_refl _
  have hc (F : Formula) (hF : F.size≤2) : PairBounded (constant r n F) D := by
    have hh := FinitePartitionSyntax.constant_bounded r n 2 F (by decide) hF
    have hm := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) hr) 10)
    exact ⟨bounded_mono _ (by simpa only [D,Nat.mul_comm] using hm) hh.1,
      bounded_mono _ (by simpa only [D,Nat.mul_comm] using hm) hh.2⟩
  have hrep : PairBounded (PortReplicationCertificates.repeated r s (z 4) (hz 4)) D := by
    have hh := PortReplicationCertificates.repeated_bounded r s 1 (z 4) (hz 4) (by decide) (HistogramPairProxy.bounded W p 4)
    have hm : (2^s)^10*1≤D := by
      have h := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) hs) 10
      dsimp only [D]; omega
    exact ⟨bounded_mono _ hm hh.1,bounded_mono _ hm hh.2⟩
  have horder (V c : Nat) (hV : V≤W) (hc : c≤15*(W+2)+1) (e : Nat) (he : e≤2*W+3) :
      c*(26^e*D)≤orderBudget W*D := by
    have h := Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide : 0<26) he)
    simpa only [orderBudget,Nat.mul_assoc] using Nat.mul_le_mul_right D h
  have heq (V : Nat) (hV : V≤W) (x y : Pair) (hx : PairBounded x D) (hy : PairBounded y D) :
      (pairEq V x y).size≤orderBudget W*D :=
    Nat.le_trans (pairEq_size V D x y hD hx hy) (horder V _ hV (by omega) _ (by omega))
  have hle (V : Nat) (hV : V≤W) (x y : Pair) (hx : PairBounded x D) (hy : PairBounded y D) :
      (pairLe V x y).size≤orderBudget W*D :=
    Nat.le_trans (pairLe_size V D x y hD hx hy) (horder V _ hV (by omega) _ (by omega))
  have hsum (V : Nat) (hV : V≤W) (x y q b : Pair)
      (hx : PairBounded x D) (hy : PairBounded y D) (hq : PairBounded q D) (hb : PairBounded b D) :
      (BalancedSumCertificates.sumEq V x y q b).size≤orderBudget W*D :=
    Nat.le_trans (BalancedSumCertificates.sumEq_size V D x y q b hD hx hy hq hb)
      (horder V _ hV (by omega) _ (by omega))
  have hsumle (V : Nat) (hV : V≤W) (x y q : Pair)
      (hx : PairBounded x D) (hy : PairBounded y D) (hq : PairBounded q D) :
      (CountingSumInequality.sumLe V x y q).size≤orderBudget W*D :=
    Nat.le_trans (CountingSumInequality.sumLe_size V D x y q hD hx hy hq)
      (horder V _ hV (by omega) _ (by omega))
  have hexp (V T : Nat) (hV : V≤W) (hT : T≤W) (x y : Pair) (hx : PairBounded x D) (hy : PairBounded y D) :
      (EdgeExpansionEncoding.pairComparison V T n (2^s) a x y).size≤expansionBudget W*D := by
    have hmV := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 0<26) (by omega : V+1≤W+1))
    have hmT := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 0<26) (by omega : T+1≤W+1))
    have hh := EdgeExpansionEncoding.compareWords_size n (2^s) a (26^(W+1)*D)
      (add V x.1 x.2) (add T y.1 y.2) (Nat.mul_pos (Nat.pow_pos (by decide)) hD)
      (bounded_mono _ hmV (add_bounded V x.1 x.2 D hD hx.1 hx.2))
      (bounded_mono _ hmT (add_bounded T y.1 y.2 D hD hy.1 hy.2))
    simp only [add,ripple_length] at hh
    have hm := Nat.mul_le_mul_right (26^(W+1)*D) (Nat.mul_le_mul_left 7
      (Nat.pow_le_pow_right (by decide : 0<2) (show V+1+(T+1)≤2*W+2 by omega)))
    exact Nat.le_trans hh (by simpa only [expansionBudget,Nat.mul_assoc] using hm)
  have e0 : orderBudget W*D≤sourceBudget W := by unfold sourceBudget; rw [Nat.add_mul]; dsimp only [D]; omega
  have e1 : expansionBudget W*D≤sourceBudget W := by unfold sourceBudget; rw [Nat.add_mul]; dsimp only [D]; omega
  change (source r s n a z hz k).size≤sourceBudget W
  unfold source
  split
  · exact Nat.le_trans (hexp _ _ hbase hports _ _ (hb 0) (hb 2)) e1
  · split
    · exact Nat.le_trans (hexp _ _ hbase hports _ _ (hb 1) (hb 3)) e1
    · split
      · exact Nat.le_trans (heq _ hports _ _ (hb 2) (hb 3)) e0
      · split
        · exact Nat.le_trans (hsum _ hbase _ _ _ _ (hb 0) (hb 1) (hc _ (by decide)) (hc _ (by decide))) e0
        · split
          · exact Nat.le_trans (hle _ hports _ _ (hb 3) (hb 6)) e0
          · split
            · exact Nat.le_trans (heq _ hports _ _ (hb 6) hrep) e0
            · split
              · exact Nat.le_trans (hsumle _ hbase _ _ _ (hb 0) (hb 4) (hb 5)) e0
              · exact Nat.le_trans (hsum _ hbase _ _ _ _ (hb 5) (hb 7) (hc _ (by decide)) (hc _ (by decide))) e0

theorem template_size (r s n a : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (template r s n a p hp).size≤formulaBudget (U r s) := by
  let z := HistogramPairProxy.proxy (U r s) p
  let hz := proxy_widths r s p hp
  have hs := SummaryConjunctionCertificates.conjunction_size (source r s n a z hz) (List.range 8) (sourceBudget (U r s))
    (fun k _ => source_size r s n a p hp k)
  have hb (k) : Bounded (HistogramPairProxy.inputs z k) 1 := by
    unfold HistogramPairProxy.inputs; split
    · exact (HistogramPairProxy.bounded (U r s) p _).1
    · exact (HistogramPairProxy.bounded (U r s) p _).2
  have ht := BoundedMultiplication.select_size (pad (16*U r s) (pack (U r s) 16 (HistogramPairProxy.inputs z))) (predicate r s n a) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (pack_bounded _ _ _ _ (by decide) (fun k _ => hb k)))
  simp only [pad_length,Nat.mul_one,List.length_range] at ht hs
  change (antecedent r s n a z hz).size≤_ at hs
  change (target r s n a z).size≤_ at ht
  dsimp only [z,hz] at hs ht
  simp only [template,implies,Formula.size]
  unfold formulaBudget
  omega
theorem rule_symbols (r s n a K : Nat) (hn : n≤2^r) (p : Nat → Pair) (hp : Widths r s p)
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) : (rule r s n a hn p hp).symbols≤proofBudget (U r s)*K := by
  have hs := template_size r s n a p hp
  have ht := tautology_symbols _ _ _ (template_atoms r s n a p hp) (template_valid r s n a hn p hp) hs
  have hu := useImp_symbols _ _ (templateProof r s n a hn p hp)
  change (templateProof r s n a hn p hp).symbols≤_ at ht
  change (templateRule r s n a hn p hp).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hs
  have hh : (templateRule r s n a hn p hp).symbols≤proofBudget (U r s) := by unfold proofBudget; omega
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded (U r s) K p hK hb) _)
    (Nat.mul_le_mul_left K hh)
  simpa only [Nat.mul_comm] using h
theorem proveFromSources_symbols (r s n a K M : Nat) (hn : n≤2^r) (p : Nat → Pair) (hp : Widths r s p)
    (hs : ∀k, k∈List.range 8 → Proof [] [source r s n a p hp k])
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) (hM : ∀k hk, (hs k hk).symbols≤M) :
    (proveFromSources r s n a hn p hp hs).symbols≤81*(M+2)+3*(proofBudget (U r s)*K) := by
  have hr := rule_symbols r s n a K hn p hp hK hb
  have hc := ClosedConjunction.prove_symbols _ (List.range 8) hs M hM
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule r s n a hn p hp) (ClosedConjunction.prove _ _ hs)
  simp only [List.length_range] at hc
  change (proveFromSources r s n a hn p hp hs).symbols≤_ at hh
  omega

end MlkPsim.LK.FiniteVertexGrowthSyntax
