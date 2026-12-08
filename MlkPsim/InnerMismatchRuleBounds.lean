import MlkPsim.InnerMismatchRule

namespace MlkPsim.LK.InnerMismatchSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates

def leBudget (A : Nat) := (15*(A+1)+1)*26^(A+1)
def scaleBudget (A : Nat) := 7*2^(A+1)*26^(A+1)
def sourceBudget (A : Nat) :=
  (sumBudget A+eqBudget A+TensorMassSyntax.expansionBudget A+2*leBudget A+3)*(2*(2^A)^10)
def formulaBudget (A : Nat) := 7*(sourceBudget A+1)+leBudget A*scaleBudget A+2
def proofBudget (A : Nat) := truthBudget (10*A) (formulaBudget A)+12*formulaBudget A

theorem scale_bounded (u t q c K : Nat) (p : Pair) (hK : 1≤K) (hp : PairBounded p K) :
    PairBounded (scale u t q c p) (scaleBudget (W u t q)*K) := by
  have hh := BoundedMultiplication.encode_bounded (W u t q) (fun bs => c*BoundedMultiplication.bitsValue bs)
    (add (V u t) p.1 p.2) (26^(V u t+1)*K) (Nat.mul_pos (Nat.pow_pos (by decide)) hK)
    (add_bounded _ _ _ K hK hp.1 hp.2)
  simp only [add,ripple_length] at hh
  have hV := V_le_W u t q
  have hm := Nat.mul_le_mul_right K (Nat.mul_le_mul
    (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : V u t+1≤W u t q+1)))
    (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : V u t+1≤W u t q+1)))
  constructor
  · exact bounded_mono _ (by simpa only [scaleBudget,Nat.mul_assoc] using hm) hh
  · intro F hF; cases hF

theorem source_size (u t q b : Nat) (p : Nat → Pair) (k) :
    (source u t b (HistogramPairProxy.proxy (W u t q) p) k).size≤sourceBudget (W u t q) := by
  let A := W u t q
  let z := HistogramPairProxy.proxy A p
  let D := 2*(2^A)^10
  have hD : 1≤D := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos A))
  have hb (j) : PairBounded (z j) D :=
    ⟨bounded_mono _ hD (HistogramPairProxy.bounded A p j).1,bounded_mono _ hD (HistogramPairProxy.bounded A p j).2⟩
  have hV : V u t≤A := V_le_W u t q
  have hu : 1+2*u≤A := by dsimp [A,W,w]; omega
  have hc (F : Formula) (hF : F.size≤2) : PairBounded (TensorMassSyntax.constant u F) D := by
    have hh := FiniteCounting.counter_bounded_polynomial u (fun _ => F) 2 (by decide) (fun _ => hF)
    have hm := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : u≤A)) 10)
    exact ⟨bounded_mono _ (by simpa only [D,Nat.mul_comm] using hm) hh.1,bounded_mono _ (by simpa only [D,Nat.mul_comm] using hm) hh.2⟩
  have heq (B : Nat) (hB : B≤A) (x y : Pair) (hx : PairBounded x D) (hy : PairBounded y D) :
      (pairEq B x y).size≤eqBudget A*D := by
    have hh := pairEq_size B D x y hD hx hy
    have hm := Nat.mul_le_mul (show 10*(B+1)+1≤10*(A+1)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : B+1≤A+1))
    exact Nat.le_trans (by simpa only [eqBudget,Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hm)
  have hle (x y : Pair) (hx : PairBounded x D) (hy : PairBounded y D) :
      (pairLe (1+2*u) x y).size≤leBudget A*D := by
    have hh := pairLe_size (1+2*u) D x y hD hx hy
    have hm := Nat.mul_le_mul (show 15*((1+2*u)+1)+1≤15*(A+1)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : (1+2*u)+1≤A+1))
    exact Nat.le_trans (by simpa only [Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hm)
  have hmajor : (majority u (z 0)).size≤leBudget A*D := by
    have hh := BalancedThresholds.pairThreshold_size (1+2*u) (2^u/2+1) D (z 0) hD (hb 0)
    have hm := Nat.mul_le_mul (show 15*((1+2*u)+1)+1≤15*(A+1)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : (1+2*u)+1≤A+1))
    exact Nat.le_trans (by simpa only [majority,Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hm)
  have hpartition : (TensorMassSyntax.partition u (z 0) (z 1)).size≤sumBudget A*D := by
    have hh := BalancedSumCertificates.sumEq_size (1+2*u) D _ _ _ _ hD (hb 0) (hb 1) (hc .top (by decide)) (hc (.neg .top) (by decide))
    have hm := Nat.mul_le_mul (show 10*((1+2*u)+2)+1≤10*(A+2)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : 2*(1+2*u)+3≤2*A+3))
    exact Nat.le_trans (by simpa only [TensorMassSyntax.partition,Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hm)
  have hexp (j l) : (EdgeExpansionEncoding.pairComparison (1+2*u) (V u t) (2^u) (2^t) b (z j) (z l)).size≤TensorMassSyntax.expansionBudget A*D := by
    have hv := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : V u t+1≤A+1))
    have hu' := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : (1+2*u)+1≤A+1))
    have hh := EdgeExpansionEncoding.compareWords_size (2^u) (2^t) b (26^(A+1)*D)
      (add (1+2*u) (z j).1 (z j).2) (add (V u t) (z l).1 (z l).2)
      (Nat.mul_pos (Nat.pow_pos (by decide)) hD)
      (bounded_mono _ hu' (add_bounded _ _ _ D hD (hb j).1 (hb j).2))
      (bounded_mono _ hv (add_bounded _ _ _ D hD (hb l).1 (hb l).2))
    simp only [add,ripple_length] at hh
    have hm := Nat.mul_le_mul_right (26^(A+1)*D) (Nat.mul_le_mul_left 7
      (Nat.pow_le_pow_right (by decide : 1≤2) (show (1+2*u)+1+(V u t+1)≤2*A+2 by omega)))
    exact Nat.le_trans hh (by simpa only [TensorMassSyntax.expansionBudget,Nat.mul_assoc] using hm)
  have hB : sourceBudget A=(sumBudget A)*D+eqBudget A*D+
      TensorMassSyntax.expansionBudget A*D+2*(leBudget A*D)+3*D := by
    simp only [sourceBudget,D,Nat.add_mul,Nat.mul_assoc]
  change (source u t b z k).size≤_
  unfold source
  split
  · have hh := hexp 0 3; rw [hB]; omega
  · split
    · have hh := hexp 1 4; rw [hB]; omega
    · split
      · have hh := heq (V u t) hV _ _ (hb 3) (hb 4); rw [hB]; omega
      · split
        · rw [hB]; omega
        · split
          · have hh := hle _ _ (hb 2) (hb 0); simp only [implies,Formula.size]; rw [hB]; omega
          · have hh := hle _ _ (hb 2) (hb 1); simp only [implies,Formula.size]; rw [hB]; omega

set_option maxHeartbeats 2000000 in
theorem template_size (u t q b : Nat) (p : Nat → Pair) :
    (template u t q b p).size≤formulaBudget (W u t q) := by
  let A := W u t q
  let z := HistogramPairProxy.proxy A p
  have hs := SummaryConjunctionCertificates.conjunction_size (source u t b z) (List.range 6)
    (sourceBudget A) (fun k _ => source_size u t q b p k)
  have hscale : 1≤scaleBudget A := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))
  have hb (j c) : PairBounded (scale u t q c (z j)) (scaleBudget A) := by
    simpa only [Nat.mul_one] using scale_bounded u t q c 1 (z j) (by decide) (HistogramPairProxy.bounded A p j)
  have ht := pairLe_size A (scaleBudget A) _ _ hscale (hb 2 (2^t)) (hb 3 b)
  change (target u t q b z).size≤_ at ht
  change (antecedent u t b z).size≤_ at hs
  simp only [List.length_range] at hs
  have ht' : (target u t q b z).size≤leBudget A*scaleBudget A := by
    simpa only [leBudget,Nat.mul_assoc] using ht
  change (implies (antecedent u t b z) (target u t q b z)).size≤formulaBudget A
  simp only [implies,Formula.size]
  unfold formulaBudget
  omega

theorem rule_symbols (u t q b K : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q)
    (hK : 1≤K) (hpb : ∀k, PairBounded (p k) K) : (rule u t q b p hp hb).symbols≤proofBudget (W u t q)*K := by
  have hs := template_size u t q b p
  have ht := tautology_symbols _ _ _ (template_atoms u t q b p hp) (template_valid u t q b p hp hb) hs
  have hu := useImp_symbols _ _ (templateProof u t q b p hp hb)
  change (templateProof u t q b p hp hb).symbols≤_ at ht
  change (templateRule u t q b p hp hb).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hs
  have hh : (templateRule u t q b p hp hb).symbols≤proofBudget (W u t q) := by unfold proofBudget; omega
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded (W u t q) K p hK hpb) _)
    (Nat.mul_le_mul_left K hh)
  simpa only [Nat.mul_comm] using h

theorem proveFromSources_symbols (u t q b K M : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q)
    (hs : ∀k, k∈List.range 6 → Proof [] [source u t b p k])
    (hK : 1≤K) (hpb : ∀k, PairBounded (p k) K) (hM : ∀k hk, (hs k hk).symbols≤M) :
    (proveFromSources u t q b p hp hb hs).symbols≤49*(M+2)+3*(proofBudget (W u t q)*K) := by
  have hr := rule_symbols u t q b K p hp hb hK hpb
  have hc := ClosedConjunction.prove_symbols _ (List.range 6) hs M hM
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule u t q b p hp hb) (ClosedConjunction.prove _ _ hs)
  simp only [List.length_range] at hc
  change (proveFromSources u t q b p hp hb hs).symbols≤_ at hh
  omega

end MlkPsim.LK.InnerMismatchSyntax
