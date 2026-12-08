import MlkPsim.HistogramCutCheck

namespace MlkPsim.LK.HistogramCutCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramPoincareCertificates HistogramRowSyntax HistogramCutSums HistogramCutNumeric

theorem vertex_bounded (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool)
    (hb : ∀k, PairBounded (p k) 1) : PairBounded (vertexSum r s w p hp P) ((2^(r+w))^10) := by
  have H := WeightedPairSum.bounded_polynomial r w (vertexLeaf r s w p hp P) ((2^r)^10)
    (Nat.pow_pos (Nat.two_pow_pos _)) (by
      intro k hk
      simp only [vertexLeaf,dif_pos hk]
      split
      · exact ⟨bounded_mono _ (Nat.pow_pos (Nat.two_pow_pos _)) (hb k).1,
          bounded_mono _ (Nat.pow_pos (Nat.two_pow_pos _)) (hb k).2⟩
      · exact constant_bounded r false)
  simpa only [vertexSum,Nat.pow_add,Nat.mul_pow,Nat.mul_comm] using H

theorem edge_bounded (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) (P : Nat → Bool)
    (hb : ∀k, PairBounded (p k) 1) : PairBounded (edgeSum r s w p hp P) ((2^(r+s+2*w))^10) := by
  have H := WeightedPairSum.bounded_polynomial (r+s) (2*w) (edgeLeaf r s w p hp P) ((2^(r+s))^10)
    (Nat.pow_pos (Nat.two_pow_pos _)) (by
      intro k hk
      simp only [edgeLeaf]
      split
      · exact ⟨bounded_mono _ (Nat.pow_pos (Nat.two_pow_pos _)) (hb _).1,
          bounded_mono _ (Nat.pow_pos (Nat.two_pow_pos _)) (hb _).2⟩
      · exact constant_bounded (r+s) false)
  simpa only [edgeSum,Nat.pow_add,Nat.mul_pow,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using H

theorem source_size (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool)
    (hb : ∀k, PairBounded (p k) 1) :
    (HistogramCutNumeric.source r s w a p hp S).size≤2^44*(2^(r+s+2*w))^35 := by
  let R := r+s+2*w
  let M := 2*(2^R)^10
  have hM : 1≤M := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
  have raised (u : Nat) (hu : u≤R) : (2^u)^10≤M := by
    have H := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hu) 10
    unfold M; omega
  have vb (P : Nat → Bool) : PairBounded (vertexSum r s w p hp P) M :=
    ⟨bounded_mono _ (raised (r+w) (by unfold R; omega)) (vertex_bounded r s w p hp P hb).1,
      bounded_mono _ (raised (r+w) (by unfold R; omega)) (vertex_bounded r s w p hp P hb).2⟩
  have eb : PairBounded (edgeSum r s w p hp (predicate w S)) M :=
    ⟨bounded_mono _ (raised R (Nat.le_refl _)) (edge_bounded r s w p hp _ hb).1,
      bounded_mono _ (raised R (Nat.le_refl _)) (edge_bounded r s w p hp _ hb).2⟩
  have xb : PairBounded (p (blocks (2^w))) M := ⟨bounded_mono _ hM (hb _).1,bounded_mono _ hM (hb _).2⟩
  have cb : PairBounded (constant r true) M :=
    ⟨bounded_mono _ (raised r (by unfold R; omega)) (constant_bounded r true).1,
      bounded_mono _ (raised r (by unfold R; omega)) (constant_bounded r true).2⟩
  have h0 := ContractionSummaryArithmetic.pairEq_size_common (1+2*(r+w)) (1+2*R) M _ _ (by unfold R; omega) hM (vb (fun _ => true)) xb
  have h1 := ContractionSummaryArithmetic.pairEq_size_common (1+2*r) (1+2*R) M _ _ (by unfold R; omega) hM xb cb
  have h2 := ContractionSummaryArithmetic.comparison_size_common (1+2*(r+w)) (1+2*(r+s+2*w)) (1+2*R) (2^r) (2^s) a M _ _
    (by unfold R; omega) (Nat.le_refl _) hM (vb (predicate w S)) eb
  have ho := ContractionSummaryArithmetic.operationBudget_polynomial R
  have hz : 1≤(2^R)^35 := Nat.pow_pos (Nat.two_pow_pos _)
  simp only [HistogramCutNumeric.source,HistogramCutNumeric.total,HistogramCutNumeric.expansion,Formula.size]
  change _≤2^44*(2^R)^35
  dsimp only [M] at h0 h1 h2
  omega

theorem template_size (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (S : Fin (2^w) → Bool) :
    (template r s w a p hp S).size≤HistogramCheckBounds.formulaBudget (blocks (2^w)+1) (r+s+2*w) := by
  let q := HistogramPairProxy.proxy (1+2*(r+s+2*w)) p
  let Q := blocks (2^w)+1
  let R := r+s+2*w
  have hq (k : Nat) : PairBounded (q k) 1 := HistogramPairProxy.bounded _ p k
  have hs := source_size r s w a q (proxy_widths _ r s w p hp) S hq
  have ht := HistogramCheckBounds.check_size (2^w) (r+s) R (2^s) a q (.cut S) (by unfold R; omega) (fun k _ => hq k)
  have hs' := Nat.le_trans hs (HistogramCheckBounds.raise R 44 35 (48+2*Q) (35+2*Q) (by omega) (by omega))
  have ht' := Nat.le_trans ht (HistogramCheckBounds.raise R (13+2*blocks (2^w)) (10+2*blocks (2^w))
    (48+2*Q) (35+2*Q) (by unfold Q; omega) (by unfold Q; omega))
  have hz : 1≤2^(48+2*Q)*(2^R)^(35+2*Q) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have he : HistogramCheckBounds.formulaBudget Q R=4*(2^(48+2*Q)*(2^R)^(35+2*Q)) := by
    unfold HistogramCheckBounds.formulaBudget
    rw [show 50+2*Q=2+(48+2*Q) by omega,Nat.pow_add]
    simp only [show (2^2:Nat)=4 from rfl,Nat.mul_assoc]
  change _≤HistogramCheckBounds.formulaBudget Q R
  rw [he]
  simp only [template,BalancedCountingCertificates.implies,Formula.size]
  change (HistogramCutNumeric.source r s w a q (proxy_widths _ r s w p hp) S).size+1+
    (HistogramCutNumeric.target r s w a q S).size+1≤_
  unfold HistogramCutNumeric.target
  omega

theorem templateRule_symbols (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (S : Fin (2^w) → Bool) :
    (templateRule r s w a p hp hx S).symbols≤HistogramCheckBounds.proofBudget (blocks (2^w)+1) (r+s+2*w) :=
  HistogramCheckBounds.template_rule_symbols _ _ _ _ (template_atoms r s w a p hp S)
    (template_valid r s w a p hp hx S) (template_size r s w a p hp S)

theorem rule_symbols (r s w a K : Nat) (p : Nat → Pair) (hp : Widths r s w p)
    (hx : PairWidth (p (blocks (2^w))) (1+2*r)) (S : Fin (2^w) → Bool)
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r s w a p hp hx S).symbols≤2^(104+6*(blocks (2^w)+1))*(2^(r+s+2*w))^(70+8*(blocks (2^w)+1))*K := by
  simp only [rule,DAG.castProof_symbols]
  have H := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded (1+2*(r+s+2*w)) K p hK hb) _)
    (Nat.mul_le_mul_left K (templateRule_symbols r s w a p hp hx S))
  simpa only [HistogramCheckBounds.proofBudget,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

end MlkPsim.LK.HistogramCutCheck
