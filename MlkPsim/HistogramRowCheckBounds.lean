import MlkPsim.HistogramCheckBounds

namespace MlkPsim.LK.HistogramRowCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramPoincareCertificates HistogramRowSyntax

theorem template_size (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) :
    (template r s w a p hp i).size≤HistogramCheckBounds.formulaBudget (blocks (2^w)) (r+s+w) := by
  let q := HistogramPairProxy.proxy (1+2*(r+s+w)) p
  have hq (k : Nat) : PairBounded (q k) 1 := HistogramPairProxy.bounded _ p k
  have raise (u : Nat) (hu : u≤r+s+w) : (2^u)^10*1≤2*(2^(r+s+w))^10 := by
    have h := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hu) 10
    simp only [Nat.mul_one]; omega
  have hL := WeightedPairSum.bounded_polynomial (r+s) w (leaves r s w q (proxy_widths _ r s w p hp) i.val) 1
    (by decide) (fun k _ => hq _)
  have hR := PortReplicationCertificates.repeated_bounded r s 1 (q i.val)
    (vertex_width r s w q (proxy_widths _ r s w p hp) i) (by decide) (hq i.val)
  have hM : 1≤2*(2^(r+s+w))^10 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
  have hs := ContractionSummaryArithmetic.pairEq_size_common (1+2*(r+s+w)) (1+2*(r+s+w)) (2*(2^(r+s+w))^10)
    _ _ (Nat.le_refl _) hM
    ⟨bounded_mono _ (raise w (by omega)) hL.1,bounded_mono _ (raise w (by omega)) hL.2⟩
    ⟨bounded_mono _ (raise s (by omega)) hR.1,bounded_mono _ (raise s (by omega)) hR.2⟩
  have hs' : (source r s w q (proxy_widths _ r s w p hp) i).size≤2^41*(2^(r+s+w))^35 :=
    Nat.le_trans hs (ContractionSummaryArithmetic.operationBudget_polynomial _)
  exact HistogramCheckBounds.implication_size _ _ _ _ hs'
    (HistogramCheckBounds.check_size (2^w) (r+s) (r+s+w) (2^s) a q (.row i) (by omega) (fun k _ => hq k))

theorem templateRule_symbols (r s w a : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w)) :
    (templateRule r s w a p hp i).symbols≤HistogramCheckBounds.proofBudget (blocks (2^w)) (r+s+w) :=
  HistogramCheckBounds.template_rule_symbols _ _ _ _ (template_atoms r s w a p hp i)
    (template_valid r s w a p hp i) (template_size r s w a p hp i)

theorem rule_symbols (r s w a K : Nat) (p : Nat → Pair) (hp : Widths r s w p) (i : Fin (2^w))
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r s w a p hp i).symbols≤2^(104+6*blocks (2^w))*(2^(r+s+w))^(70+8*blocks (2^w))*K := by
  simp only [rule,DAG.castProof_symbols]
  have H := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded (1+2*(r+s+w)) K p hK hb) _)
    (Nat.mul_le_mul_left K (templateRule_symbols r s w a p hp i))
  simpa only [HistogramCheckBounds.proofBudget,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

end MlkPsim.LK.HistogramRowCheck
