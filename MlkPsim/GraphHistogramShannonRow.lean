import MlkPsim.HistogramRowCheckBounds

/-! Closed row checks in the exact Poincare antecedent, using the previously
constructed actual edge-row certificate exactly once. -/
namespace MlkPsim.LK.GraphHistogramShannonRow
open CarrySave WordArithmetic BalancedCarrySave HistogramPoincareCertificates Expander

def formula (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i : Fin (2^w)) : Formula :=
  PoincarePremiseAssembly.checkFormula (2^w) ((1+2*(r+s))+1) (2^s) a (GraphHistogramPacking.input r s w g f) (.row i)

def rule (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i : Fin (2^w)) :
    Proof [EdgeHistogramRowCertificates.formula r s w g f i.val] [formula r s w a g f i] :=
  DAG.castProof (by rw [HistogramRowSyntax.graph_source]) rfl
    (HistogramRowCheck.rule r s w a (GraphHistogramPacking.pairs r s w g f) (HistogramRowSyntax.graph_widths r s w g f) i)

def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (i : Fin (2^w)) : Proof [] [formula r s w a g f i] :=
  (rule r s w a g f i).applyClosed (EdgeHistogramRowCertificates.prove r s w g f hf i.val)

theorem rule_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i : Fin (2^w))
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (rule r s w a g f i).symbols≤(2^(104+6*blocks (2^w))*(20*w+3))*(2^(r+s+w))^(80+8*blocks (2^w))*K := by
  have hB : 1≤(2^(r+s+w))^10*((20*w+3)*K) := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK)
  have hb' (k : Nat) : PairBounded (GraphHistogramPacking.pairs r s w g f k) ((2^(r+s+w))^10*((20*w+3)*K)) := by
    have H := GraphHistogramPacking.pairs_bounded r s w K g f hK hb k
    have he := Nat.mul_le_mul_right ((20*w+3)*K)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r+s≤r+s+w)) 10)
    exact ⟨bounded_mono _ he H.1,bounded_mono _ he H.2⟩
  have H := HistogramRowCheck.rule_symbols r s w a ((2^(r+s+w))^10*((20*w+3)*K))
    (GraphHistogramPacking.pairs r s w g f) (HistogramRowSyntax.graph_widths r s w g f) i hB hb'
  simp only [rule,DAG.castProof_symbols]
  simpa only [show 80+8*blocks (2^w)=(70+8*blocks (2^w))+10 by omega,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

def coefficient (w : Nat) : Nat :=
  EdgeHistogramRowCertificates.coefficient w+3*(2^(104+6*blocks (2^w))*(20*w+3))

theorem prove_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (i : Fin (2^w)) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w a g f hf i).symbols≤coefficient w*(2^(r+s+w))^(188+8*blocks (2^w))*K := by
  have hs := EdgeHistogramRowCertificates.prove_symbols r s w i.val K g f hf hK hb
  rw [Nat.add_comm w (r+s)] at hs
  have hr := rule_symbols r s w a K g f i hK hb
  have raise (C d : Nat) (hd : d≤188+8*blocks (2^w)) :
      C*(2^(r+s+w))^d*K≤C*(2^(r+s+w))^(188+8*blocks (2^w))*K :=
    Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd))
  have hs' := Nat.le_trans hs (raise _ _ (by omega))
  have hr' := Nat.le_trans hr (raise _ _ (by omega))
  have he := (rule r s w a g f i).endSize_le_symbols
  have hc := Proof.applyClosed_symbols (rule r s w a g f i) (EdgeHistogramRowCertificates.prove r s w g f hf i.val)
  change (prove r s w a g f hf i).symbols=_ at hc
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at he
  have H : (prove r s w a g f hf i).symbols≤
      (EdgeHistogramRowCertificates.prove r s w g f hf i.val).symbols+3*(rule r s w a g f i).symbols := by omega
  exact Nat.le_trans H (by simpa only [coefficient,Nat.add_mul,Nat.mul_assoc] using Nat.add_le_add hs' (Nat.mul_le_mul_left 3 hr'))

end MlkPsim.LK.GraphHistogramShannonRow
