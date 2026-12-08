import MlkPsim.GraphHistogramCutSyntax

/-! Exact encoded subset-cut certificates from actual source expansion
proofs. Total mass is supplied internally; the source proof occurs once. -/
namespace MlkPsim.LK.GraphHistogramShannonCut
open CarrySave WordArithmetic BalancedCarrySave HistogramPoincareCertificates Expander
open GraphHistogramCutSyntax

abbrev source (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (S : Fin (2^w) → Bool) : Formula :=
  HistogramSubsetExpansionCertificates.source r s w a (HistogramCutNumeric.predicate w S) g f

def rule (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (S : Fin (2^w) → Bool) :
    Proof [.conj (GraphHistogramTotal.formula r w f)
      (HistogramSubsetExpansionCertificates.formula r s w a (HistogramCutNumeric.predicate w S) g f)]
      [GraphHistogramPoincareFromCuts.cut r s w a g f S] :=
  DAG.castProof (by simp only [HistogramCutNumeric.source,total_formula,expansion_formula])
    (by rw [target_formula])
    (HistogramCutCheck.rule r s w a (pairs r s w g f) (widths r s w g f) (extra_width r s w g f) S)

def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (S : Fin (2^w) → Bool) (e : Proof [] [source r s w a g f S]) :
    Proof [] [GraphHistogramPoincareFromCuts.cut r s w a g f S] :=
  (rule r s w a g f S).applyClosed
    (.andR _ _ (GraphHistogramTotal.prove r w f hf)
      (HistogramSubsetExpansionCertificates.prove r s w a (HistogramCutNumeric.predicate w S) g f hf e))

def leafSize (w : Nat) := 20*w+3+7*2^w

theorem pairs_bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (k : Nat) :
    PairBounded (pairs r s w g f k) ((2^(r+s+2*w))^10*(leafSize w*K)) := by
  unfold pairs
  split
  · have hL : 1≤leafSize w*K := Nat.mul_pos (by unfold leafSize; omega) hK
    have H := FiniteCounting.counter_bounded_polynomial r _ (leafSize w*K) hL (by
      intro i
      have ht := BoundedMultiplication.select_size (f i) (fun _ => true) K hK (hb i)
      rw [hf i] at ht
      apply Nat.le_trans ht
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right K (show 7*2^w≤leafSize w by unfold leafSize; omega))
    have hr := Nat.mul_le_mul_right (leafSize w*K)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r≤r+s+2*w)) 10)
    exact ⟨bounded_mono _ hr H.1,bounded_mono _ hr H.2⟩
  · have H := GraphHistogramPacking.pairs_bounded r s w K g f hK hb k
    have hr := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r+s≤r+s+2*w)) 10)
      (Nat.mul_le_mul_right K (show 20*w+3≤leafSize w by unfold leafSize; omega))
    exact ⟨bounded_mono _ hr H.1,bounded_mono _ hr H.2⟩

theorem rule_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (S : Fin (2^w) → Bool) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (rule r s w a g f S).symbols≤(2^(104+6*(blocks (2^w)+1))*leafSize w)*(2^(r+s+2*w))^(80+8*(blocks (2^w)+1))*K := by
  have hB : 1≤(2^(r+s+2*w))^10*(leafSize w*K) := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
    (Nat.mul_pos (by unfold leafSize; omega) hK)
  have H := HistogramCutCheck.rule_symbols r s w a ((2^(r+s+2*w))^10*(leafSize w*K))
    (pairs r s w g f) (widths r s w g f) (extra_width r s w g f) S hB (pairs_bounded r s w K g f hf hK hb)
  simp only [rule,DAG.castProof_symbols]
  simpa only [show 80+8*(blocks (2^w)+1)=(70+8*(blocks (2^w)+1))+10 by omega,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

def coefficient (w : Nat) : Nat := GraphHistogramTotal.coefficient w+HistogramSubsetExpansionCertificates.coefficient w+
  4*(2^(104+6*(blocks (2^w)+1))*leafSize w)

theorem prove_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (S : Fin (2^w) → Bool) (e : Proof [] [source r s w a g f S])
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w a g f hf S e).symbols≤e.symbols+coefficient w*(2^(r+s+2*w))^(188+8*(blocks (2^w)+1))*K := by
  have raise (u d C : Nat) (hu : u≤r+s+2*w) (hd : d≤188+8*(blocks (2^w)+1)) :
      C*(2^u)^d*K≤C*(2^(r+s+2*w))^(188+8*(blocks (2^w)+1))*K :=
    Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hu) d)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd)))
  have h0 := Nat.le_trans (GraphHistogramTotal.prove_symbols r w K f hf hK hb) (raise _ _ _ (by omega) (by omega))
  have h1 := HistogramSubsetExpansionCertificates.prove_symbols r s w a K (HistogramCutNumeric.predicate w S) g f hf e hK hb
  have h1' := Nat.le_trans h1 (Nat.add_le_add_left (raise (2*w+(r+s)) 108 _ (by omega) (by omega)) e.symbols)
  have h2 := Nat.le_trans (rule_symbols r s w a K g f hf S hK hb) (raise _ _ _ (by omega) (by omega))
  have he := (rule r s w a g f S).endSize_le_symbols
  have hc := Proof.applyClosed_symbols (rule r s w a g f S)
    (.andR _ _ (GraphHistogramTotal.prove r w f hf)
      (HistogramSubsetExpansionCertificates.prove r s w a (HistogramCutNumeric.predicate w S) g f hf e))
  change (prove r s w a g f hf S e).symbols=_ at hc
  simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size] at hc he
  have H : (prove r s w a g f hf S e).symbols≤(GraphHistogramTotal.prove r w f hf).symbols+
      (HistogramSubsetExpansionCertificates.prove r s w a (HistogramCutNumeric.predicate w S) g f hf e).symbols+
      4*(rule r s w a g f S).symbols := by omega
  apply Nat.le_trans H
  have h := Nat.add_le_add (Nat.add_le_add h0 h1') (Nat.mul_le_mul_left 4 h2)
  simpa only [coefficient,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

end MlkPsim.LK.GraphHistogramShannonCut
