import MlkPsim.ContractionSummaryBounds
import MlkPsim.ContractionCutCounterBridge

/-! Direct LK transport of two source expansion certificates through the
actual two-slot graph contraction. No semantic expansion premise is used. -/
namespace MlkPsim.LK.ContractionExpansionCertificates
open CarrySave BalancedCarrySave PermutationCounting
open Expander Network EdgeExpansionEncoding ContractionSummaryArithmetic

abbrev lift := @ContractionLiftCertificates.lift
abbrev complement := @ComplementCounting.complement

def counts (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n)
    (S : Fin n → Formula) : Nat → Pair
  | 0 => FinitePaddedCounting.counter r S
  | 1 => FinitePaddedCounting.counter r (complement S)
  | 2 => counter r (lift hN S)
  | 3 => counter r (complement (lift hN S))
  | 4 => counter (r+s) (BoundaryCountingCertificates.cut r s g (lift hN S))
  | 5 => counter (r+s) (BoundaryCountingCertificates.cut r s g (complement (lift hN S)))
  | _ => counter (r+s+1) (ContractionBoundaryCertificates.actualCut r s n g hN S)

theorem counts_widths (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n)
    (S : Fin n → Formula) : Widths r s (r+s+1) (counts r s n g hN S) := by
  intro k hk
  have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact build_width _ _

def structuralProof (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [structural r n (counts r s n g hN S)] :=
  .andR _ _ (FiniteComplementCertificates.partitionProof r S)
    (.andR _ _ (FiniteComplementCertificates.partitionProof r (lift hN S))
      (.andR _ _ (ContractionLiftCertificates.prove r hn hN S)
        (ContractionLiftCertificates.complementProof r hn hN S)))

def boundaryProof (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [boundaries r s (r+s+1) (counts r s n g hN S)] :=
  .andR _ _ (BoundaryCountingCertificates.prove r s g (lift hN S))
    (ContractionCutCounterBridge.prove r s n g hn hN S)

def rule (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (a : Nat) (S : Fin n → Formula) :
    Proof [structural r n (counts r s n g hN S),boundaries r s (r+s+1) (counts r s n g hN S),
      expansions r s a (counts r s n g hN S)] [conclusion r s (r+s+1) n a (counts r s n g hN S)] :=
  ContractionSummaryArithmetic.rule r s (r+s+1) n a hn (by omega) _ (counts_widths r s n g hN S)

def formula (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n)
    (a : Nat) (S : Fin n → Formula) : Formula :=
  conclusion r s (r+s+1) n a (counts r s n g hN S)

/-- Each of the two supplied source proof trees occurs once. -/
def prove (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (a : Nat) (S : Fin n → Formula)
    (p : Proof [] [EdgeExpansionEncoding.formula r s g a (lift hN S)])
    (q : Proof [] [EdgeExpansionEncoding.formula r s g a (complement (lift hN S))]) :
    Proof [] [formula r s n g hN a S] :=
  (rule r s n g hn hN a S).applyClosedThree
    (structuralProof r s n g hn hN S) (boundaryProof r s n g hn hN S) (.andR _ _ p q)

theorem formula_eval (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (a : Nat) (S : Fin n → Formula) (v : Nat → Bool) :
    (formula r s n g hN a S).beval v=true ↔
      (2*Counting.count (fun i => (S i).beval v)≤n →
        (2*2^s)*Counting.count (fun i => (S i).beval v)≤
          (2*a)*(g.contract hN).boundary (fun i => (S i).beval v)) := by
  simp only [formula,conclusion,counts]
  rw [pairComparison_eval _ _ _ _ _ _ _ v (FinitePaddedCounting.counter_width _ _) (counter_width _ _)]
  simp only [FinitePaddedCounting.counter_value r hn,FiniteCounting.counter_value,
    ContractionBoundaryCertificates.actualCut_count r s n g hn hN]

theorem finite_bounded (r R K : Nat) {m : Nat} (f : Fin m → Formula) (hr : r≤R)
    (hK : 1≤K) (hf : ∀i, (f i).size≤K) :
    PairBounded (FinitePaddedCounting.counter r f) ((2^R)^10*K) := by
  have h := build_bounded_polynomial r (extend f) K hK (fun i _ => extend_bounded f K hK hf i)
  have hm := Nat.mul_le_mul_right K (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hr) 10)
  exact ⟨BalancedCarrySave.bounded_mono _ hm h.1,BalancedCarrySave.bounded_mono _ hm h.2⟩

theorem counts_bounded (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hN : 2^r≤2*n)
    (S : Fin n → Formula) (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) (k : Nat) :
    PairBounded (counts r s n g hN S k) ((2^(r+s+1))^10*(6*K)) := by
  have hs : ∀i, (S i).size≤6*K := fun i => Nat.le_trans (hS i) (by omega)
  have hsc : ∀i, (complement S i).size≤6*K := fun i =>
    Nat.le_trans (ComplementCounting.complement_bounded S K hK hS i) (by omega)
  have ht : ∀i, (lift hN S i).size≤K := fun i => hS (RotationGraph.Contraction.vertex hN i)
  have ht' : ∀i, (lift hN S i).size≤6*K := fun i => Nat.le_trans (ht i) (by omega)
  have htc : ∀i, (complement (lift hN S) i).size≤6*K := fun i =>
    Nat.le_trans (ComplementCounting.complement_bounded _ K hK ht i) (by omega)
  unfold counts
  split
  · exact finite_bounded r (r+s+1) (6*K) S (by omega) (by omega) hs
  · exact finite_bounded r (r+s+1) (6*K) (complement S) (by omega) (by omega) hsc
  · exact finite_bounded r (r+s+1) (6*K) (lift hN S) (by omega) (by omega) ht'
  · exact finite_bounded r (r+s+1) (6*K) (complement (lift hN S)) (by omega) (by omega) htc
  · exact finite_bounded (r+s) (r+s+1) (6*K) _ (by omega) (by omega)
      (BoundaryCountingCertificates.cut_size r s g (lift hN S) K hK ht)
  · exact finite_bounded (r+s) (r+s+1) (6*K) _ (by omega) (by omega)
      (BoundaryCountingCertificates.complementCut_size r s g (lift hN S) K hK ht)
  · exact finite_bounded (r+s+1) (r+s+1) (6*K) _ (Nat.le_refl _) (by omega)
      (fun i => Nat.le_trans (ContractionBoundaryCertificates.actualAt_size g hN S K hK hS
        (LazyBoundaryCertificates.decode r s i)) (by omega))

theorem rule_symbols (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (a : Nat) (S : Fin n → Formula)
    (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (rule r s n g hn hN a S).symbols≤2^113*(2^(r+s+1))^108*K := by
  let N := 2^(r+s+1)
  have hM : 1≤N^10*(6*K) := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have h := ContractionSummaryArithmetic.rule_symbols r s (r+s+1) n a (N^10*(6*K)) hn (by omega)
    _ (counts_widths r s n g hN S) hM (counts_bounded r s n g hN S K hK hS)
  have he : 2^110*N^98*(N^10*(6*K))=(6*2^110)*N^108*K := by
    rw [show (108:Nat)=98+10 from rfl,Nat.pow_add]
    ac_rfl
  change _≤2^110*N^98*(N^10*(6*K)) at h
  rw [he] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right K (Nat.mul_le_mul_right (N^108) (by decide : 6*2^110≤2^113)))

theorem prove_symbols_components (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (a : Nat) (S : Fin n → Formula)
    (p : Proof [] [EdgeExpansionEncoding.formula r s g a (lift hN S)])
    (q : Proof [] [EdgeExpansionEncoding.formula r s g a (complement (lift hN S))]) :
    (prove r s n g hn hN a S p q).symbols≤p.symbols+q.symbols+
      (FiniteComplementCertificates.partitionProof r S).symbols+
      (FiniteComplementCertificates.partitionProof r (lift hN S)).symbols+
      (ContractionLiftCertificates.prove r hn hN S).symbols+
      (ContractionLiftCertificates.complementProof r hn hN S).symbols+
      (BoundaryCountingCertificates.prove r s g (lift hN S)).symbols+
      (ContractionCutCounterBridge.prove r s n g hn hN S).symbols+
      20*(rule r s n g hn hN a S).symbols := by
  have h := Proof.applyClosedThree_symbols_le (rule r s n g hn hN a S)
    (structuralProof r s n g hn hN S) (boundaryProof r s n g hn hN S) (.andR _ _ p q)
  have hr := (rule r s n g hn hN a S).endSize_le_symbols
  change (prove r s n g hn hN a S p q).symbols≤_ at h
  simp only [structuralProof,boundaryProof,Proof.symbols,ctxSize_cons,
    show ctxSize []=0 from rfl,expansions,Formula.size] at h
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,structural,boundaries,expansions,Formula.size] at hr
  change _≤_ at h
  omega

def coefficient : Nat :=
  2*(2^154*(FiniteComplementCertificates.leafBudget+1))+
    2^99*(BalancedCountingCertificates.leafBudget+1)+
    2^100*(BalancedCountingCertificates.leafBudget+1)+
    2^170*BoundaryCountingCertificates.budgetConstant+
    ContractionCutCounterBridge.coefficient+20*2^113

private theorem raised (r R d e C K : Nat) (hr : r≤R) (hd : d≤e) :
    C*(2^r)^d*K≤C*(2^R)^e*K :=
  Nat.mul_le_mul_right K (Nat.mul_le_mul_left C
    (Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hr) d)
      (Nat.pow_le_pow_right (Nat.two_pow_pos R) hd)))

/-- Additive polynomial overhead; each supplied source certificate is charged
once, including all of its repeated formula occurrences. -/
theorem prove_symbols (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (a : Nat) (S : Fin n → Formula)
    (p : Proof [] [EdgeExpansionEncoding.formula r s g a (lift hN S)])
    (q : Proof [] [EdgeExpansionEncoding.formula r s g a (complement (lift hN S))])
    (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s n g hn hN a S p q).symbols≤
      p.symbols+q.symbols+coefficient*(2^(r+s+1))^108*K := by
  have ht : ∀i, (lift hN S i).size≤K := fun i => hS (RotationGraph.Contraction.vertex hN i)
  have h0 := Nat.le_trans (FiniteComplementCertificates.partitionProof_symbols r S K hK hS)
    (raised r (r+s+1) 85 108 _ K (by omega) (by decide))
  have h1 := Nat.le_trans (FiniteComplementCertificates.partitionProof_symbols r (lift hN S) K hK ht)
    (raised r (r+s+1) 85 108 _ K (by omega) (by decide))
  have h2 := Nat.le_trans (ContractionLiftCertificates.prove_symbols r hn hN S K hK hS)
    (raised r (r+s+1) 49 108 _ K (by omega) (by decide))
  have h3 := Nat.le_trans (ContractionLiftCertificates.complementProof_symbols r hn hN S K hK hS)
    (raised r (r+s+1) 49 108 _ K (by omega) (by decide))
  have h4 := Nat.le_trans (BoundaryCountingCertificates.prove_symbols r s g (lift hN S) K hK ht)
    (raised (r+s) (r+s+1) 86 108 _ K (by omega) (by decide))
  have h5 := Nat.le_trans (ContractionCutCounterBridge.prove_symbols r s n g hn hN S K hK hS)
    (raised (r+s+1) (r+s+1) 86 108 _ K (Nat.le_refl _) (by decide))
  have h6 := Nat.mul_le_mul_left 20 (rule_symbols r s n g hn hN a S K hK hS)
  have h := prove_symbols_components r s n g hn hN a S p q
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at h0 h1 h2 h3 h4 h5 h6 ⊢
  omega

end MlkPsim.LK.ContractionExpansionCertificates
