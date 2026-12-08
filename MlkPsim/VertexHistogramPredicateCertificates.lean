import MlkPsim.VertexHistogramPredicateLayout
import MlkPsim.HistogramMarginalRule

/-! A closed LK proof equating a selected sum of the separate vertex-bin
counters with the original predicate's vertex counter. -/
namespace MlkPsim.LK.VertexHistogramPredicateCertificates
open CarrySave BalancedCarrySave PermutationCounting CountingEquality HistogramMarginalRule
open VertexHistogramPredicateLayout

def counts (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) : Nat → Pair
  | 0 => counter r (tests r P f)
  | 1 => counter r (tests r P f)
  | 2 => counter (w+r) (rows r w P f)
  | 3 => counter (w+r) (columns r w P f)
  | 4 => build (w+r) (GatedHistogramPartition.selectedArray w (extend (tests r P f)))
  | _ => build (w+r) HistogramPartition.zero

theorem counts_widths (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) :
    Widths r (w+r) (counts r w P f) := by
  intro j hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact build_width _ _

def marginalProof (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) :
    Proof [] [BalancedSumCertificates.sumEq (1+2*(w+r))
      (counts r w P f 3) (counts r w P f 5) (counts r w P f 4) (counts r w P f 5)] :=
  DAG.castProof rfl (by
    simp only [PredicateCutHistogram.vertexFormula,PredicateHistogramCertificates.formula,
      selected_tests,counts,columns_counter])
    (PredicateCutHistogram.vertexProof r w P f hf)

def sparseProof (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) :
    Proof [] [pairEq (1+2*(w+r)) (counts r w P f 0) (counts r w P f 4)] :=
  DAG.castProof rfl (by
    rw [SparseBlockCounterBridge.formula, SparseBlockCounterBridge.selected_counter, Nat.add_comm r w]
    rfl)
    (SparseBlockCounterBridge.prove r w (tests r P f))

def reflexiveProof (r : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) :
    Proof [] [pairEq (1+2*r) (counter r (tests r P f)) (counter r (tests r P f))] :=
  reflRule _ _ (counter_width _ _)

def premisesProof (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) :
    Proof [] [premises r (w+r) (counts r w P f)] :=
  .andR _ _ (CounterTransposeCertificates.prove w r (matrix r w P f))
    (.andR _ _ (marginalProof r w P f hf) (.andR _ _ (sparseProof r w P f) (reflexiveProof r P f)))

def rule (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) :
    Proof [premises r (w+r) (counts r w P f)] [conclusion (w+r) (counts r w P f)] :=
  HistogramMarginalRule.rule _ _ (by omega) _ (counts_widths r w P f)

def formula (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) : Formula :=
  conclusion (w+r) (counts r w P f)

def prove (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) :
    Proof [] [formula r w P f] := (rule r w P f).applyClosed (premisesProof r w P f hf)

theorem formula_eval (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (formula r w P f).beval v=true ↔
      sumRange (2^w) (fun k => if P k then Network.Counting.count
        (fun i => (HistogramPartition.label w k (f i)).beval v) else 0)=
      Network.Counting.count (fun i => P (value v (f i))) := by
  simp only [formula,conclusion,counts]
  rw [pairEq_eval _ _ _ v (counter_width _ _)
    (CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _))]
  simp only [counts,rows_counter,WeightedPairSum.conservation,leaves_value,
    FiniteCounting.counter_value,tests,PredicateHistogramCertificates.test_eval]

theorem counts_bounded (r w K : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word)
    (hf : ∀i, (f i).length=w) (hK : 1≤K) (hb : ∀i, Bounded (f i) K) (j : Nat) :
    PairBounded (counts r w P f j) ((2^(w+r))^10*(leafSize w*K)) := by
  let L := leafSize w*K
  have hL : 1≤L := Nat.mul_pos (by unfold leafSize; omega) hK
  have hs := tests_size r w K P f hf hK hb
  unfold counts
  split
  · exact LazyCutCounterBridge.bounded _ _ L _ (by omega) hL hs
  · exact LazyCutCounterBridge.bounded _ _ L _ (by omega) hL hs
  · exact FiniteCounting.counter_bounded_polynomial _ _ L hL (fun i => matrix_size r w K P f hK hb _ _)
  · exact FiniteCounting.counter_bounded_polynomial _ _ L hL (fun i => matrix_size r w K P f hK hb _ _)
  · apply build_bounded_polynomial _ _ L hL
    intro i _
    dsimp only [GatedHistogramPartition.selectedArray,CounterBlockStructure.flat,GatedHistogramPartition.selected]
    split
    · exact extend_bounded _ L hL hs _
    · exact hL
  · exact build_bounded_polynomial _ _ L hL (fun _ _ => hL)

theorem rule_symbols (r w K : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word)
    (hf : ∀i, (f i).length=w) (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (rule r w P f).symbols≤(2^110*leafSize w)*(2^(w+r))^108*K := by
  have h := HistogramMarginalRule.rule_symbols r (w+r) ((2^(w+r))^10*(leafSize w*K))
    (by omega) _ (counts_widths r w P f)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by unfold leafSize; omega) hK))
    (counts_bounded r w K P f hf hK hb)
  simpa only [rule,show (108:Nat)=98+10 from rfl,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem prove_symbols_components (r w : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word) (hf : ∀i, (f i).length=w) :
    (prove r w P f hf).symbols≤(CounterTransposeCertificates.prove w r (matrix r w P f)).symbols+
      (PredicateCutHistogram.vertexProof r w P f hf).symbols+
      (SparseBlockCounterBridge.prove r w (tests r P f)).symbols+(reflexiveProof r P f).symbols+
      10*(rule r w P f).symbols := by
  have h := Proof.applyClosed_symbols (rule r w P f) (premisesProof r w P f hf)
  have he := (rule r w P f).endSize_le_symbols
  change (prove r w P f hf).symbols=_ at h
  simp only [premisesProof,marginalProof,sparseProof,DAG.castProof_symbols,Proof.symbols,ctxSize_cons,
    show ctxSize []=0 from rfl,premises,Formula.size] at h
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,premises,Formula.size] at he
  omega

def coefficient (w : Nat) : Nat :=
  2^162*(CountingSplit.splitLeafBudget+1)*leafSize w+
  2^(153+85*w)*(PredicateHistogramCertificates.leafBound w+PredicateHistogramCertificates.localBudget w+1)+
  SparseBlockCounterBridge.coefficient*leafSize w+2^37*leafSize w+10*2^110*leafSize w

theorem prove_symbols (r w K : Nat) (P : Nat → Bool) (f : Fin (2^r) → Word)
    (hf : ∀i, (f i).length=w) (hK : 1≤K) (hb : ∀i, Bounded (f i) K) :
    (prove r w P f hf).symbols≤coefficient w*(2^(w+r))^108*K := by
  let L := leafSize w*K
  have hL : 1≤L := Nat.mul_pos (by unfold leafSize; omega) hK
  have raised (u d C : Nat) (hu : u≤w+r) (hd : d≤108) :
      C*(2^u)^d*K≤C*(2^(w+r))^108*K := Nat.mul_le_mul_right K (Nat.mul_le_mul_left C
        (Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hu) d)
          (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd)))
  have h0 := CounterTransposeCertificates.prove_symbols w r L (matrix r w P f) hL (matrix_size r w K P f hK hb)
  have h0' : (CounterTransposeCertificates.prove w r (matrix r w P f)).symbols≤
      (2^162*(CountingSplit.splitLeafBudget+1)*leafSize w)*(2^(w+r))^108*K := by
    apply Nat.le_trans _ (raised _ 86 _ (Nat.le_refl _) (by decide))
    simpa only [L,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h0
  have h1 := Nat.le_trans (PredicateCutHistogram.vertexProof_symbols r w P K f hf hK hb)
    (raised _ 85 _ (by omega) (by decide))
  have h2 := SparseBlockCounterBridge.prove_symbols r w L (tests r P f) hL (tests_size r w K P f hf hK hb)
  have h2' : (SparseBlockCounterBridge.prove r w (tests r P f)).symbols≤
      (SparseBlockCounterBridge.coefficient*leafSize w)*(2^(w+r))^108*K := by
    apply Nat.le_trans _ (raised (r+w) 86 _ (by omega) (by decide))
    simpa only [L,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2
  have h3 := reflRule_symbols (1+2*r) ((2^r)^10*L) (counter r (tests r P f))
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hL) (counter_width _ _)
    (FiniteCounting.counter_bounded_polynomial _ _ L hL (tests_size r w K P f hf hK hb))
  have h3' : (reflexiveProof r P f).symbols≤(2^37*leafSize w)*(2^(w+r))^108*K := by
    apply Nat.le_trans h3
    apply Nat.le_trans _ (raised r 36 _ (by omega) (by decide))
    have hh := GlobalConservationBounds.refl_substitution_polynomial r L
    simpa only [L,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  have h4 := Nat.mul_le_mul_left 10 (rule_symbols r w K P f hf hK hb)
  have h := prove_symbols_components r w P f hf
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at h0' h1 h2' h3' h4 ⊢
  omega

end MlkPsim.LK.VertexHistogramPredicateCertificates
