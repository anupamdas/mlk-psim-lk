import MlkPsim.PredicateCutCounterBridge
import MlkPsim.CounterEqualitySymmetry
import MlkPsim.EdgeHistogramRowCertificates

/-! Complete ordinary-LK arbitrary-predicate cut identity: the filtered actual
separate edge-bin counter equals the original boundary counter. -/
namespace MlkPsim.LK.EdgeHistogramPredicateCertificates
open CarrySave BalancedCarrySave PermutationCounting CountingEquality HistogramMarginalRule
open Expander Network PredicateCutHistogram
open ThresholdHistogramCertificates (jointWords jointWords_length)

def counts (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Nat → Pair
  | 0 => counter (r+s) (PredicateCutCounterBridge.tests r s w P g f)
  | 1 => counter (r+s) (PredicateCutCounterBridge.cut r s w P g f)
  | 2 => counter (2*w+(r+s)) (JointHistogramBridge.binAt r s w g f (crossing w P))
  | 3 => counter (2*w+(r+s)) (JointHistogramBridge.jointAt r s w g f (crossing w P))
  | 4 => build (2*w+(r+s)) (GatedHistogramPartition.selectedArray (2*w) (extend (PredicateCutCounterBridge.tests r s w P g f)))
  | _ => build (2*w+(r+s)) HistogramPartition.zero

theorem counts_widths (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Widths (r+s) (2*w+(r+s)) (counts r s w P g f) := by
  intro j hj
  have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact build_width _ _

theorem selected_tests (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    build (2*w+(r+s)) (GatedHistogramPartition.selectedArray (2*w)
      (fun i => PredicateHistogramCertificates.test (crossing w P) (jointWords r s w g f i)))=
      counts r s w P g f 4 := by
  apply CounterBlockStructure.build_congr
  intro i hi
  have hp : i/2^(2*w)<2^(r+s) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (2*w))).mpr (by
    simpa only [Nat.pow_add,Nat.mul_comm] using hi)
  simp only [GatedHistogramPartition.selectedArray,CounterBlockStructure.flat,
    GatedHistogramPartition.selected,extend_below _ _ hp,PredicateCutCounterBridge.tests]

def labelProof (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [pairEq (1+2*(2*w+(r+s))) (counts r s w P g f 2) (counts r s w P g f 3)] :=
  CounterEqualitySymmetry.prove _ _ _ (JointHistogramBridge.prove r s w g f hf (crossing w P))

def marginalProof (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [BalancedSumCertificates.sumEq (1+2*(2*w+(r+s)))
      (counts r s w P g f 3) (counts r s w P g f 5) (counts r s w P g f 4) (counts r s w P g f 5)] :=
  DAG.castProof rfl (by
    simp only [boundaryFormula,PredicateHistogramCertificates.formula,selected_tests]
    simp only [counts,JointHistogramBridge.joint_counter])
    (boundaryProof r s w P g f hf)

def sparseProof (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [] [pairEq (1+2*(2*w+(r+s))) (counts r s w P g f 0) (counts r s w P g f 4)] :=
  DAG.castProof rfl (by rw [SparseBlockCounterBridge.formula,SparseBlockCounterBridge.selected_counter,
    Nat.add_comm (r+s) (2*w)]; rfl)
    (SparseBlockCounterBridge.prove (r+s) (2*w) (PredicateCutCounterBridge.tests r s w P g f))

def premisesProof (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    Proof [] [premises (r+s) (2*w+(r+s)) (counts r s w P g f)] :=
  .andR _ _ (labelProof r s w P g f hf)
    (.andR _ _ (marginalProof r s w P g f hf)
      (.andR _ _ (sparseProof r s w P g f) (PredicateCutCounterBridge.prove r s w P g f hf)))

def rule (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [premises (r+s) (2*w+(r+s)) (counts r s w P g f)]
      [conclusion (2*w+(r+s)) (counts r s w P g f)] :=
  HistogramMarginalRule.rule _ _ (by omega) _ (counts_widths r s w P g f)

def formula (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  conclusion (2*w+(r+s)) (counts r s w P g f)

def prove (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) : Proof [] [formula r s w P g f] :=
  (rule r s w P g f).applyClosed (premisesProof r s w P g f hf)

theorem formula_eval (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (formula r s w P g f).beval v=true ↔
      Counting.count (fun i => (JointHistogramBridge.binAt r s w g f (crossing w P) i).beval v)=
        g.boundary ((fun i => P (value v (f i)))) := by
  simp only [formula,conclusion,counts]
  rw [pairEq_eval _ _ _ v (counter_width _ _)
    (CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _)),
    FiniteCounting.counter_value,FiniteCounting.counter_value,PredicateCutCounterBridge.cut,BoundaryCountingCertificates.cut_count]
  simp only [PredicateHistogramCertificates.test_eval]

def leafSizeBound (w : Nat) : Nat := 20*w+3+PredicateCutCounterBridge.leafSizeBound w

theorem test_cut_sizes (r s w : Nat) (P : Nat → Bool) (K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (i : Fin (2^(r+s))) :
    (PredicateCutCounterBridge.tests r s w P g f i).size≤PredicateCutCounterBridge.leafSizeBound w*K ∧
      (PredicateCutCounterBridge.cut r s w P g f i).size≤PredicateCutCounterBridge.leafSizeBound w*K := by
  rw [←PredicateCutCounterBridge.separate_cut r s w P g f hf i]
  exact PredicateCutCounterBridge.local_sizes w P K _ (jointWords_length r s w g f hf _) hK
    (JointHistogramBridge.jointWords_bounded r s w K g f hK hb _)

theorem counts_bounded (r s w : Nat) (P : Nat → Bool) (K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (j : Nat) :
    PairBounded (counts r s w P g f j) ((2^(2*w+(r+s)))^10*(leafSizeBound w*K)) := by
  let L := leafSizeBound w*K
  have hL : 1≤L := Nat.mul_pos (by unfold leafSizeBound; omega) hK
  have hm : PredicateCutCounterBridge.leafSizeBound w*K≤L := Nat.mul_le_mul_right K (by unfold leafSizeBound; omega)
  have hn : (20*w+3)*K≤L := Nat.mul_le_mul_right K (by unfold leafSizeBound; omega)
  have hs (i : Fin (2^(r+s))) := test_cut_sizes r s w P K g f hf hK hb i
  unfold counts
  split
  · exact LazyCutCounterBridge.bounded _ _ L _ (by omega) hL (fun i => Nat.le_trans (hs i).1 hm)
  · exact LazyCutCounterBridge.bounded _ _ L _ (by omega) hL (fun i => Nat.le_trans (hs i).2 hm)
  · exact FiniteCounting.counter_bounded_polynomial _ _ L hL
      (fun i => Nat.le_trans (JointHistogramBridge.binAt_size r s w K g f _ hK hb i) hn)
  · exact FiniteCounting.counter_bounded_polynomial _ _ L hL
      (fun i => Nat.le_trans (JointHistogramBridge.jointAt_size r s w K g f _ hK hb i) hn)
  · apply build_bounded_polynomial _ _ L hL
    intro i _
    dsimp only [GatedHistogramPartition.selectedArray,CounterBlockStructure.flat,GatedHistogramPartition.selected]
    split
    · exact extend_bounded _ L hL (fun i => Nat.le_trans (hs i).1 hm) _
    · exact hL
  · exact build_bounded_polynomial _ _ L hL (fun _ _ => hL)

theorem rule_symbols (r s w : Nat) (P : Nat → Bool) (K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (rule r s w P g f).symbols≤(2^110*leafSizeBound w)*(2^(2*w+(r+s)))^108*K := by
  have h := HistogramMarginalRule.rule_symbols (r+s) (2*w+(r+s)) ((2^(2*w+(r+s)))^10*(leafSizeBound w*K))
    (by omega) _ (counts_widths r s w P g f)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by unfold leafSizeBound; omega) hK))
    (counts_bounded r s w P K g f hf hK hb)
  simpa only [rule,show (108:Nat)=98+10 from rfl,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem prove_symbols_components (r s w : Nat) (P : Nat → Bool) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) :
    (prove r s w P g f hf).symbols≤(labelProof r s w P g f hf).symbols+(boundaryProof r s w P g f hf).symbols+
      (SparseBlockCounterBridge.prove (r+s) (2*w) (PredicateCutCounterBridge.tests r s w P g f)).symbols+
      (PredicateCutCounterBridge.prove r s w P g f hf).symbols+10*(rule r s w P g f).symbols := by
  have h := Proof.applyClosed_symbols (rule r s w P g f) (premisesProof r s w P g f hf)
  have he := (rule r s w P g f).endSize_le_symbols
  change (prove r s w P g f hf).symbols=_ at h
  simp only [premisesProof,marginalProof,sparseProof,DAG.castProof_symbols,Proof.symbols,ctxSize_cons,
    show ctxSize []=0 from rfl,premises,Formula.size] at h
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,premises,Formula.size] at he
  omega

def coefficient (w : Nat) : Nat :=
  2^156*(20*w+JointHistogramBridge.leafBudget w+4)+CounterEqualitySymmetry.coefficient*(20*w+3)+
  2^(153+85*(2*w))*(PredicateHistogramCertificates.leafBound (2*w)+PredicateHistogramCertificates.localBudget (2*w)+1)+
  SparseBlockCounterBridge.coefficient*PredicateCutCounterBridge.leafSizeBound w+
  2^156*(PredicateCutCounterBridge.leafSizeBound w+PredicateCutCounterBridge.localBudget w+1)+
  10*2^110*leafSizeBound w

theorem prove_symbols (r s w : Nat) (P : Nat → Bool) (K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w P g f hf).symbols≤coefficient w*(2^(2*w+(r+s)))^108*K := by
  have raised (u d C : Nat) (hu : u≤2*w+(r+s)) (hd : d≤108) :
      C*(2^u)^d*K≤C*(2^(2*w+(r+s)))^108*K := Nat.mul_le_mul_right K (Nat.mul_le_mul_left C
        (Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hu) d)
          (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd)))
  have hj := Nat.le_trans (JointHistogramBridge.prove_symbols r s w K g f hf (crossing w P) hK hb)
    (raised _ _ _ (Nat.le_refl _) (by decide))
  have hs := CounterEqualitySymmetry.prove_symbols (2*w+(r+s)) ((20*w+3)*K) _ _
    (JointHistogramBridge.prove r s w g f hf (crossing w P)) (Nat.mul_pos (by omega) hK)
    (JointHistogramBridge.jointAt_size r s w K g f _ hK hb) (JointHistogramBridge.binAt_size r s w K g f _ hK hb)
  have hr := raised (2*w+(r+s)) 44 (CounterEqualitySymmetry.coefficient*(20*w+3)) (Nat.le_refl _) (by decide)
  have h0 : (labelProof r s w P g f hf).symbols≤
      (2^156*(20*w+JointHistogramBridge.leafBudget w+4)+CounterEqualitySymmetry.coefficient*(20*w+3))*
        (2^(2*w+(r+s)))^108*K := by
    change (labelProof r s w P g f hf).symbols≤_ at hs
    rw [show CounterEqualitySymmetry.coefficient*(2^(2*w+(r+s)))^44*((20*w+3)*K)=
      (CounterEqualitySymmetry.coefficient*(20*w+3))*(2^(2*w+(r+s)))^44*K by ac_rfl] at hs
    simp only [Nat.add_mul,Nat.mul_assoc] at hj hs hr ⊢
    omega
  have h1 := Nat.le_trans (boundaryProof_symbols r s w P K g f hf hK hb) (raised _ _ _ (by omega) (by decide))
  have h2 := SparseBlockCounterBridge.prove_symbols (r+s) (2*w) (PredicateCutCounterBridge.leafSizeBound w*K) _
    (Nat.mul_pos (by unfold PredicateCutCounterBridge.leafSizeBound; omega) hK)
    (fun i => (test_cut_sizes r s w P K g f hf hK hb i).1)
  have h2' : (SparseBlockCounterBridge.prove (r+s) (2*w) (PredicateCutCounterBridge.tests r s w P g f)).symbols≤
      (SparseBlockCounterBridge.coefficient*PredicateCutCounterBridge.leafSizeBound w)*(2^(2*w+(r+s)))^108*K := by
    apply Nat.le_trans _ (raised ((r+s)+2*w) 86 _ (by omega) (by decide))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2
  have h3 := Nat.le_trans (PredicateCutCounterBridge.prove_symbols r s w P K g f hf hK hb)
    (raised _ _ _ (by omega) (by decide))
  have h4 := Nat.mul_le_mul_left 10 (rule_symbols r s w P K g f hf hK hb)
  have h := prove_symbols_components r s w P g f hf
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at h0 h1 h2' h3 h4 ⊢
  omega

end MlkPsim.LK.EdgeHistogramPredicateCertificates
