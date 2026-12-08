import MlkPsim.HistogramMarginalRule
import MlkPsim.PortReplicationCertificates
import MlkPsim.SparseBlockCounterBridge
import MlkPsim.EdgeHistogramLayout

/-! Complete ordinary-LK row marginals of the actual separate edge-bin
counters, ending at an explicit repetition of the original vertex counter. -/
namespace MlkPsim.LK.EdgeHistogramRowCertificates
open CarrySave BalancedCarrySave PermutationCounting CountingEquality HistogramMarginalRule
open Expander Network

def vertexBin (r w : Nat) (f : Fin (2^r) → Word) (a : Nat) : Family r :=
  fun v => HistogramPartition.label w a (f v)

def counts (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (a : Nat) : Nat → Pair
  | 0 => counter (r+s) (EdgeHistogramMarginals.source r s w f a)
  | 1 => PortReplicationCertificates.repeated r s (counter r (vertexBin r w f a)) (counter_width _ _)
  | 2 => counter (w+(r+s)) (EdgeHistogramLayout.byBin r s w g f a)
  | 3 => counter (w+(r+s)) (EdgeHistogramLayout.byPort r s w g f a)
  | 4 => build (w+(r+s)) (GatedHistogramPartition.selectedArray w (extend (EdgeHistogramMarginals.source r s w f a)))
  | _ => build (w+(r+s)) HistogramPartition.zero

theorem counts_widths (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (a : Nat) :
    Widths (r+s) (w+(r+s)) (counts r s w g f a) := by
  intro k hk
  have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact counter_width _ _
  · exact PortReplicationCertificates.repeated_width _ _ _ _
  all_goals exact build_width _ _

def marginalProof (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (a : Nat) :
    Proof [] [BalancedSumCertificates.sumEq (1+2*(w+(r+s)))
      (counts r s w g f a 3) (counts r s w g f a 5) (counts r s w g f a 4) (counts r s w g f a 5)] :=
  DAG.castProof rfl (by simp only [counts,EdgeHistogramLayout.byPort_counter]; rfl)
    (EdgeHistogramMarginals.prove r s w g f hf a)

def sparseProof (r s w : Nat) (f : Fin (2^r) → Word) (a : Nat) :
    Proof [] [pairEq (1+2*(w+(r+s))) (counter (r+s) (EdgeHistogramMarginals.source r s w f a))
      (build (w+(r+s)) (GatedHistogramPartition.selectedArray w (extend (EdgeHistogramMarginals.source r s w f a))))] :=
  DAG.castProof rfl (by rw [SparseBlockCounterBridge.formula,SparseBlockCounterBridge.selected_counter,
    Nat.add_comm (r+s) w])
    (SparseBlockCounterBridge.prove (r+s) w (EdgeHistogramMarginals.source r s w f a))

def premisesProof (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (a : Nat) :
    Proof [] [premises (r+s) (w+(r+s)) (counts r s w g f a)] :=
  .andR _ _ (EdgeHistogramLayout.prove r s w g f a)
    (.andR _ _ (marginalProof r s w g f hf a)
      (.andR _ _ (sparseProof r s w f a) (PortReplicationCertificates.histogramProof r s w f a)))

def rule (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (a : Nat) :
    Proof [premises (r+s) (w+(r+s)) (counts r s w g f a)]
      [conclusion (w+(r+s)) (counts r s w g f a)] :=
  HistogramMarginalRule.rule _ _ (by omega) _ (counts_widths r s w g f a)

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (a : Nat) : Formula :=
  conclusion (w+(r+s)) (counts r s w g f a)

def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (a : Nat) : Proof [] [formula r s w g f a] :=
  (rule r s w g f a).applyClosed (premisesProof r s w g f hf a)

theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) (v : Nat → Bool) :
    (formula r s w g f a).beval v=true ↔
      sumRange (2^w) (fun b => Counting.count (fun i => (EdgeHistogramCertificates.bin r s w g f a b i).beval v))=
        2^s*Counting.count (fun i => (HistogramPartition.label w a (f i)).beval v) := by
  simp only [formula,conclusion,counts]
  rw [pairEq_eval _ _ _ v (counter_width _ _)
    (CounterPaddingStructure.width_mono _ (by omega) (PortReplicationCertificates.repeated_width r s _ _))]
  simp only [counts,EdgeHistogramLayout.byBin_counter,WeightedPairSum.conservation,
    EdgeHistogramLayout.binLeaves,PortReplicationCertificates.repeated_value,FiniteCounting.counter_value,vertexBin]

theorem bin_size (r s w a b K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (i : Fin (2^(r+s))) :
    (EdgeHistogramCertificates.bin r s w g f a b i).size≤(20*w+3)*K := by
  have h0 := HistogramPartition.label_size w a K (f (BoundaryCountingCertificates.decode r s i).1) hK (hb _)
  have h1 := HistogramPartition.label_size w b K (f (g.rotate (BoundaryCountingCertificates.decode r s i)).1) hK (hb _)
  change (HistogramPartition.label w _ _).size+(HistogramPartition.label w _ _).size+1≤_
  rw [show (20*w+3)*K=2*((10*w+1)*K)+K by
    rw [show 20*w+3=2*(10*w+1)+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]]
  omega

theorem counts_bounded (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (k : Nat) :
    PairBounded (counts r s w g f a k) ((2^(w+(r+s)))^10*((20*w+3)*K)) := by
  let L := (20*w+3)*K
  have hL : 1≤L := Nat.mul_pos (by omega) hK
  have hv (v : Fin (2^r)) : (vertexBin r w f a v).size≤L :=
    Nat.le_trans (HistogramPartition.label_size w a K (f v) hK (hb v)) (Nat.mul_le_mul_right K (by omega))
  have hs (i : Fin (2^(r+s))) : (EdgeHistogramMarginals.source r s w f a i).size≤L := hv _
  have hr : (2^(r+s))^10*L≤(2^(w+(r+s)))^10*L := Nat.mul_le_mul_right L
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r+s≤w+(r+s))) 10)
  unfold counts
  split
  · exact LazyCutCounterBridge.bounded _ _ _ _ (by omega) hL hs
  · have h := PortReplicationCertificates.repeated_bounded r s ((2^r)^10*L) (counter r (vertexBin r w f a)) (counter_width _ _)
      (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) hL) (FiniteCounting.counter_bounded_polynomial r _ L hL hv)
    have he : (2^s)^10*((2^r)^10*L)=(2^(r+s))^10*L := by rw [Nat.pow_add,Nat.mul_pow]; ac_rfl
    rw [he] at h
    exact ⟨BalancedCarrySave.bounded_mono _ hr h.1,BalancedCarrySave.bounded_mono _ hr h.2⟩
  · exact FiniteCounting.counter_bounded_polynomial _ _ L hL (fun i => bin_size r s w a _ K g f hK hb _)
  · exact FiniteCounting.counter_bounded_polynomial _ _ L hL (fun i => bin_size r s w a _ K g f hK hb _)
  · apply build_bounded_polynomial _ _ L hL
    intro i _
    dsimp only [GatedHistogramPartition.selectedArray,CounterBlockStructure.flat,GatedHistogramPartition.selected]
    split
    · exact extend_bounded _ L hL hs _
    · exact hL
  · exact build_bounded_polynomial _ _ L hL (fun _ _ => hL)

theorem rule_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (rule r s w g f a).symbols≤(2^110*(20*w+3))*(2^(w+(r+s)))^108*K := by
  have h := HistogramMarginalRule.rule_symbols (r+s) (w+(r+s)) ((2^(w+(r+s)))^10*((20*w+3)*K))
    (by omega) _ (counts_widths r s w g f a)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK)) (counts_bounded r s w a K g f hK hb)
  simpa only [rule,show (108:Nat)=98+10 from rfl,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem prove_symbols_components (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (a : Nat) :
    (prove r s w g f hf a).symbols≤
      (EdgeHistogramLayout.prove r s w g f a).symbols+(EdgeHistogramMarginals.prove r s w g f hf a).symbols+
      (SparseBlockCounterBridge.prove (r+s) w (EdgeHistogramMarginals.source r s w f a)).symbols+
      (PortReplicationCertificates.histogramProof r s w f a).symbols+10*(rule r s w g f a).symbols := by
  have h := Proof.applyClosed_symbols (rule r s w g f a) (premisesProof r s w g f hf a)
  have he := (rule r s w g f a).endSize_le_symbols
  change (prove r s w g f hf a).symbols=_ at h
  simp only [premisesProof,marginalProof,sparseProof,DAG.castProof_symbols,Proof.symbols,ctxSize_cons,
    show ctxSize []=0 from rfl,premises,Formula.size] at h
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,premises,Formula.size] at he
  omega

def coefficient (w : Nat) : Nat :=
  2^162*(CountingSplit.splitLeafBudget+1)*(20*w+3)+
  2^(153+85*w)*(GatedHistogramPartition.leafBound w+GatedHistogramPartition.localBudget w+1)*(10*w+1)+
  SparseBlockCounterBridge.coefficient*(10*w+1)+
  2^162*(CountingSplit.splitLeafBudget+1)*(10*w+1)+10*2^110*(20*w+3)

theorem prove_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f hf a).symbols≤coefficient w*(2^(w+(r+s)))^108*K := by
  have raised (u d C : Nat) (hu : u≤w+(r+s)) (hd : d≤108) :
      C*(2^u)^d*K≤C*(2^(w+(r+s)))^108*K := Nat.mul_le_mul_right K (Nat.mul_le_mul_left C
        (Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hu) d)
          (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd)))
  have h0 := Nat.le_trans (EdgeHistogramLayout.prove_symbols r s w g f a K hK hb)
    (raised _ _ _ (Nat.le_refl _) (by decide))
  have h1 := Nat.le_trans (EdgeHistogramMarginals.prove_symbols r s w g f hf a K hK hb)
    (raised _ _ _ (by omega) (by decide))
  have h2 := SparseBlockCounterBridge.prove_symbols (r+s) w ((10*w+1)*K)
    (EdgeHistogramMarginals.source r s w f a) (Nat.mul_pos (by omega) hK)
    (fun i => HistogramPartition.label_size w a K _ hK (hb _))
  have h2' : (SparseBlockCounterBridge.prove (r+s) w (EdgeHistogramMarginals.source r s w f a)).symbols≤
      (SparseBlockCounterBridge.coefficient*(10*w+1))*(2^(w+(r+s)))^108*K := by
    have h := raised ((r+s)+w) 86 (SparseBlockCounterBridge.coefficient*(10*w+1)) (by omega) (by decide)
    apply Nat.le_trans _ h
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2
  have h3 := Nat.le_trans (PortReplicationCertificates.histogramProof_symbols r s w a K f hK hb)
    (raised _ _ _ (by omega) (by decide))
  have h4 := Nat.mul_le_mul_left 10 (rule_symbols r s w a K g f hK hb)
  have h := prove_symbols_components r s w g f hf a
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at h0 h1 h2' h3 h4 ⊢
  omega

end MlkPsim.LK.EdgeHistogramRowCertificates
