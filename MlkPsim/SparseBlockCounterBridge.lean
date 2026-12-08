import MlkPsim.CounterTransposeCertificates
import MlkPsim.GatedHistogramPartition
import MlkPsim.LazyCutCounterBridge

/-! An actual LK bridge from a counter to one designated position in each
dyadic block. Matrix transposition makes the remaining entries a false suffix. -/
namespace MlkPsim.LK.SparseBlockCounterBridge
open CarrySave BalancedCarrySave PermutationCounting CountingEquality CounterPaddingStructure
open Network

def matrix (r w : Nat) (S : Family r) : Fin (2^r) → Fin (2^w) → Formula :=
  fun i j => if j.val=0 then S i else .bot

def selected (r w : Nat) (S : Family r) : Family (r+w) :=
  CounterTransposeCertificates.rows r w (matrix r w S)

theorem selected_counter (r w : Nat) (S : Family r) :
    counter (r+w) (selected r w S)=
      build (w+r) (GatedHistogramPartition.selectedArray w (extend S)) := by
  rw [Nat.add_comm w r]
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hp : i/2^w<2^r := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by
    simpa only [Nat.pow_add] using hi)
  simp only [selected,CounterTransposeCertificates.rows,matrix,BoundaryCountingCertificates.decode,
    Grid.row,Grid.col,Fin.coe_cast,GatedHistogramPartition.selectedArray,CounterBlockStructure.flat,
    GatedHistogramPartition.selected,extend_below _ _ hp]

theorem columns_padded (r w : Nat) (S : Family r) :
    CounterTransposeCertificates.columns r w (matrix r w S)=padded r w S := by
  funext i
  simp only [CounterTransposeCertificates.columns,matrix,BoundaryCountingCertificates.decode,
    Grid.row,Grid.col,Fin.coe_cast,padded]
  by_cases hi : i.val<2^r
  · simp only [Nat.div_eq_of_lt hi,↓reduceIte,extend_below S i.val hi]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hi)
  · have hd : i.val/2^r≠0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_not_gt hi) (Nat.two_pow_pos r))
    simp only [hd,↓reduceIte,extend,dif_neg hi]

def permutationProof (r w : Nat) (S : Family r) :
    Proof [] [PermutationCounting.formula (r+w) (selected r w S) (padded r w S)] :=
  DAG.castProof rfl (by rw [CounterTransposeCertificates.formula,columns_padded]; rfl)
    (CounterTransposeCertificates.prove r w (matrix r w S))

def formula (r w : Nat) (S : Family r) : Formula :=
  pairEq (1+2*(r+w)) (counter r S) (counter (r+w) (selected r w S))

def joinRule (r w : Nat) (S : Family r) :
    Proof [CounterPaddingCertificates.formula r w S,
      PermutationCounting.formula (r+w) (selected r w S) (padded r w S)] [formula r w S] :=
  CountingEqualityJoin.joinRule _ _ _ _
    (width_mono _ (by omega) (counter_width r S)) (counter_width _ _) (counter_width _ _)

def prove (r w : Nat) (S : Family r) : Proof [] [formula r w S] :=
  (joinRule r w S).applyClosedTwo (CounterPaddingCertificates.prove r w S) (permutationProof r w S)

theorem formula_eval (r w : Nat) (S : Family r) (v : Nat → Bool) :
    (formula r w S).beval v=true ↔
      Counting.count (fun i => (S i).beval v)=
        pairValue v (build (w+r) (GatedHistogramPartition.selectedArray w (extend S))) := by
  rw [formula,pairEq_eval _ _ _ v (width_mono _ (by omega) (counter_width r S)) (counter_width _ _),
    selected_counter,FiniteCounting.counter_value]

theorem selected_size (r w K : Nat) (S : Family r) (hK : 1≤K) (hS : ∀i, (S i).size≤K)
    (i : Fin (2^(r+w))) : (selected r w S i).size≤K := by
  unfold selected CounterTransposeCertificates.rows matrix
  split
  · exact hS _
  · exact hK

def coefficient : Nat := 2^37+2^162*(CountingSplit.splitLeafBudget+1)+6*2^46

theorem prove_symbols (r w K : Nat) (S : Family r) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r w S).symbols≤coefficient*(2^(r+w))^86*K := by
  let N := 2^(r+w)
  let M := N^10*K
  have hN : 1≤N := Nat.two_pow_pos _
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos hN) hK
  have h0 := LazyCutCounterBridge.bounded r (r+w) K S (by omega) hK hS
  have h1 := LazyCutCounterBridge.bounded (r+w) (r+w) K (selected r w S) (Nat.le_refl _) hK
    (selected_size r w K S hK hS)
  have h2 := LazyCutCounterBridge.bounded (r+w) (r+w) K (padded r w S) (Nat.le_refl _) hK
    (fun i => extend_bounded S K hK hS i.val)
  have hj := CountingEqualityJoin.joinRule_symbols (1+2*(r+w)) M _ _ _ hM
    (width_mono _ (by omega) (counter_width r S)) (counter_width _ _) (counter_width _ _) h0 h2 h1
  have ht := GlobalConservationBounds.trans_substitution_polynomial (r+w) K
  have hj' : (joinRule r w S).symbols≤2^46*N^86*K :=
    Nat.le_trans hj (Nat.le_trans ht (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hN (by decide : 44≤86)))))
  have hp := CounterPaddingCertificates.prove_symbols r w S K hK hS
  have hp' : (CounterPaddingCertificates.prove r w S).symbols≤2^37*N^86*K :=
    Nat.le_trans hp (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hN (by decide : 56≤86))))
  have hq : (permutationProof r w S).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*N^86*K := by
    simp only [permutationProof,DAG.castProof_symbols]
    exact CounterTransposeCertificates.prove_symbols r w K _ hK (by
      intro i j
      unfold matrix
      split
      · exact hS _
      · exact hK)
  have hc := applyClosedTwo_symbols_le (joinRule r w S)
    (CounterPaddingCertificates.prove r w S) (permutationProof r w S)
  change (prove r w S).symbols≤_ at hc
  simp only [coefficient,Nat.add_mul,Nat.mul_assoc] at hj' hp' hq ⊢
  dsimp only [N] at *
  omega

end MlkPsim.LK.SparseBlockCounterBridge
