import MlkPsim.ContractionBoundaryCertificates
import MlkPsim.LazyPortPadding
import MlkPsim.CountingEqualityJoin

/-! The actual original lifted cut counter equals the contracted cut counter, although
these arrays have different balanced heights. Each component proof is used once. -/
namespace MlkPsim.LK.ContractionCutCounterBridge
open CarrySave BalancedCarrySave PermutationCounting CountingEquality
open Expander Network CounterPaddingStructure

abbrev suffix (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (_hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :=
  padded (r+s) 1 (BoundaryCountingCertificates.cut r s g (ContractionLiftCertificates.lift hN S))

def permutationProof (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [PermutationCounting.formula (r+s+1)
      (ContractionBoundaryCertificates.originalCut r s n g hN S) (suffix r s n g hn hN S)] :=
  DAG.castProof rfl (by rw [LazyPortPadding.paddedCut_permutation])
    (PermutationCounting.permutation (r+s+1) (LazyPortPadding.permutation r s)
      (ContractionBoundaryCertificates.originalCut r s n g hN S))

def contractedSuffix (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [PermutationCounting.formula (r+s+1)
      (ContractionBoundaryCertificates.actualCut r s n g hN S) (suffix r s n g hn hN S)] :=
  (composeRule (r+s+1) (ContractionBoundaryCertificates.actualCut r s n g hN S)
    (ContractionBoundaryCertificates.originalCut r s n g hN S) (suffix r s n g hn hN S)).applyClosedTwo
      (ContractionBoundaryCertificates.prove r s n g hn hN S) (permutationProof r s n g hn hN S)

def formula (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (_hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) : Formula :=
  pairEq (1+2*(r+s+1)) (PermutationCounting.counter (r+s)
    (BoundaryCountingCertificates.cut r s g (ContractionLiftCertificates.lift hN S)))
    (PermutationCounting.counter (r+s+1) (ContractionBoundaryCertificates.actualCut r s n g hN S))

def joinRule (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [CounterPaddingCertificates.formula (r+s) 1 (BoundaryCountingCertificates.cut r s g (ContractionLiftCertificates.lift hN S)),
      PermutationCounting.formula (r+s+1) (ContractionBoundaryCertificates.actualCut r s n g hN S) (suffix r s n g hn hN S)]
      [formula r s n g hn hN S] :=
  CountingEqualityJoin.joinRule (1+2*(r+s+1))
    (PermutationCounting.counter (r+s) (BoundaryCountingCertificates.cut r s g (ContractionLiftCertificates.lift hN S)))
    (PermutationCounting.counter (r+s+1) (suffix r s n g hn hN S))
    (PermutationCounting.counter (r+s+1) (ContractionBoundaryCertificates.actualCut r s n g hN S))
    (width_mono _ (by omega) (counter_width _ _)) (counter_width _ _) (counter_width _ _)

/-- Closed ordinary-LK proof, with no expansion assumption. -/
def prove (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) :
    Proof [] [formula r s n g hn hN S] :=
  (joinRule r s n g hn hN S).applyClosedTwo
    (CounterPaddingCertificates.prove (r+s) 1 (BoundaryCountingCertificates.cut r s g (ContractionLiftCertificates.lift hN S)))
    (contractedSuffix r s n g hn hN S)

theorem formula_eval (r s n : Nat) (g : RotationGraph (2^r) (2^s))
    (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula) (v : Nat → Bool) :
    (formula r s n g hn hN S).beval v=true ↔
      g.boundary (fun i => (S (RotationGraph.Contraction.vertex hN i)).beval v)=
        (g.contract hN).boundary (fun i => (S i).beval v) := by
  rw [formula,pairEq_eval _ _ _ v (width_mono _ (by omega) (counter_width _ _))
    (counter_width _ _),FiniteCounting.counter_value,FiniteCounting.counter_value,
    BoundaryCountingCertificates.cut_count,ContractionBoundaryCertificates.actualCut_count r s n g hn hN]
  rfl

private theorem scaled_power_le (N a b C K : Nat) (hN : 1≤N) (hab : a≤b) :
    C*N^a*K≤C*N^b*K :=
  Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN hab))

theorem suffix_size (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula)
    (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) (i : Fin (2^(r+s+1))) :
    (suffix r s n g hn hN S i).size≤6*K :=
  extend_bounded _ (6*K) (by omega) (BoundaryCountingCertificates.cut_size r s g (ContractionLiftCertificates.lift hN S) K hK (fun i => hS (Expander.RotationGraph.Contraction.vertex hN i))) i.val

theorem bounded (R T K : Nat) (f : Family R) (hRT : R≤T) (hK : 1≤K)
    (hf : ∀i, (f i).size≤K) : PairBounded (PermutationCounting.counter R f) ((2^T)^10*K) := by
  have hb := FiniteCounting.counter_bounded_polynomial R f K hK hf
  have hm : (2^R)^10*K≤(2^T)^10*K := Nat.mul_le_mul_right K (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 1≤2) hRT) 10)
  exact ⟨BalancedCarrySave.bounded_mono _ hm hb.1,BalancedCarrySave.bounded_mono _ hm hb.2⟩

/-- Absolute coefficient independent of graph size, port degree, and input formulas. -/
def coefficient : Nat := 6*2^37 + 2^170*ContractionBoundaryCertificates.budgetConstant +
  4*2^162*(CountingSplit.splitLeafBudget+1) + 12*(6*2^46)

theorem prove_symbols (r s n : Nat) (g : RotationGraph (2^r) (2^s)) (hn : n≤2^r) (hN : 2^r≤2*n) (S : Fin n → Formula)
    (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s n g hn hN S).symbols≤coefficient*(2^(r+s+1))^86*K := by
  let T := r+s+1
  let N := 2^T
  let M := N^10*(6*K)
  have hpos : 1≤N := Nat.two_pow_pos T
  have hM : 1≤M := Nat.mul_le_mul (Nat.pow_pos hpos : 1≤N^10) (by omega : 1≤6*K)
  have ho := BoundaryCountingCertificates.cut_size r s g (ContractionLiftCertificates.lift hN S) K hK (fun i => hS (Expander.RotationGraph.Contraction.vertex hN i))
  have hl : ∀i, (ContractionBoundaryCertificates.actualCut r s n g hN S i).size≤6*K :=
    fun i => Nat.le_trans (ContractionBoundaryCertificates.actualAt_size g hN S K hK hS (LazyBoundaryCertificates.decode r s i)) (by omega)
  have hi : ∀i, (ContractionBoundaryCertificates.originalCut r s n g hN S i).size≤6*K :=
    fun i => Nat.le_trans (LazyBoundaryCertificates.paddedCut_size r s g (ContractionLiftCertificates.lift hN S) K hK (fun i => hS (Expander.RotationGraph.Contraction.vertex hN i)) i) (by omega)
  have hs := suffix_size r s n g hn hN S K hK hS
  have hbo := bounded (r+s) T (6*K) _ (by omega) (by omega) ho
  have hbl := bounded T T (6*K) _ (by omega) (by omega) hl
  have hbi := bounded T T (6*K) _ (by omega) (by omega) hi
  have hbs := bounded T T (6*K) _ (by omega) (by omega) hs
  have ht : M*transBudget (1+2*T)≤(6*2^46)*N^86*K := by
    have h := Nat.mul_le_mul_left M (GlobalConservationBounds.transBudget_polynomial T)
    have he : M*(2^46*N^34)=(6*2^46)*N^44*K := by
      change (N^10*(6*K))*(2^46*N^34)=(6*2^46)*N^44*K
      rw [show (44:Nat)=10+34 from rfl,Nat.pow_add N 10 34]
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    change M*transBudget (1+2*T)≤M*(2^46*N^34) at h
    rw [he] at h
    exact Nat.le_trans h (scaled_power_le N 44 86 _ K hpos (by decide))
  have hc : (composeRule T (ContractionBoundaryCertificates.actualCut r s n g hN S)
      (ContractionBoundaryCertificates.originalCut r s n g hN S) (suffix r s n g hn hN S)).symbols≤
        (6*2^46)*N^86*K := by
    apply Nat.le_trans (transRule_symbols (1+2*T) M _ _ _ hM
      (counter_width _ _) (counter_width _ _) (counter_width _ _) hbl hbi hbs) ht
  have hj : (joinRule r s n g hn hN S).symbols≤(6*2^46)*N^86*K := by
    exact Nat.le_trans (CountingEqualityJoin.joinRule_symbols (1+2*T) M _ _ _ hM
      (width_mono _ (by omega) (counter_width _ _)) (counter_width _ _) (counter_width _ _)
      hbo hbs hbl) ht
  have hp : (CounterPaddingCertificates.prove (r+s) 1
      (BoundaryCountingCertificates.cut r s g (ContractionLiftCertificates.lift hN S))).symbols≤(6*2^37)*N^86*K := by
    have h := CounterPaddingCertificates.prove_symbols (r+s) 1 _ (6*K) (by omega) ho
    have he : 2^37*N^56*(6*K)=(6*2^37)*N^56*K := by ac_rfl
    change _≤2^37*N^56*(6*K) at h
    rw [he] at h
    exact Nat.le_trans h (scaled_power_le N 56 86 _ K hpos (by decide))
  have hlp : (ContractionBoundaryCertificates.prove r s n g hn hN S).symbols≤
      (2^170*ContractionBoundaryCertificates.budgetConstant)*N^86*K :=
    Nat.le_trans (ContractionBoundaryCertificates.prove_symbols r s n g hn hN S K hK hS)
      (Nat.le_refl _)
  have hip : (permutationProof r s n g hn hN S).symbols≤
      (4*2^162*(CountingSplit.splitLeafBudget+1))*N^86*K := by
    have h := permutation_symbols_polynomial T (LazyPortPadding.permutation r s)
      (ContractionBoundaryCertificates.originalCut r s n g hN S) (4*K) (by omega)
      (LazyBoundaryCertificates.paddedCut_size r s g (ContractionLiftCertificates.lift hN S) K hK (fun i => hS (Expander.RotationGraph.Contraction.vertex hN i)))
    simpa only [permutationProof,DAG.castProof_symbols,T,N,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have hls := applyClosedTwo_symbols_le
    (composeRule T (ContractionBoundaryCertificates.actualCut r s n g hN S)
      (ContractionBoundaryCertificates.originalCut r s n g hN S) (suffix r s n g hn hN S))
      (ContractionBoundaryCertificates.prove r s n g hn hN S) (permutationProof r s n g hn hN S)
  have hpr := applyClosedTwo_symbols_le (joinRule r s n g hn hN S)
    (CounterPaddingCertificates.prove (r+s) 1 (BoundaryCountingCertificates.cut r s g (ContractionLiftCertificates.lift hN S)))
    (contractedSuffix r s n g hn hN S)
  change (contractedSuffix r s n g hn hN S).symbols≤_ at hls
  change (prove r s n g hn hN S).symbols≤_ at hpr
  have hc6 := Nat.mul_le_mul_left 6 hc
  have hj6 := Nat.mul_le_mul_left 6 hj
  dsimp [coefficient]
  change (prove r s n g hn hN S).symbols≤_ * N^86*K
  simp only [Nat.add_mul,Nat.mul_assoc] at hp hlp hip hc6 hj6 ⊢
  omega

end MlkPsim.LK.ContractionCutCounterBridge
