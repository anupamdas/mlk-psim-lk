import MlkPsim.LazyPortPadding
import MlkPsim.CountingEqualityJoin

/-! The actual original cut counter equals the lazy cut counter, although
these arrays have different balanced heights. Each component proof is used once. -/
namespace MlkPsim.LK.LazyCutCounterBridge
open CarrySave BalancedCarrySave PermutationCounting CountingEquality
open Expander Network CounterPaddingStructure

abbrev suffix (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :=
  padded (r+s) 1 (BoundaryCountingCertificates.cut r s g S)

def permutationProof (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [PermutationCounting.formula (r+s+1)
      (LazyBoundaryCertificates.paddedCut r s g S) (suffix r s g S)] :=
  DAG.castProof rfl (by rw [LazyPortPadding.paddedCut_permutation])
    (PermutationCounting.permutation (r+s+1) (LazyPortPadding.permutation r s)
      (LazyBoundaryCertificates.paddedCut r s g S))

def lazySuffix (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [PermutationCounting.formula (r+s+1)
      (LazyBoundaryCertificates.lazyCut r s g S) (suffix r s g S)] :=
  (composeRule (r+s+1) (LazyBoundaryCertificates.lazyCut r s g S)
    (LazyBoundaryCertificates.paddedCut r s g S) (suffix r s g S)).applyClosedTwo
      (LazyBoundaryCertificates.prove r s g S) (permutationProof r s g S)

def formula (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) : Formula :=
  pairEq (1+2*(r+s+1)) (PermutationCounting.counter (r+s)
    (BoundaryCountingCertificates.cut r s g S))
    (PermutationCounting.counter (r+s+1) (LazyBoundaryCertificates.lazyCut r s g S))

def joinRule (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [CounterPaddingCertificates.formula (r+s) 1 (BoundaryCountingCertificates.cut r s g S),
      PermutationCounting.formula (r+s+1) (LazyBoundaryCertificates.lazyCut r s g S) (suffix r s g S)]
      [formula r s g S] :=
  CountingEqualityJoin.joinRule (1+2*(r+s+1))
    (PermutationCounting.counter (r+s) (BoundaryCountingCertificates.cut r s g S))
    (PermutationCounting.counter (r+s+1) (suffix r s g S))
    (PermutationCounting.counter (r+s+1) (LazyBoundaryCertificates.lazyCut r s g S))
    (width_mono _ (by omega) (counter_width _ _)) (counter_width _ _) (counter_width _ _)

/-- Closed ordinary-LK proof, with no expansion assumption. -/
def prove (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [formula r s g S] :=
  (joinRule r s g S).applyClosedTwo
    (CounterPaddingCertificates.prove (r+s) 1 (BoundaryCountingCertificates.cut r s g S))
    (lazySuffix r s g S)

theorem formula_eval (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (v : Nat → Bool) : (formula r s g S).beval v=true ↔
      g.boundary (fun i => (S i).beval v)=g.lazyGraph.boundary (fun i => (S i).beval v) := by
  rw [formula,pairEq_eval _ _ _ v (width_mono _ (by omega) (counter_width _ _))
    (counter_width _ _),FiniteCounting.counter_value,FiniteCounting.counter_value,
    BoundaryCountingCertificates.cut_count,LazyBoundaryCertificates.lazyCut_count]

private theorem scaled_power_le (N a b C K : Nat) (hN : 1≤N) (hab : a≤b) :
    C*N^a*K≤C*N^b*K :=
  Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN hab))

theorem suffix_size (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) (i : Fin (2^(r+s+1))) :
    (suffix r s g S i).size≤6*K :=
  extend_bounded _ (6*K) (by omega) (BoundaryCountingCertificates.cut_size r s g S K hK hS) i.val

theorem bounded (R T K : Nat) (f : Family R) (hRT : R≤T) (hK : 1≤K)
    (hf : ∀i, (f i).size≤K) : PairBounded (PermutationCounting.counter R f) ((2^T)^10*K) := by
  have hb := FiniteCounting.counter_bounded_polynomial R f K hK hf
  have hm : (2^R)^10*K≤(2^T)^10*K := Nat.mul_le_mul_right K (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 1≤2) hRT) 10)
  exact ⟨BalancedCarrySave.bounded_mono _ hm hb.1,BalancedCarrySave.bounded_mono _ hm hb.2⟩

/-- Absolute coefficient independent of graph size, port degree, and input formulas. -/
def coefficient : Nat := 6*2^37 + 2^160*(LazyBoundaryCertificates.leafBudget+1) +
  4*2^162*(CountingSplit.splitLeafBudget+1) + 12*(6*2^46)

theorem prove_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (prove r s g S).symbols≤coefficient*(2^(r+s+1))^86*K := by
  let T := r+s+1
  let N := 2^T
  let M := N^10*(6*K)
  have hN : 1≤N := Nat.two_pow_pos T
  have hM : 1≤M := Nat.mul_le_mul (Nat.pow_pos hN : 1≤N^10) (by omega : 1≤6*K)
  have ho := BoundaryCountingCertificates.cut_size r s g S K hK hS
  have hl : ∀i, (LazyBoundaryCertificates.lazyCut r s g S i).size≤6*K :=
    fun i => Nat.le_trans (LazyBoundaryCertificates.lazyCut_size r s g S K hK hS i) (by omega)
  have hi : ∀i, (LazyBoundaryCertificates.paddedCut r s g S i).size≤6*K :=
    fun i => Nat.le_trans (LazyBoundaryCertificates.paddedCut_size r s g S K hK hS i) (by omega)
  have hs := suffix_size r s g S K hK hS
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
    exact Nat.le_trans h (scaled_power_le N 44 86 _ K hN (by decide))
  have hc : (composeRule T (LazyBoundaryCertificates.lazyCut r s g S)
      (LazyBoundaryCertificates.paddedCut r s g S) (suffix r s g S)).symbols≤
        (6*2^46)*N^86*K := by
    apply Nat.le_trans (transRule_symbols (1+2*T) M _ _ _ hM
      (counter_width _ _) (counter_width _ _) (counter_width _ _) hbl hbi hbs) ht
  have hj : (joinRule r s g S).symbols≤(6*2^46)*N^86*K := by
    exact Nat.le_trans (CountingEqualityJoin.joinRule_symbols (1+2*T) M _ _ _ hM
      (width_mono _ (by omega) (counter_width _ _)) (counter_width _ _) (counter_width _ _)
      hbo hbs hbl) ht
  have hp : (CounterPaddingCertificates.prove (r+s) 1
      (BoundaryCountingCertificates.cut r s g S)).symbols≤(6*2^37)*N^86*K := by
    have h := CounterPaddingCertificates.prove_symbols (r+s) 1 _ (6*K) (by omega) ho
    have he : 2^37*N^56*(6*K)=(6*2^37)*N^56*K := by ac_rfl
    change _≤2^37*N^56*(6*K) at h
    rw [he] at h
    exact Nat.le_trans h (scaled_power_le N 56 86 _ K hN (by decide))
  have hlp : (LazyBoundaryCertificates.prove r s g S).symbols≤
      (2^160*(LazyBoundaryCertificates.leafBudget+1))*N^86*K :=
    Nat.le_trans (LazyBoundaryCertificates.prove_symbols r s g S K hK hS)
      (scaled_power_le N 85 86 _ K hN (by decide))
  have hip : (permutationProof r s g S).symbols≤
      (4*2^162*(CountingSplit.splitLeafBudget+1))*N^86*K := by
    have h := permutation_symbols_polynomial T (LazyPortPadding.permutation r s)
      (LazyBoundaryCertificates.paddedCut r s g S) (4*K) (by omega)
      (LazyBoundaryCertificates.paddedCut_size r s g S K hK hS)
    simpa only [permutationProof,DAG.castProof_symbols,T,N,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have hls := applyClosedTwo_symbols_le
    (composeRule T (LazyBoundaryCertificates.lazyCut r s g S)
      (LazyBoundaryCertificates.paddedCut r s g S) (suffix r s g S))
      (LazyBoundaryCertificates.prove r s g S) (permutationProof r s g S)
  have hpr := applyClosedTwo_symbols_le (joinRule r s g S)
    (CounterPaddingCertificates.prove (r+s) 1 (BoundaryCountingCertificates.cut r s g S))
    (lazySuffix r s g S)
  change (lazySuffix r s g S).symbols≤_ at hls
  change (prove r s g S).symbols≤_ at hpr
  have hc6 := Nat.mul_le_mul_left 6 hc
  have hj6 := Nat.mul_le_mul_left 6 hj
  dsimp [coefficient]
  change (prove r s g S).symbols≤_ * N^86*K
  simp only [Nat.add_mul,Nat.mul_assoc] at hp hlp hip hc6 hj6 ⊢
  omega

end MlkPsim.LK.LazyCutCounterBridge
