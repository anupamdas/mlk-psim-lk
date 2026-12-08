import MlkPsim.ColumnRoundingReencoding
import MlkPsim.BoundaryPerturbationPolynomial

set_option maxRecDepth 4096

namespace MlkPsim.LK.ColumnRoundingReencoding
local notation "roundingCost" => 2^192*(BalancedCountingCertificates.leafBudget+1)*(BoundaryRoundingCertificates.leafCoefficient+LocalBoundaryRounding.leafBudget+1)
open CarrySave BalancedCarrySave PermutationCounting CountingEquality Expander
open BoundaryCountingCertificates (cut)
attribute [local irreducible] BalancedCountingCertificates.leafBudget CountingSplit.splitLeafBudget
  SparseBlockCounterBridge.coefficient

def pairBound (r u s K : Nat) := 625^2*((2^(r+u+s+2))^10*(9*K))
theorem pairBound_pos (r u s K : Nat) (hK : 1≤K) : 1≤pairBound r u s K :=
  Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega))

theorem bounds (r u s K : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u))
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hS : ∀i, (S i).size≤K) :
    PairBounded (lifted r u s g H) (pairBound r u s K) ∧
    PairBounded (left r u s g H) (pairBound r u s K) ∧
    PairBounded (right r u s g H S) (pairBound r u s K) := by
  let L := (2^(r+u+s+2))^10*(9*K)
  have h9 : 1≤9*K := by omega
  have hL : 1≤L := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) h9
  have hb (j) (hj : j≤r+u+s+2) (f : Family j) (hf : ∀i, (f i).size≤9*K) :=
    LazyCutCounterBridge.bounded j (r+u+s+2) (9*K) f hj h9 hf
  have hc := BoundaryCountingCertificates.cut_size (r+u) s (ColumnRoundingCertificates.coordinate r u s g)
    (ColumnRoundingCertificates.lift r u H) K hK (fun _ => hH _)
  have bp : PairBounded (lifted r u s g H) L := hb _ (by omega) _ (fun i => by have := hc i; omega)
  have bq : PairBounded (left r u s g H) L := by
    rw [left,←PortReplicationCertificates.columns_counter]
    apply hb _ (by omega)
    intro i
    have hc' := BoundaryCountingCertificates.cut_size r s g H K hK hH
      (BoundaryCountingCertificates.decode u (r+s) (Fin.cast (by rw [Nat.add_comm]) i)).2
    exact Nat.le_trans hc' (by omega)
  have bc : PairBounded (counter (r+(u+s)) (LazyTensorBoundaryCertificates.column r u s g S)) L := by
    rw [←ColumnCutTransport.column_counter]
    exact hb _ (by omega) _ (fun i => by
      have := BoundaryCountingCertificates.cut_size (r+u) s (ColumnRoundingCertificates.coordinate r u s g) S K hK hS i
      omega)
  have bd : PairBounded (BoundaryPerturbationCertificates.replicated (r+u) s (ColumnRoundingCertificates.discrepancy r u H S)) L := by
    rw [BoundaryPerturbationCertificates.replicated,←PortReplicationCertificates.columns_counter]
    exact hb _ (by omega) _ (fun _ => BoundaryPerturbationCertificates.mismatch_size (r+u) K
      (ColumnRoundingCertificates.lift r u H) S hK (fun _ => hH _) hS _)
  have bz : PairBounded (BoundaryRoundingLayout.zero (r+u) s) L := by
    rw [BoundaryRoundingLayout.zero,←BoundaryRoundingLayout.zero_counter]
    exact hb _ (by omega) _ (fun _ => by change 1≤9*K; omega)
  have liftBound (p : Pair) (hp : PairBounded p L) : PairBounded p (pairBound r u s K) :=
    ⟨bounded_mono _ (Nat.le_mul_of_pos_left L (by decide)) hp.1,
     bounded_mono _ (Nat.le_mul_of_pos_left L (by decide)) hp.2⟩
  exact ⟨liftBound _ bp,liftBound _ bq,BoundaryRoundingLayout.four_bounded _ L _ _ _ _ hL bc bd bd bz⟩

def coefficient := 6*(2^162*(CountingSplit.splitLeafBudget+1))+
  (36*(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))+72+27*2^106)+27*625^2*2^148+54*625^2*2^90

local notation "columnCost" => 6*(2^162*(CountingSplit.splitLeafBudget+1))+(36*(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))+72+27*2^106)+27*625^2*2^148+54*625^2*2^90

private theorem combine (P B L T n K x a b c d : Nat) (hn : 1≤n)
    (hx : x≤a+b+6*c) (ha : a≤d+3*(L*n^84*K))
    (hb : b≤B*n^86*K) (hc : c≤T*n^48*K) (hd : d≤P*n^86*K) :
    x≤(P+B+3*L+6*T)*n^86*K := by
  have h84 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (3*L) (Nat.pow_le_pow_right hn (by decide : 84≤86)))
  have h48 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left T (Nat.pow_le_pow_right hn (by decide : 48≤86)))
  simp only [Nat.add_mul,Nat.mul_assoc] at hx ha hb hc hd h84 h48 ⊢
  omega

theorem prove_symbols (r u s K : Nat) (g : RotationGraph (2^r) (2^s)) (H : Family r) (S : Family (r+u))
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hS : ∀i, (S i).size≤K) :
    (prove r u s g H S).symbols≤columnCost*(2^(r+u+s+2))^86*K := by
  let n := 2^(r+u+s+2)
  have hn : 1≤n := Nat.two_pow_pos _
  have bs := bounds r u s K g H S hK hH hS
  have hw := PairEqualityWidth.rule_symbols_polynomial (1+2*(r+u+s)) (r+u+s+2) (pairBound r u s K) (by omega)
    (lifted r u s g H) (left r u s g H) (pairBound_pos r u s K hK) (lifted_width r u s g H) (left_width r u s g H) bs.1 bs.2.1
  have ht := OrderEqualityTransport.rule_symbols_polynomial (r+u+s+2) (pairBound r u s K)
    (lifted r u s g H) (left r u s g H) (right r u s g H S) (pairBound_pos r u s K hK)
    (CounterPaddingStructure.width_mono _ (by omega) (lifted_width r u s g H))
    (CounterPaddingStructure.width_mono _ (by omega) (left_width r u s g H)) (right_width r u s g H S) bs.1 bs.2.1 bs.2.2
  have heW : 2^148*n^74*pairBound r u s K=(9*625^2*2^148)*n^84*K := by
    unfold pairBound
    change 2^148*n^74*(625^2*(n^10*(9*K)))=_
    rw [show n^84=n^74*n^10 by rw [←Nat.pow_add]]; ac_rfl
  have heT : 2^90*n^38*pairBound r u s K=(9*625^2*2^90)*n^48*K := by
    unfold pairBound
    change 2^90*n^38*(625^2*(n^10*(9*K)))=_
    rw [show n^48=n^38*n^10 by rw [←Nat.pow_add]]; ac_rfl
  rw [heW] at hw
  rw [heT] at ht
  have hb := BoundaryPerturbationCertificates.prove_symbols (r+u) s K (ColumnRoundingCertificates.coordinate r u s g)
    (ColumnRoundingCertificates.lift r u H) S hK (fun _ => hH _) hS
  have hd0 := ColumnCutTransport.prove_symbols r u s K g H hK hH
  have hd : (ColumnCutTransport.prove r u s g H).symbols≤(6*(2^162*(CountingSplit.splitLeafBudget+1)))*n^86*K := by
    have hpow : (2^(r+u+s))^86≤n^86 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 86
    have hh := Nat.mul_le_mul_right (6*K) (Nat.mul_le_mul_left (2^162*(CountingSplit.splitLeafBudget+1)) hpow)
    exact Nat.le_trans hd0 (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh)
  have ha := Nat.le_trans (SumEqualityWidth.applyClosed_symbols_le (widthRule r u s g H) (ColumnCutTransport.prove r u s g H))
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hw) _)
  have hx := applyClosedTwo_symbols_le (transportRule r u s g H S) (equalityProof r u s g H) (baseProof r u s g H S)
  have hb' : (baseProof r u s g H S).symbols≤(36*(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))+72+27*2^106)*n^86*K := by
    simpa only [baseProof,DAG.castProof_symbols] using hb
  have hh := combine (6*(2^162*(CountingSplit.splitLeafBudget+1))) (36*(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))+72+27*2^106)
    (9*625^2*2^148) (9*625^2*2^90) n K _ _ _ _ _ hn hx ha hb' ht hd
  rw [show 3*(9*625^2*2^148)=27*625^2*2^148 by decide,show 6*(9*625^2*2^90)=54*625^2*2^90 by decide] at hh
  exact hh

theorem majorityProof_symbols (r u s K : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family (r+u))
    (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (majorityProof r u s g S).symbols≤(2^16*columnCost)*(2^(r+u+s+2))^107*K := by
  have hc : 1≤2^16*(2^u)^21 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
  have hk : K≤2^16*(2^u)^21*K := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K hc
  have hh := prove_symbols r u s (2^16*(2^u)^21*K) g (ColumnRoundingCertificates.majority r u S) S (by omega)
    (ColumnRoundingCertificates.majority_size r u K S hK hS) (fun i => Nat.le_trans (hS i) hk)
  have hp := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (show u≤r+u+s+2 by omega)) 21
  have factor (C N M K : Nat) : C*N^86*(2^16*M*K)=(2^16*C)*(N^86*M)*K := by ac_rfl
  rw [factor] at hh
  have hm := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (2^16*columnCost) (Nat.mul_le_mul_left ((2^(r+u+s+2))^86) hp))
  rw [←Nat.pow_add] at hm
  exact Nat.le_trans hh hm
end MlkPsim.LK.ColumnRoundingReencoding
