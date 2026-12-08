import MlkPsim.SparsePermutationReplication

set_option maxRecDepth 4096
namespace MlkPsim.LK.SparsePermutationReplication
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Network
attribute [local irreducible] CountingSplit.splitLeafBudget SparseBlockCounterBridge.coefficient

def budget (R K : Nat) :=
  2*(2^162*(CountingSplit.splitLeafBudget+1)*(2^R)^86*K)+
  SparseBlockCounterBridge.coefficient*(2^R)^86*K+
  12*(2^46*(2^R)^44*K)+3*(2^148*(2^R)^84*K)

theorem prove_symbols (a s R K : Nat) (hR : R=a+s+2) (F : Family R) (S : Family a) (p : Perm (2^R))
    (hp : counter R (fun i => F (p.toFun i))=counter (a+s+2) (sparse a s S))
    (hK : 1≤K) (hF : ∀i, (F i).size≤K) (hS : ∀i, (S i).size≤K) :
    (prove a s R hR F S p hp).symbols≤budget R K := by
  let N := 2^R
  let M := N^10*K
  have hN : 1≤N := Nat.two_pow_pos _
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos hN) hK
  have hports (i) : (ports a s S i).size≤K := hS _
  have hsparse := SparseBlockCounterBridge.selected_size (a+s) 2 K (ports a s S) hK hports
  have b0 := LazyCutCounterBridge.bounded R R K F (Nat.le_refl _) hK hF
  have b1 := LazyCutCounterBridge.bounded (a+s+2) R K (sparse a s S) (by omega) hK hsparse
  have b2 := LazyCutCounterBridge.bounded (a+s) R K (ports a s S) (by omega) hK hports
  have b3 : PairBounded (repeated a s S) M := by
    rw [repeated,←PortReplicationCertificates.columns_counter]
    exact LazyCutCounterBridge.bounded (a+s) R K _ (by omega) hK (fun _ => hS _)
  have hj0 := CountingEqualityJoin.joinRule_symbols (1+2*R) M _ _ _ hM
    (counter_width _ _) (sparse_width a s R hR S) (ports_width a s R hR S) b0 b1 b2
  have ht0 := CountingEquality.transRule_symbols (1+2*R) M _ _ _ hM
    (counter_width _ _) (ports_width a s R hR S) (repeated_width a s R hR S) b0 b2 b3
  have hj : (joinRule a s R hR F S).symbols≤2^46*N^44*K :=
    Nat.le_trans hj0 (GlobalConservationBounds.trans_substitution_polynomial R K)
  have ht : (transRule a s R hR F S).symbols≤2^46*N^44*K :=
    Nat.le_trans ht0 (GlobalConservationBounds.trans_substitution_polynomial R K)
  have hw0 := PairEqualityWidth.rule_symbols_polynomial (1+2*(a+s)) R M (by omega)
    (counter (a+s) (ports a s S)) (repeated a s S) hM (counter_width _ _)
    (PortReplicationCertificates.repeated_width _ _ _ _) b2 b3
  have he : 2^148*N^74*M=2^148*N^84*K := by
    dsimp only [M]
    rw [show N^84=N^74*N^10 by rw [←Nat.pow_add]]
    ac_rfl
  have hw : (widthRule a s R hR S).symbols≤2^148*N^84*K := by
    exact Nat.le_trans hw0 (Nat.le_of_eq he)
  have hper : (permutationProof a s R F S p hp).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*N^86*K := by
    simp only [permutationProof,DAG.castProof_symbols]
    exact permutation_symbols_polynomial R p F K hK hF
  have hsp : (sparseProof a s R hR S).symbols≤SparseBlockCounterBridge.coefficient*N^86*K := by
    simp only [sparseProof,DAG.castProof_symbols]
    simpa only [N,hR] using SparseBlockCounterBridge.prove_symbols (a+s) 2 K (ports a s S) hK hports
  have hr0 := PortReplicationCertificates.prove_symbols a s K S hK hS
  have hr : (PortReplicationCertificates.prove a s S).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*N^86*K := by
    exact Nat.le_trans hr0 (Nat.mul_le_mul_right K (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega : a+s≤R)) 86)))
  have hm := applyClosedTwo_symbols_le (joinRule a s R hR F S)
    (permutationProof a s R F S p hp) (sparseProof a s R hR S)
  have hre := SumEqualityWidth.applyClosed_symbols_le (widthRule a s R hR S) (PortReplicationCertificates.prove a s S)
  have hx := applyClosedTwo_symbols_le (transRule a s R hR F S)
    (middleProof a s R hR F S p hp) (replicationProof a s R hR S)
  change (middleProof a s R hR F S p hp).symbols≤_ at hm
  change (replicationProof a s R hR S).symbols≤_ at hre
  change (prove a s R hR F S p hp).symbols≤_ at hx
  have hj6 := Nat.mul_le_mul_left 6 hj
  have ht6 := Nat.mul_le_mul_left 6 ht
  have hw3 := Nat.mul_le_mul_left 3 hw
  dsimp only [budget]
  change _≤2*(2^162*(CountingSplit.splitLeafBudget+1)*N^86*K)+SparseBlockCounterBridge.coefficient*N^86*K+
    12*(2^46*N^44*K)+3*(2^148*N^84*K)
  omega

theorem budget_polynomial (R K : Nat) : budget R K≤
    (2*(2^162*(CountingSplit.splitLeafBudget+1))+SparseBlockCounterBridge.coefficient+12*2^46+3*2^148)*(2^R)^86*K := by
  have hN : 1≤2^R := Nat.two_pow_pos _
  have h44 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (12*2^46) (Nat.pow_le_pow_right hN (by decide : 44≤86)))
  have h84 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (3*2^148) (Nat.pow_le_pow_right hN (by decide : 84≤86)))
  simp only [budget,Nat.add_mul,Nat.mul_assoc] at h44 h84 ⊢
  omega
end MlkPsim.LK.SparsePermutationReplication
