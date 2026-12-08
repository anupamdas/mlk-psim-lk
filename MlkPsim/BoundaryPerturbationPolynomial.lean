import MlkPsim.BoundaryPerturbationCertificates

set_option maxRecDepth 4096

namespace MlkPsim.LK.BoundaryPerturbationCertificates
local notation "roundingCost" => 2^192*(BalancedCountingCertificates.leafBudget+1)*(BoundaryRoundingCertificates.leafCoefficient+LocalBoundaryRounding.leafBudget+1)
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (cut)
attribute [local irreducible] BalancedCountingCertificates.leafBudget CountingSplit.splitLeafBudget
  SparseBlockCounterBridge.coefficient

theorem mismatch_size (r K : Nat) (H U : Family r) (hK : 1≤K)
    (hH : ∀i, (H i).size≤K) (hU : ∀i, (U i).size≤K) (i) :
    (BoundaryRoundingCertificates.mismatch r H U i).size≤9*K := by
  have := hH i
  have := hU i
  simp only [BoundaryRoundingCertificates.mismatch,LocalBoundaryRounding.mismatch,Formula.size]
  omega

theorem pairs_bounded (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r)
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hU : ∀i, (U i).size≤K) (k) :
    PairBounded (pairs r s g H U k) ((2^(r+s+2))^10*(9*K)) := by
  have h9 : 1≤9*K := by omega
  have hb (j) (hj : j≤r+s+2) (f : Family j) (hf : ∀i, (f i).size≤9*K) :=
    LazyCutCounterBridge.bounded j (r+s+2) (9*K) f hj h9 hf
  have hc (S : Family r) (hS : ∀i, (S i).size≤K) := BoundaryCountingCertificates.cut_size r s g S K hK hS
  unfold pairs
  split
  · rw [BoundaryRoundingLayout.left_flatten]
    apply hb _ (Nat.le_refl _)
    exact SparseBlockCounterBridge.selected_size (r+s) 2 (9*K) (cut r s g H) h9 (fun i => by have := hc H hH i; omega)
  · split
    · rw [BoundaryRoundingLayout.right_flatten]
      apply hb _ (Nat.le_refl _)
      intro i
      exact LocalBoundaryRounding.right_size _ _ _ _ K hK (hH _) (hH _) (hU _) (hU _) _
    · split
      · exact hb _ (by omega) _ (fun i => by have := hc H hH i; omega)
      · split
        · exact hb _ (by omega) _ (fun i => by have := hc U hU i; omega)
        · split
          · exact hb _ (by omega) _ (fun i => mismatch_size r K H U hK hH hU _)
          · split
            · exact hb _ (by omega) _ (fun i => mismatch_size r K H U hK hH hU _)
            · split
              · exact hb _ (by omega) _ (mismatch_size r K H U hK hH hU)
              · constructor <;> intro F hF <;> cases hF

def permutationCoefficient := 2^162*(CountingSplit.splitLeafBudget+1)
def sourceCoefficient := roundingCost+6*SparseBlockCounterBridge.coefficient+9*permutationCoefficient
def coefficient := 36*sourceCoefficient+72+27*2^106


private theorem lift0 (A B C m n K x : Nat) (hm : m≤n) (hx : x≤A*m*K) :
    x≤(A+6*B+9*C)*n*K := by
  have hh := Nat.mul_le_mul_right K (Nat.mul_le_mul_left A hm)
  simp only [Nat.add_mul] at *
  omega
private theorem lift6 (A B C n K x : Nat) (hx : x≤B*n*(6*K)) :
    x≤(A+6*B+9*C)*n*K := by
  have he : B*n*(6*K)=(6*B)*n*K := by ac_rfl
  rw [he] at hx
  simp only [Nat.add_mul]
  omega
private theorem lift9 (A B C m n K x : Nat) (hm : m≤n) (hx : x≤C*m*(9*K)) :
    x≤(A+6*B+9*C)*n*K := by
  have hh := Nat.mul_le_mul_right (9*K) (Nat.mul_le_mul_left C hm)
  have he : C*n*(9*K)=(9*C)*n*K := by ac_rfl
  rw [he] at hh
  simp only [Nat.add_mul]
  omega

theorem sourceProof_symbols (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r)
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hU : ∀i, (U i).size≤K) (k hk) :
    (sourceProof r s g H U k hk).symbols≤(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))*(2^(r+s+2))^86*K := by
  have hn : (2^(r+s))^49≤(2^(r+s+2))^86 := Nat.le_trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 49)
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide))
  have hn' : (2^(r+s))^86≤(2^(r+s+2))^86 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 86
  unfold sourceProof
  split
  · simp only [DAG.castProof_symbols]
    exact lift0 _ _ _ _ _ K _ hn (BoundaryRoundingCertificates.prove_symbols r s K g H U hK hH hU)
  · split
    · simp only [DAG.castProof_symbols,BoundaryRoundingLayout.leftProof]
      exact lift6 _ _ _ _ K _ (SparseBlockCounterBridge.prove_symbols (r+s) 2 (6*K) (cut r s g H) (by omega)
        (BoundaryCountingCertificates.cut_size r s g H K hK hH))
    · split
      · simp only [DAG.castProof_symbols,BoundaryRoundingLayout.rightProof]
        exact lift9 _ _ _ _ _ K _ (Nat.le_refl _) (CounterTransposeCertificates.prove_symbols (r+s) 2 (9*K) (BoundaryRoundingLayout.matrix r s g H U) (by omega)
          (fun _ _ => LocalBoundaryRounding.right_size _ _ _ _ K hK (hH _) (hH _) (hU _) (hU _) _))
      · split
        · simp only [DAG.castProof_symbols,BoundaryRoundingLayout.rotationProof]
          exact lift9 _ _ _ _ _ K _ hn' (PermutationCounting.permutation_symbols_polynomial (r+s) (BoundaryCountingCertificates.rotationPermutation r s g)
            (BoundaryRoundingLayout.source r s H U) (9*K) (by omega) (fun _ => mismatch_size r K H U hK hH hU _))
        · simp only [DAG.castProof_symbols]
          exact lift9 _ _ _ _ _ K _ hn' (PortReplicationCertificates.prove_symbols r s (9*K) (BoundaryRoundingCertificates.mismatch r H U)
            (by omega) (mismatch_size r K H U hK hH hU))

private theorem finish (C n K x : Nat) (hn : 1≤n) (hK : 1≤K)
    (hh : x≤36*(C*n^86*K+2)+3*(2^106*n^70*(n^10*(9*K)))) :
    x≤(36*C+72+27*2^106)*n^86*K := by
  have he : 3*(2^106*n^70*(n^10*(9*K)))=(27*2^106)*n^80*K := by
    rw [show n^80=n^70*n^10 by rw [←Nat.pow_add],show (27:Nat)=3*9 from rfl]; ac_rfl
  have hp := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (27*2^106) (Nat.pow_le_pow_right hn (by decide : 80≤86)))
  have hpos : 1≤n^86*K := Nat.mul_pos (Nat.pow_pos hn) hK
  rw [he] at hh
  simp only [Nat.add_mul,Nat.mul_assoc] at hp hh ⊢
  omega

theorem prove_symbols (r s K : Nat) (g : RotationGraph (2^r) (2^s)) (H U : Family r)
    (hK : 1≤K) (hH : ∀i, (H i).size≤K) (hU : ∀i, (U i).size≤K) :
    (prove r s g H U).symbols≤(36*(roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))+72+27*2^106)*(2^(r+s+2))^86*K := by
  let n := 2^(r+s+2)
  have hn : 1≤n := Nat.two_pow_pos _
  have hh := BoundaryPerturbationRule.proveFromSources_symbols r s (n^10*(9*K)) ((roundingCost+6*SparseBlockCounterBridge.coefficient+9*(2^162*(CountingSplit.splitLeafBudget+1)))*n^86*K)
    (pairs r s g H U) (widths r s g H U) (sourceProof r s g H U)
    (Nat.mul_pos (Nat.pow_pos hn) (by omega)) (pairs_bounded r s K g H U hK hH hU)
    (sourceProof_symbols r s K g H U hK hH hU)
  exact finish _ n K _ hn hK hh

end MlkPsim.LK.BoundaryPerturbationCertificates
