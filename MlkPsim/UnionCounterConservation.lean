import MlkPsim.UnionCounterLeaf
import MlkPsim.RankIntervalConservation

namespace MlkPsim.LK.UnionCounterConservation
open Network CarrySave BalancedCarrySave BalancedSumCertificates
variable {n : Nat}

def unionFamily (F G : FormulaWires n) : FormulaWires n := fun i => .disj (F i) (G i)
def intersectionFamily (F G : FormulaWires n) : FormulaWires n := fun i => .conj (F i) (G i)

def pointwise (F G : FormulaWires n) (j : Nat) :
    Proof [] [GlobalSumConservation.leafEquation (PermutationCounting.extend (unionFamily F G) j)
      (PermutationCounting.extend (intersectionFamily F G) j) (PermutationCounting.extend F j) (PermutationCounting.extend G j)] :=
  if hj : j<n then DAG.castProof rfl (by rw [PermutationCounting.extend_below _ j hj,
    PermutationCounting.extend_below _ j hj,PermutationCounting.extend_below _ j hj,PermutationCounting.extend_below _ j hj]; rfl)
    (UnionCounterLeaf.prove (F ⟨j,hj⟩) (G ⟨j,hj⟩))
  else DAG.castProof rfl (by simp only [PermutationCounting.extend,hj,↓reduceDIte]) RankCutLowerCounting.zeroLeaf

def formula (R : Nat) (F G : FormulaWires n) := sumEq (1+2*R)
  (FinitePaddedCounting.counter R (unionFamily F G)) (FinitePaddedCounting.counter R (intersectionFamily F G))
  (FinitePaddedCounting.counter R F) (FinitePaddedCounting.counter R G)

def prove (R : Nat) (F G : FormulaWires n) : Proof [] [formula R F G] :=
  GlobalSumConservation.prove R (PermutationCounting.extend (unionFamily F G)) (PermutationCounting.extend (intersectionFamily F G))
    (PermutationCounting.extend F) (PermutationCounting.extend G) (fun j _ => pointwise F G j)

theorem union_size (K : Nat) (F G : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (hG : ∀i,(G i).size≤K) (i : Fin n) :
    (unionFamily F G i).size≤3*K := by have := hF i; have := hG i; simp only [unionFamily,Formula.size]; omega

theorem intersection_size (K : Nat) (F G : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (hG : ∀i,(G i).size≤K) (i : Fin n) :
    (intersectionFamily F G i).size≤3*K := by have := hF i; have := hG i; simp only [intersectionFamily,Formula.size]; omega

theorem pointwise_symbols (K : Nat) (F G : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (hG : ∀i,(G i).size≤K) (j : Nat) :
    (pointwise F G j).symbols≤K*UnionCounterLeaf.proofBudget+CountingSplit.splitLeafBudget := by
  unfold pointwise
  split
  · rename_i hj
    simp only [DAG.castProof_symbols]
    have hs := UnionCounterLeaf.prove_symbols (F ⟨j,hj⟩) (G ⟨j,hj⟩) K hK (hF ⟨j,hj⟩) (hG ⟨j,hj⟩)
    omega
  · simp only [DAG.castProof_symbols]
    have hs := RankCutLowerCounting.zeroLeaf_symbols
    omega

def coefficient (R : Nat) := 2^152*(2^R)^85*(3+UnionCounterLeaf.proofBudget+CountingSplit.splitLeafBudget+1)

theorem prove_symbols (R K : Nat) (F G : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (hG : ∀i,(G i).size≤K) :
    (prove R F G).symbols≤coefficient R*K := by
  have h3 : 1≤3*K := by omega
  have hF3 (i : Fin n) : (F i).size≤3*K := by have := hF i; omega
  have hG3 (i : Fin n) : (G i).size≤3*K := by have := hG i; omega
  have hs := GlobalConservationBounds.prove_symbols_polynomial R
    (PermutationCounting.extend (unionFamily F G)) (PermutationCounting.extend (intersectionFamily F G))
    (PermutationCounting.extend F) (PermutationCounting.extend G) (fun j _ => pointwise F G j)
    (3*K) (K*UnionCounterLeaf.proofBudget+CountingSplit.splitLeafBudget) h3
    (fun i _ => PermutationCounting.extend_bounded _ _ h3 (union_size K F G hK hF hG) i)
    (fun i _ => PermutationCounting.extend_bounded _ _ h3 (intersection_size K F G hK hF hG) i)
    (fun i _ => PermutationCounting.extend_bounded _ _ h3 hF3 i)
    (fun i _ => PermutationCounting.extend_bounded _ _ h3 hG3 i)
    (fun i _ => pointwise_symbols K F G hK hF hG i)
  change (prove R F G).symbols≤_ at hs
  have hParam : 3*K+K*UnionCounterLeaf.proofBudget+CountingSplit.splitLeafBudget+1≤
      (3+UnionCounterLeaf.proofBudget+CountingSplit.splitLeafBudget+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_comm K UnionCounterLeaf.proofBudget]
    have hm := Nat.mul_le_mul_left (CountingSplit.splitLeafBudget+1) hK
    simp only [Nat.mul_one,Nat.add_mul,Nat.one_mul] at hm
    omega
  have hm := Nat.mul_le_mul_left (2^152*(2^R)^85) hParam
  simp only [coefficient,Nat.mul_assoc,Nat.add_assoc] at hs hm ⊢
  exact Nat.le_trans hs hm

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n K (F G : FormulaWires n),1≤K → (∀i,(F i).size≤K) → (∀i,(G i).size≤K) →
    (prove R F G).symbols≤C*(2^R)^d*K := by
  have hg : DyadicGrowth.Bound (fun r _ => coefficient r) := by dsimp only [coefficient]; dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun R n K F G hK hF hG => Nat.le_trans (prove_symbols R K F G hK hF hG)
    (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg R 0))⟩
end MlkPsim.LK.UnionCounterConservation
