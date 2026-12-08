import MlkPsim.RankIntervalLeaf
import MlkPsim.RankCutNetworkCounting

namespace MlkPsim.LK.RankIntervalConservation
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates
open RankCutNetworkCertificates (inputs)
variable {n : Nat}

def cut (r k : Nat) (H : Net n) (F : FormulaWires n) := H.runFormula (inputs r k F)
def family (r a b : Nat) (H : Net n) (F : FormulaWires n) (i : Fin n) :=
  RankIntervalLeaf.inside (cut r a H F i) (cut r b H F i)

def pointwise (r a b : Nat) (hab : a≤b) (H : Net n) (F : FormulaWires n) (j : Nat) :
    Proof [] [GlobalSumConservation.leafEquation (PermutationCounting.extend (family r a b H F) j)
      (PermutationCounting.extend (cut r b H F) j) (PermutationCounting.extend (cut r a H F) j) .bot] :=
  if hj : j<n then
    DAG.castProof rfl (by rw [PermutationCounting.extend_below _ j hj,PermutationCounting.extend_below _ j hj,
      PermutationCounting.extend_below _ j hj]; rfl)
      (RankIntervalLeaf.prove _ _ (RankCutNetworkCertificates.nesting r a b hab H F ⟨j,hj⟩))
  else DAG.castProof rfl (by simp only [PermutationCounting.extend,hj,↓reduceDIte]) RankCutLowerCounting.zeroLeaf

def formula (r a b : Nat) (H : Net n) (F : FormulaWires n) :=
  sumEq (1+2*(r+2)) (FinitePaddedCounting.counter (r+2) (family r a b H F))
    (FinitePaddedCounting.counter (r+2) (cut r b H F)) (FinitePaddedCounting.counter (r+2) (cut r a H F))
    (FiniteMaskPartition.zero (r+2))

def prove (r a b : Nat) (hab : a≤b) (H : Net n) (F : FormulaWires n) : Proof [] [formula r a b H F] :=
  GlobalSumConservation.prove (r+2) (PermutationCounting.extend (family r a b H F))
    (PermutationCounting.extend (cut r b H F)) (PermutationCounting.extend (cut r a H F))
    (fun _ => .bot) (fun j _ => pointwise r a b hab H F j)

theorem cut_sizes (r a b : Nat) (hab : a≤b) (H : Net n) (F : FormulaWires n) (P : Nat)
    (hp : ∀i,(RankCutNetworkCertificates.nesting r a b hab H F i).symbols≤P) (i : Fin n) :
    (cut r a H F i).size≤P ∧ (cut r b H F i).size≤P := by
  have h := (RankCutNetworkCertificates.nesting r a b hab H F i).endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at h
  have hi := hp i
  constructor <;> dsimp only [cut] <;> omega

theorem pointwise_symbols (r a b : Nat) (hab : a≤b) (H : Net n) (F : FormulaWires n) (P : Nat)
    (hp : ∀i,(RankCutNetworkCertificates.nesting r a b hab H F i).symbols≤P) (j : Nat) :
    (pointwise r a b hab H F j).symbols≤RankIntervalLeaf.coefficient*P+CountingSplit.splitLeafBudget := by
  unfold pointwise
  split
  · rename_i hj
    simp only [DAG.castProof_symbols]
    have h := RankIntervalLeaf.prove_symbols _ _ (RankCutNetworkCertificates.nesting r a b hab H F ⟨j,hj⟩)
    have hm := Nat.mul_le_mul_left RankIntervalLeaf.coefficient (hp ⟨j,hj⟩)
    omega
  · simp only [DAG.castProof_symbols]
    have h := RankCutLowerCounting.zeroLeaf_symbols
    omega

theorem prove_symbols (r a b : Nat) (hab : a≤b) (H : Net n) (F : FormulaWires n) (P : Nat) (hP : 1≤P)
    (hp : ∀i,(RankCutNetworkCertificates.nesting r a b hab H F i).symbols≤P) :
    (prove r a b hab H F).symbols≤2^152*(2^(r+2))^85*
      (4*P+RankIntervalLeaf.coefficient*P+CountingSplit.splitLeafBudget+1) := by
  have hInput : 1≤4*P := by omega
  have hA (i : Fin n) : (cut r a H F i).size≤4*P := by have h := (cut_sizes r a b hab H F P hp i).1; omega
  have hB (i : Fin n) : (cut r b H F i).size≤4*P := by have h := (cut_sizes r a b hab H F P hp i).2; omega
  have hI (i : Fin n) : (family r a b H F i).size≤4*P := by
    have h := cut_sizes r a b hab H F P hp i
    simp only [family,RankIntervalLeaf.inside,Formula.size]
    omega
  have hs := GlobalConservationBounds.prove_symbols_polynomial (r+2)
    (PermutationCounting.extend (family r a b H F)) (PermutationCounting.extend (cut r b H F))
    (PermutationCounting.extend (cut r a H F)) (fun _ => .bot) (fun j _ => pointwise r a b hab H F j)
    (4*P) (RankIntervalLeaf.coefficient*P+CountingSplit.splitLeafBudget) hInput
    (fun j _ => PermutationCounting.extend_bounded _ _ hInput hI j)
    (fun j _ => PermutationCounting.extend_bounded _ _ hInput hB j)
    (fun j _ => PermutationCounting.extend_bounded _ _ hInput hA j) (fun _ _ => hInput)
    (fun j _ => pointwise_symbols r a b hab H F P hp j)
  change (prove r a b hab H F).symbols≤_ at hs
  simpa only [Nat.add_assoc] using hs

theorem polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n a b (hab : a≤b) K (H : Net n) (F : FormulaWires n),
    1≤K → (∀i,(F i).size≤K) → H.depth≤D*(r+1) → (prove r a b hab H F).symbols≤C*(2^r)^d*K := by
  obtain ⟨CN,dN,hCN,hNest⟩ := RankCutNetworkCertificates.nesting_polynomial D
  have hg : DyadicGrowth.Bound (fun r _ => 2^152*(2^(r+2))^85*
      (4*CN*(2^r)^dN+RankIntervalLeaf.coefficient*CN*(2^r)^dN+CountingSplit.splitLeafBudget+1)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n a b hab K H F hK hF hd
  let P := CN*(2^r)^dN*K
  have hP : 1≤P := Nat.mul_pos (Nat.mul_pos hCN (Nat.pow_pos (Nat.two_pow_pos r))) hK
  have hs := prove_symbols r a b hab H F P hP (hNest r n a b hab K H F hd hK hF)
  have hParam : 4*P+RankIntervalLeaf.coefficient*P+CountingSplit.splitLeafBudget+1≤
      (4*CN*(2^r)^dN+RankIntervalLeaf.coefficient*CN*(2^r)^dN+CountingSplit.splitLeafBudget+1)*K := by
    have h0 := Nat.mul_le_mul_left (CountingSplit.splitLeafBudget+1) hK
    dsimp only [P]
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at h0 ⊢
    omega
  have hm := Nat.mul_le_mul_left (2^152*(2^(r+2))^85) hParam
  exact Nat.le_trans hs (Nat.le_trans hm (by simpa only [Nat.mul_assoc,Nat.add_zero] using Nat.mul_le_mul_right K (hg r 0)))
end MlkPsim.LK.RankIntervalConservation
