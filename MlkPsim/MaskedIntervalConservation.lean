import MlkPsim.MirroredRankIntervalLeaf
import MlkPsim.RankIntervalConservation

namespace MlkPsim.LK.MaskedIntervalConservation
open Network BalancedCarrySave BalancedSumCertificates PermutationCounting FiniteMaskPartition
variable {n : Nat}

def inside (A B : FormulaWires n) : FormulaWires n := fun i => .conj (A i) (.neg (B i))
def lowerPart (c : Bool) (A B : FormulaWires n) : FormulaWires n := fun i => if c then .neg (A i) else B i
def upperPart (c : Bool) (A B : FormulaWires n) : FormulaWires n := fun i => if c then .neg (B i) else A i

def pointwise (A B : FormulaWires n) (p : ∀i,Proof [B i] [A i]) (mask : Fin n → Bool) (c : Bool) (j : Nat) :
    Proof [] [GlobalSumConservation.leafEquation (extend (selected mask (inside A B)) j)
      (extend (selected mask (lowerPart c A B)) j) (extend (selected mask (upperPart c A B)) j) .bot] :=
  if hj : j<n then
    if hm : mask ⟨j,hj⟩=true then
      match c with
      | false => DAG.castProof rfl (by simp only [extend_below _ j hj,selected,hm,↓reduceIte,inside,lowerPart,upperPart,Bool.false_eq_true,↓reduceIte]; rfl)
          (RankIntervalLeaf.prove (A ⟨j,hj⟩) (B ⟨j,hj⟩) (p ⟨j,hj⟩))
      | true => DAG.castProof rfl (by simp only [extend_below _ j hj,selected,hm,↓reduceIte,inside,lowerPart,upperPart]; rfl)
          (MirroredRankIntervalLeaf.prove (A ⟨j,hj⟩) (B ⟨j,hj⟩) (p ⟨j,hj⟩))
    else DAG.castProof rfl (by simp only [extend_below _ j hj,selected,hm,Bool.false_eq_true,↓reduceIte]) RankCutLowerCounting.zeroLeaf
  else DAG.castProof rfl (by simp only [extend,hj,↓reduceDIte]) RankCutLowerCounting.zeroLeaf

def formula (R : Nat) (A B : FormulaWires n) (mask : Fin n → Bool) (c : Bool) :=
  sumEq (1+2*R) (FinitePaddedCounting.counter R (selected mask (inside A B)))
    (FinitePaddedCounting.counter R (selected mask (lowerPart c A B)))
    (FinitePaddedCounting.counter R (selected mask (upperPart c A B))) (zero R)

def prove (R : Nat) (A B : FormulaWires n) (p : ∀i,Proof [B i] [A i]) (mask : Fin n → Bool) (c : Bool) :
    Proof [] [formula R A B mask c] :=
  GlobalSumConservation.prove R (extend (selected mask (inside A B))) (extend (selected mask (lowerPart c A B)))
    (extend (selected mask (upperPart c A B))) (fun _ => .bot) (fun j _ => pointwise A B p mask c j)

def leafCoefficient := RankIntervalLeaf.coefficient+MirroredRankIntervalLeaf.coefficient

theorem pointwise_symbols (A B : FormulaWires n) (p : ∀i,Proof [B i] [A i]) (mask : Fin n → Bool) (c : Bool)
    (P : Nat) (hp : ∀i,(p i).symbols≤P) (j : Nat) :
    (pointwise A B p mask c j).symbols≤leafCoefficient*P+CountingSplit.splitLeafBudget := by
  unfold pointwise
  split
  · rename_i hj
    split
    · cases c
      · simp only [DAG.castProof_symbols]
        have hs := RankIntervalLeaf.prove_symbols _ _ (p ⟨j,hj⟩)
        have hm := Nat.mul_le_mul_left RankIntervalLeaf.coefficient (hp ⟨j,hj⟩)
        have hc := Nat.mul_le_mul_right P (show RankIntervalLeaf.coefficient≤leafCoefficient by unfold leafCoefficient; omega)
        omega
      · simp only [DAG.castProof_symbols]
        have hs := MirroredRankIntervalLeaf.prove_symbols _ _ (p ⟨j,hj⟩)
        have hm := Nat.mul_le_mul_left MirroredRankIntervalLeaf.coefficient (hp ⟨j,hj⟩)
        have hc := Nat.mul_le_mul_right P (show MirroredRankIntervalLeaf.coefficient≤leafCoefficient by unfold leafCoefficient; omega)
        omega
    · simp only [DAG.castProof_symbols]
      have hs := RankCutLowerCounting.zeroLeaf_symbols
      omega
  · simp only [DAG.castProof_symbols]
    have hs := RankCutLowerCounting.zeroLeaf_symbols
    omega

theorem input_sizes (A B : FormulaWires n) (p : ∀i,Proof [B i] [A i]) (P : Nat) (hp : ∀i,(p i).symbols≤P) (i : Fin n) :
    (A i).size≤P ∧ (B i).size≤P := by
  have hs := (p i).endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  have h := hp i
  omega

def coefficient (R : Nat) := 2^152*(2^R)^85*(4+leafCoefficient+CountingSplit.splitLeafBudget+1)

theorem prove_symbols (R : Nat) (A B : FormulaWires n) (p : ∀i,Proof [B i] [A i]) (mask : Fin n → Bool) (c : Bool)
    (P : Nat) (hP : 1≤P) (hp : ∀i,(p i).symbols≤P) : (prove R A B p mask c).symbols≤coefficient R*P := by
  have h4P : 1≤4*P := by omega
  have hI (i : Fin n) : (inside A B i).size≤4*P := by
    have hi := input_sizes A B p P hp i
    simp only [inside,Formula.size]
    omega
  have hL (i : Fin n) : (lowerPart c A B i).size≤4*P := by
    have hi := input_sizes A B p P hp i
    cases c <;> simp only [lowerPart,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
  have hU (i : Fin n) : (upperPart c A B i).size≤4*P := by
    have hi := input_sizes A B p P hp i
    cases c <;> simp only [upperPart,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
  have hs := GlobalConservationBounds.prove_symbols_polynomial R
    (extend (selected mask (inside A B))) (extend (selected mask (lowerPart c A B)))
    (extend (selected mask (upperPart c A B))) (fun _ => .bot) (fun j _ => pointwise A B p mask c j)
    (4*P) (leafCoefficient*P+CountingSplit.splitLeafBudget) h4P
    (fun j _ => extend_bounded _ _ h4P (selected_size mask _ _ h4P hI) j)
    (fun j _ => extend_bounded _ _ h4P (selected_size mask _ _ h4P hL) j)
    (fun j _ => extend_bounded _ _ h4P (selected_size mask _ _ h4P hU) j) (fun _ _ => h4P)
    (fun j _ => pointwise_symbols A B p mask c P hp j)
  change (prove R A B p mask c).symbols≤_ at hs
  have h0 := Nat.mul_le_mul_left (CountingSplit.splitLeafBudget+1) hP
  have hParam : 4*P+(leafCoefficient*P+CountingSplit.splitLeafBudget)+1≤(4+leafCoefficient+CountingSplit.splitLeafBudget+1)*P := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm P CountingSplit.splitLeafBudget] at h0 ⊢
    omega
  have hm := Nat.mul_le_mul_left (2^152*(2^R)^85) hParam
  simp only [coefficient,Nat.mul_assoc] at hs hm ⊢
  exact Nat.le_trans hs hm

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n (A B : FormulaWires n) (p : ∀i,Proof [B i] [A i]) mask c P,
    1≤P → (∀i,(p i).symbols≤P) → (prove R A B p mask c).symbols≤C*(2^R)^d*P := by
  have hg : DyadicGrowth.Bound (fun r _ => coefficient r) := by unfold coefficient; dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun R n A B p mask c P hP hp => Nat.le_trans (prove_symbols R A B p mask c P hP hp)
    (Nat.mul_le_mul_right P (by simpa only [Nat.add_zero] using hg R 0))⟩
end MlkPsim.LK.MaskedIntervalConservation
