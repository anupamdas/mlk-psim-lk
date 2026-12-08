import MlkPsim.HalverOverflowLocal

namespace MlkPsim.LK.HalverOverflowSums
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant
open FinitePaddedCounting (counter counter_width)
variable {m : Nat}

def partitionFactor := 2^152*(CountingSplit.splitLeafBudget+2)
def maskedFactor := 2^154*(MaskedComplementCertificates.leafCoefficient+1)
def complementFactor := 2^154*(FiniteComplementCertificates.leafBudget+1)
def networkFactor := 2^172*(CountingSplit.splitLeafBudget+1)
def budget (R D : Nat) := 4*((partitionFactor+maskedFactor+complementFactor)*(2^R)^85+
  8*networkFactor*(2^R)^86*(D+1)*2^D+56*(2^R)^10*reflBudget (1+2*R)+
  48*(2^R)^10*transBudget (1+2*R)+40*ConstantCounterCanonical.proofBudget R+
  18*(2^R)^10*CounterSumCongruence.proofBudget (1+2*R))

theorem prove_symbols (R S : Nat) (hN : 2*m≤2^R) (H : Net (2*m)) (F : FormulaWires (2*m)) (hS : 2≤S)
    (hF : ∀i,(F i).size+1≤S) (hOutput : ∀i,(output H F i).size+1≤S) :
    (prove R hN H F).symbols≤budget R H.depth*S := by
  have hS1 : 1≤S := by omega
  have hF0 (i) : (F i).size≤S := by have h := hF i; omega
  have hOut0 (i) : (output H F i).size≤S := by have h := hOutput i; omega
  have hNF (i) : (ComplementCounting.complement F i).size≤S := hF i
  have hNO (i) : (ComplementCounting.complement (output H F) i).size≤S := hOutput i
  let M := (2^R)^10*S
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos R)) hS1
  have hAny (G : FormulaWires (2*m)) (hG : ∀i,(G i).size≤S) : PairBounded (counter R G) M :=
    FiniteNetworkCounting.counter_bounded R S G hS1 hG
  have hX := hAny F hF0
  have hY := hAny (ComplementCounting.complement F) hNF
  have hO := hAny (output H F) hOut0
  have hL := hAny (FiniteMaskPartition.selected (SeparatorMasks.bad m false) (output H F))
    (FiniteMaskPartition.selected_size _ _ S hS1 hOut0)
  have hRight := hAny (FiniteMaskPartition.selected (SeparatorMasks.bad m true) (output H F))
    (FiniteMaskPartition.selected_size _ _ S hS1 hOut0)
  have hZ := hAny (FiniteMaskPartition.selected (SeparatorMasks.bad m true) (ComplementCounting.complement (output H F)))
    (FiniteMaskPartition.selected_size _ _ S hS1 hNO)
  have hPos (i : Fin (2*m)) : (Formula.top).size≤S := by change 1≤S; omega
  have hNeg (i : Fin (2*m)) : (Formula.neg .top).size≤S := hS
  have hP := hAny (fun _ => .top) hPos
  have hNegative := hAny (fun _ => .neg .top) hNeg
  have hJ := hAny (FiniteMaskPartition.selected (SeparatorMasks.bad m true) (fun _ => .top))
    (FiniteMaskPartition.selected_size _ _ S hS1 hPos)
  have hV := hAny (FiniteMaskPartition.selected (SeparatorMasks.bad m true) (fun _ => .neg .top))
    (FiniteMaskPartition.selected_size _ _ S hS1 hNeg)
  have hQ : PairBounded (FiniteMaskPartition.zero R) M :=
    build_bounded_polynomial R (fun _ => .bot) S hS1 (fun _ _ => hS1)
  have hNat (k : Nat) := natPair_bounded (1+2*R) k M hM
  have hZero := zeroPair_bounded M
  have hRefl (p : Pair) (hp : PairWidth p (1+2*R)) (hb : PairBounded p M) :
      (reflRule (1+2*R) p hp).symbols≤M*reflBudget (1+2*R) := reflRule_symbols _ _ _ hM hp hb
  have hCanon : ConstantCounterCanonical.proofBudget R≤ConstantCounterCanonical.proofBudget R*S := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (ConstantCounterCanonical.proofBudget R) hS1
  have hZeroProof := Nat.le_trans (ConstantCounterCanonical.zeroProof_symbols R) hCanon
  have hPosProof := Nat.le_trans (ConstantCounterCanonical.positiveProof_symbols R (2*m) hN) hCanon
  have hNegProof := Nat.le_trans (ConstantCounterCanonical.negativeProof_symbols R (2*m) hN) hCanon
  have hJProof : (rightPositive (m:=m) R hN).symbols≤ConstantCounterCanonical.proofBudget R*S := by
    simpa only [rightPositive,DAG.castProof_symbols] using
      Nat.le_trans (MaskedConstantCounters.prove_symbols R hN (SeparatorMasks.bad m true) false) hCanon
  have hVProof := Nat.le_trans (MaskedConstantCounters.prove_symbols R hN (SeparatorMasks.bad m true) true) hCanon
  have hPart := FiniteMaskPartition.prove_symbols R S (SeparatorMasks.bad m false) (output H F) hS1 hOut0
  have hPart' : (outputPartition R H F).symbols≤partitionFactor*(2^R)^85*S := by
    simpa only [outputPartition,DAG.castProof_symbols,partitionFactor] using hPart
  have hComp := MaskedComplementCertificates.prove_symbols R S (SeparatorMasks.bad m true) (output H F) (fun _ => .top) hS1 hOut0 hPos
  change (rightComplement R H F).symbols≤maskedFactor*(2^R)^85*S at hComp
  have hFull := FiniteComplementCertificates.partitionProof_symbols R F S hS1 hF0
  change (FiniteComplementCertificates.partitionProof R F).symbols≤complementFactor*(2^R)^85*S at hFull
  have hEq0 := FormulaNetworkEquality.prove_symbols R S hN H F hS1 hF0
  rw [FormulaNetworkEquality.four_budget] at hEq0
  have hEq := CounterEqualityConjugation.inverse_symbols (1+2*R) M (X R F) (O R H F)
    (counter_width _ _) (counter_width _ _) (FormulaNetworkEquality.prove R hN H F) hM hX hO
  change (outputEquality R hN H F).symbols≤_ at hEq
  have hLeft := CounterSumCongruence.prove_symbols (1+2*R) M true
    (O R H F) (FiniteMaskPartition.zero R) (L R H F) (right R H F) (X R F) zeroPair (L R H F) (right R H F)
    (counter_width _ _) (build_width _ _) (counter_width _ _) (counter_width _ _)
    (counter_width _ _) (zeroPair_width _) (counter_width _ _) (counter_width _ _)
    (outputPartition R H F) (outputEquality R hN H F) (ConstantCounterCanonical.zeroProof R)
    (reflRule _ _ (counter_width _ _)) (reflRule _ _ (counter_width _ _)) hM hO hQ hL hRight hX hZero hL hRight
  change (leftSum R hN H F).symbols≤_ at hLeft
  have hRSum := CounterSumCongruence.prove_symbols (1+2*R) M false
    (right R H F) (Z R H F)
    (MaskedConstantCounters.counter (n:=2*m) R (SeparatorMasks.bad m true) false)
    (MaskedConstantCounters.counter (n:=2*m) R (SeparatorMasks.bad m true) true)
    (right R H F) (Z R H F) (natPair (1+2*R) m) zeroPair
    (counter_width _ _) (counter_width _ _) (counter_width _ _) (counter_width _ _)
    (counter_width _ _) (counter_width _ _) (natPair_width _ _) (zeroPair_width _)
    (rightComplement R H F) (reflRule _ _ (counter_width _ _)) (reflRule _ _ (counter_width _ _))
    (rightPositive R hN) (MaskedConstantCounters.prove R hN (SeparatorMasks.bad m true) true)
    hM hRight hZ hJ hV hRight hZ (hNat m) hZero
  change (rightSum R hN H F).symbols≤_ at hRSum
  have hInput := CounterSumCongruence.prove_symbols (1+2*R) M false
    (X R F) (Y R F) (FiniteConstantCounters.positive R (2*m)) (FiniteConstantCounters.negative R (2*m))
    (X R F) (Y R F) (natPair (1+2*R) (2*m)) zeroPair
    (counter_width _ _) (counter_width _ _) (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _)
    (counter_width _ _) (counter_width _ _) (natPair_width _ _) (zeroPair_width _)
    (FiniteComplementCertificates.partitionProof R F) (reflRule _ _ (counter_width _ _)) (reflRule _ _ (counter_width _ _))
    (ConstantCounterCanonical.positiveProof R (2*m) hN) (ConstantCounterCanonical.negativeProof R (2*m) hN)
    hM hX hY hP hNegative hX hY (hNat (2*m)) hZero
  change (inputSum R hN F).symbols≤_ at hInput
  have hRL := hRefl (L R H F) (counter_width _ _) hL
  have hRR := hRefl (right R H F) (counter_width _ _) hRight
  have hRZ := hRefl (Z R H F) (counter_width _ _) hZ
  have hRX := hRefl (X R F) (counter_width _ _) hX
  have hRY := hRefl (Y R F) (counter_width _ _) hY
  have hAnd1 := RankCutLowerCase.conjoin_symbols (rightSum R hN H F) (inputSum R hN F)
  have hAnd2 := RankCutLowerCase.conjoin_symbols (leftSum R hN H F) (Proof.andR _ _ (rightSum R hN H F) (inputSum R hN F))
  change (prove R hN H F).symbols≤_ at hAnd2
  dsimp only [budget,networkFactor] at *
  dsimp only [M] at *
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
  simp only [Nat.mul_comm S (reflBudget (1+2*R)),Nat.mul_comm S (transBudget (1+2*R)),
    Nat.mul_comm S (CounterSumCongruence.proofBudget (1+2*R))] at *
  omega

theorem polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀R m (hN : 2*m≤2^R) K (H : Net (2*m)) (F : FormulaWires (2*m)),
    1≤K → (∀i,(F i).size≤K) → H.depth≤D → (prove R hN H F).symbols≤C*(2^R)^d*K := by
  have hg : DyadicGrowth.Bound (fun R _ => budget R D*(2^D*2)) := by
    dsimp only [budget,partitionFactor,maskedFactor,complementFactor,networkFactor,CounterSumCongruence.proofBudget,
      CounterSumCongruence.formulaBudget,ConstantCounterCanonical.proofBudget,ConstantCounterCanonical.formulaBudget,
      ConstantCounterCanonical.bitBound,reflBudget,transBudget,transFormulaBudget,eqBudget,sumBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro R m hN K H F hK hF hd
  let S := 2^D*(2*K)
  have hS : 2≤S := by have h := Nat.mul_le_mul (Nat.two_pow_pos D) (show 2≤2*K by omega); omega
  have hInput (i) : (F i).size+1≤S := by
    have hf := hF i
    have h := Nat.mul_le_mul_right (2*K) (Nat.two_pow_pos D : 1≤2^D)
    dsimp only [S]
    omega
  have hOutput (i) : (output H F i).size+1≤S := by
    have hs := H.runFormula_sizeSucc_bound F (2*K) (by intro j; have h := hF j; omega) i
    exact Nat.le_trans hs (Nat.mul_le_mul_right (2*K) (Nat.pow_le_pow_right (by decide : 1≤2) hd))
  have hs := prove_symbols R S hN H F hS hInput hOutput
  have hMono : budget R H.depth≤budget R D := by
    have ht := Nat.mul_le_mul (Nat.succ_le_succ hd) (Nat.pow_le_pow_right (by decide : 1≤2) hd)
    have hm := Nat.mul_le_mul_left (8*networkFactor*(2^R)^86) ht
    simp only [budget,Nat.succ_eq_add_one,Nat.mul_assoc] at *
    omega
  have hb := Nat.le_trans hs (Nat.mul_le_mul_right S hMono)
  have he : budget R D*S=(budget R D*(2^D*2))*K := by dsimp only [S]; ac_rfl
  rw [he] at hb
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg R 0))
end MlkPsim.LK.HalverOverflowSums
