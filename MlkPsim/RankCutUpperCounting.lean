import MlkPsim.RankCutUpperRow
import MlkPsim.RankCutLowerCounting
import MlkPsim.PrefixCounterComparison

namespace MlkPsim.LK.RankCutUpperCounting
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates PermutationCounting
open RankCutSyntax OccurrenceTailInvariant
variable {n : Nat}

abbrev condition := @RankCutLowerCounting.condition
def zeroLeaf : Proof [] [GlobalSumConservation.leafEquation .bot .bot .bot .bot] :=
  DAG.castProof rfl (by simp only [CountingSplit.leafFormula,Bool.false_eq_true,↓reduceIte]) (CountingSplit.leafProof false .bot)
def pointwise (r k z : Nat) (hzk : z<k) (hz : z<2^(1+2*r)) (F : Fin n → Formula) (j : Nat) :
    Proof [condition r z F] [GlobalSumConservation.leafEquation (extend (family r k F) j) .bot (extend (OccurrenceTailCertificates.family r (k-z) F) j) .bot] :=
  if hj : j<n then
    DAG.castProof rfl (by simp only [extend_below _ j hj]; rfl)
      ((RankCutUpperRow.rule (1+2*r) k z (by omega) hzk hz (totalZero r F) (zeroPrefix r j F)
        (PrefixCounterUpdate.counter r j F) (F ⟨j,hj⟩) (FinitePaddedCounting.counter_width _ _)
        (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)).dischargeSecond
        (PrefixCounterComparison.prove r j (negative F)))
  else DAG.castProof rfl (by simp only [extend,hj,↓reduceDIte])
    (.weak zeroLeaf (by intro A hA; cases hA) (fun _ h => h))

def formula (r k z : Nat) (F : Fin n → Formula) := sumEq (1+2*r) (FinitePaddedCounting.counter r (family r k F))
  (FiniteMaskPartition.zero r) (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r (k-z) F)) (FiniteMaskPartition.zero r)
def prove (r k z : Nat) (hzk : z<k) (hz : z<2^(1+2*r)) (F : Fin n → Formula) : Proof [condition r z F] [formula r k z F] :=
  GlobalSumConservation.proveUnder r (extend (family r k F)) (fun _ => .bot) (extend (OccurrenceTailCertificates.family r (k-z) F)) (fun _ => .bot) (fun j _ => pointwise r k z hzk hz F j)

def conditionCoefficient (r : Nat) := 2*(2^r)^10*eqBudget (1+2*r)
def prefixCoefficient (r : Nat) := 112*2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49
def pointCoefficient (r : Nat) := prefixCoefficient r+8*(2^r)^10*RankCutUpperRow.proofBudget (1+2*r)+conditionCoefficient r+
  CountingSplit.splitLeafBudget+GlobalSumConservation.leafSize+1
def inputCoefficient (r : Nat) := RankCutSyntax.coefficient r+2*OccurrenceTailCertificates.familyFactor r+1

theorem condition_size (r z K : Nat) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (condition r z F).size≤conditionCoefficient r*K := by
  let M := (2^r)^10*(2*K)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have h := pairEq_size (1+2*r) M (totalZero r F) (natPair (1+2*r) z) hM
    (totalZero_bounded r K F hK hF) (natPair_bounded _ _ _ hM)
  have he : (10*((1+2*r)+1)+1)*(26^((1+2*r)+1)*M)=conditionCoefficient r*K := by
    dsimp only [M,conditionCoefficient,eqBudget]
    ac_rfl
  rw [he] at h
  exact h

theorem zeroLeaf_symbols : zeroLeaf.symbols≤CountingSplit.splitLeafBudget := by
  simpa only [zeroLeaf,DAG.castProof_symbols,Nat.one_mul] using CountingSplit.leafProof_symbols false .bot 1 (by decide) (Nat.le_refl _)
theorem zeroLeaf_size : (GlobalSumConservation.leafEquation .bot .bot .bot .bot).size≤GlobalSumConservation.leafSize := by
  simpa only [Nat.mul_one] using GlobalSumConservation.leafEquation_size .bot .bot .bot .bot 1 (by decide)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem pointwise_symbols (r k z K : Nat) (hzk : z<k) (hz : z<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) (j : Nat) : (pointwise r k z hzk hz F j).symbols≤pointCoefficient r*K := by
  unfold pointwise
  split
  · rename_i hj
    simp only [DAG.castProof_symbols]
    let M := (2^r)^10*(2*K)
    have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
    have hKM : K≤M := by
      have hh := Nat.mul_le_mul_right (2*K) (Nat.pow_pos (Nat.two_pow_pos r) : 1≤(2^r)^10)
      dsimp only [M]
      omega
    have hs := RankCutUpperRow.rule_symbols (1+2*r) k z M (by omega) hzk hz (totalZero r F) (zeroPrefix r j F)
      (PrefixCounterUpdate.counter r j F) (F ⟨j,hj⟩) (FinitePaddedCounting.counter_width _ _)
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) hM
      (totalZero_bounded r K F hK hF) (zeroPrefix_bounded r j K F hK hF) (onePrefix_bounded r j K F hK hF)
      (Nat.le_trans (hF _) hKM)
    have hPrefix := PrefixCounterComparison.prove_symbols r j (2*K) (negative F) (by omega) (negative_size K F hK hF)
    have hInside : 2*K+6*(3*(2*K)+3)+1≤112*K := by omega
    have hP := Nat.le_trans hPrefix (Nat.mul_le_mul_left (2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49) hInside)
    have heP : 2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49*(112*K)=prefixCoefficient r*K := by dsimp only [prefixCoefficient]; ac_rfl
    rw [heP] at hP
    have hD := Proof.dischargeSecond_symbols
      (RankCutUpperRow.rule (1+2*r) k z (by omega) hzk hz (totalZero r F) (zeroPrefix r j F)
        (PrefixCounterUpdate.counter r j F) (F ⟨j,hj⟩) (FinitePaddedCounting.counter_width _ _)
        (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _))
      (PrefixCounterComparison.prove r j (negative F))
    have he : 4*(M*RankCutUpperRow.proofBudget (1+2*r))=(8*(2^r)^10*RankCutUpperRow.proofBudget (1+2*r))*K := by
      calc
        _ = (4*2)*(2^r)^10*RankCutUpperRow.proofBudget (1+2*r)*K := by dsimp only [M]; ac_rfl
        _ = _ := rfl
    have h4 := Nat.mul_le_mul_left 4 hs
    rw [he] at h4
    unfold pointCoefficient
    simp only [Nat.add_mul]
    omega
  · simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero]
    have h0 := zeroLeaf_symbols
    have h1 := zeroLeaf_size
    have h2 := condition_size r z K F hK hF
    have hBudget : CountingSplit.splitLeafBudget+GlobalSumConservation.leafSize+1≤
        (CountingSplit.splitLeafBudget+GlobalSumConservation.leafSize+1)*K := by
      have h := Nat.mul_le_mul_left (CountingSplit.splitLeafBudget+GlobalSumConservation.leafSize+1) hK
      simpa only [Nat.mul_one] using h
    unfold pointCoefficient
    simp only [Nat.add_mul,Nat.one_mul] at hBudget ⊢
    omega

theorem inputCoefficient_pos (r : Nat) : 1≤inputCoefficient r := by unfold inputCoefficient; omega
def coefficient (r : Nat) := 2^152*(2^r)^85*(inputCoefficient r+pointCoefficient r+conditionCoefficient r+1)
theorem prove_symbols (r k z K : Nat) (hzk : z<k) (hz : z<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (prove r k z hzk hz F).symbols≤coefficient r*K := by
  let S := inputCoefficient r*K
  have hS : 1≤S := Nat.mul_pos (inputCoefficient_pos r) hK
  have hKS : K≤S := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (inputCoefficient_pos r)
  have hR (i : Fin n) : (family r k F i).size≤S := Nat.le_trans (family_size r k K F hK hF i)
    (Nat.mul_le_mul_right K (by unfold inputCoefficient; omega))
  have hT (i : Fin n) : (OccurrenceTailCertificates.family r (k-z) F i).size≤S := by
    have h := OccurrenceTailCertificates.family_size r (k-z) K F hK hF i
    exact Nat.le_trans h (Nat.mul_le_mul_right K (by unfold inputCoefficient; omega))
  have hs := GlobalConservationBounds.proveUnder_symbols_polynomial r (extend (family r k F)) (fun _ => .bot) (extend (OccurrenceTailCertificates.family r (k-z) F)) (fun _ => .bot) (fun j _ => pointwise r k z hzk hz F j)
    S (pointCoefficient r*K) (conditionCoefficient r*K) hS
    (fun j _ => extend_bounded _ S hS hR j) (fun _ _ => hS)
    (fun j _ => extend_bounded _ S hS hT j) (fun _ _ => hS) (fun j _ => pointwise_symbols r k z K hzk hz F hK hF j)
    (by simpa only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] using condition_size r z K F hK hF)
  change (prove r k z hzk hz F).symbols≤_ at hs
  have hInside : S+pointCoefficient r*K+conditionCoefficient r*K+1≤
      (inputCoefficient r+pointCoefficient r+conditionCoefficient r+1)*K := by
    dsimp only [S]
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hm := Nat.mul_le_mul_left (2^152*(2^r)^85) hInside
  exact Nat.le_trans hs (by simpa only [coefficient,Nat.mul_assoc] using hm)

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n k z (hzk : z<k) (hz : z<2^(1+2*r)) K (F : Fin n → Formula),
    1≤K → (∀i,(F i).size≤K) → (prove r k z hzk hz F).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,inputCoefficient,pointCoefficient,prefixCoefficient,conditionCoefficient,RankCutSyntax.coefficient,
      RankCutSyntax.zeroCoefficient,RankCutSyntax.oneCoefficient,OccurrenceTailCertificates.familyFactor,
      RankCutUpperRow.proofBudget,RankCutUpperRow.formulaBudget,RankCutRow.rowBudget,
      RankCutRow.sumThresholdBudget,thresholdBudget,eqBudget,GlobalSumConservation.leafSize,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n k z hzk hz K F hK hF
  exact Nat.le_trans (prove_symbols r k z K hzk hz F hK hF)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.RankCutUpperCounting
