import MlkPsim.RankCutLowerRow

namespace MlkPsim.LK.RankCutLowerCounting
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates PermutationCounting
open RankCutSyntax OccurrenceTailInvariant
variable {n : Nat}

def condition (r z : Nat) (F : Fin n → Formula) := pairEq (1+2*r) (totalZero r F) (natPair (1+2*r) z)
def zeroLeaf : Proof [] [GlobalSumConservation.leafEquation .bot .bot .bot .bot] :=
  DAG.castProof rfl (by simp only [CountingSplit.leafFormula,Bool.false_eq_true,↓reduceIte]) (CountingSplit.leafProof false .bot)
def pointwise (r k z : Nat) (hkz : k≤z) (hz : z<2^(1+2*r)) (F : Fin n → Formula) (j : Nat) :
    Proof [condition r z F] [GlobalSumConservation.leafEquation (extend (family r k F) j) .bot (extend F j)
      (extend (OccurrenceTailCertificates.family r k (negative F)) j)] :=
  if hj : j<n then
    DAG.castProof rfl (by rw [extend_below _ j hj,extend_below _ j hj,extend_below _ j hj]; rfl)
      (RankCutLowerRow.rule (1+2*r) k z (by omega) hkz hz (totalZero r F) (zeroPrefix r j F)
        (PrefixCounterUpdate.counter r j F) (F ⟨j,hj⟩) (FinitePaddedCounting.counter_width _ _)
        (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _))
  else DAG.castProof rfl (by simp only [extend,hj,↓reduceDIte])
    (.weak zeroLeaf (by intro A hA; cases hA) (fun _ h => h))

def formula (r k : Nat) (F : Fin n → Formula) := sumEq (1+2*r) (FinitePaddedCounting.counter r (family r k F))
  (FiniteMaskPartition.zero r) (FinitePaddedCounting.counter r F)
  (FinitePaddedCounting.counter r (OccurrenceTailCertificates.family r k (negative F)))
def prove (r k z : Nat) (hkz : k≤z) (hz : z<2^(1+2*r)) (F : Fin n → Formula) : Proof [condition r z F] [formula r k F] :=
  GlobalSumConservation.proveUnder r (extend (family r k F)) (fun _ => .bot) (extend F)
    (extend (OccurrenceTailCertificates.family r k (negative F))) (fun j _ => pointwise r k z hkz hz F j)

def conditionCoefficient (r : Nat) := 2*(2^r)^10*eqBudget (1+2*r)
def pointCoefficient (r : Nat) := 2*(2^r)^10*RankCutLowerRow.proofBudget (1+2*r)+conditionCoefficient r+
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

theorem pointwise_symbols (r k z K : Nat) (hkz : k≤z) (hz : z<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) (j : Nat) : (pointwise r k z hkz hz F j).symbols≤pointCoefficient r*K := by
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
    have hs := RankCutLowerRow.rule_symbols (1+2*r) k z M (by omega) hkz hz (totalZero r F) (zeroPrefix r j F)
      (PrefixCounterUpdate.counter r j F) (F ⟨j,hj⟩) (FinitePaddedCounting.counter_width _ _)
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) hM
      (totalZero_bounded r K F hK hF) (zeroPrefix_bounded r j K F hK hF) (onePrefix_bounded r j K F hK hF)
      (Nat.le_trans (hF _) hKM)
    have he : M*RankCutLowerRow.proofBudget (1+2*r)=(2*(2^r)^10*RankCutLowerRow.proofBudget (1+2*r))*K := by dsimp only [M]; ac_rfl
    rw [he] at hs
    have hc : 2*(2^r)^10*RankCutLowerRow.proofBudget (1+2*r)≤pointCoefficient r := by unfold pointCoefficient; omega
    exact Nat.le_trans hs (Nat.mul_le_mul_right K hc)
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
theorem prove_symbols (r k z K : Nat) (hkz : k≤z) (hz : z<2^(1+2*r)) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (prove r k z hkz hz F).symbols≤coefficient r*K := by
  let S := inputCoefficient r*K
  have hS : 1≤S := Nat.mul_pos (inputCoefficient_pos r) hK
  have hKS : K≤S := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (inputCoefficient_pos r)
  have hR (i : Fin n) : (family r k F i).size≤S := Nat.le_trans (family_size r k K F hK hF i)
    (Nat.mul_le_mul_right K (by unfold inputCoefficient; omega))
  have hT (i : Fin n) : (OccurrenceTailCertificates.family r k (negative F) i).size≤S := by
    have h := OccurrenceTailCertificates.family_size r k (2*K) (negative F) (by omega) (negative_size K F hK hF) i
    have he : OccurrenceTailCertificates.familyFactor r*(2*K)=(2*OccurrenceTailCertificates.familyFactor r)*K := by ac_rfl
    rw [he] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right K (by unfold inputCoefficient; omega))
  have hs := GlobalConservationBounds.proveUnder_symbols_polynomial r (extend (family r k F)) (fun _ => .bot) (extend F)
    (extend (OccurrenceTailCertificates.family r k (negative F))) (fun j _ => pointwise r k z hkz hz F j)
    S (pointCoefficient r*K) (conditionCoefficient r*K) hS
    (fun j _ => extend_bounded _ S hS hR j) (fun _ _ => hS)
    (fun j _ => extend_bounded F S hS (fun i => Nat.le_trans (hF i) hKS) j)
    (fun j _ => extend_bounded _ S hS hT j) (fun j _ => pointwise_symbols r k z K hkz hz F hK hF j)
    (by simpa only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] using condition_size r z K F hK hF)
  change (prove r k z hkz hz F).symbols≤_ at hs
  have hInside : S+pointCoefficient r*K+conditionCoefficient r*K+1≤
      (inputCoefficient r+pointCoefficient r+conditionCoefficient r+1)*K := by
    dsimp only [S]
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hm := Nat.mul_le_mul_left (2^152*(2^r)^85) hInside
  exact Nat.le_trans hs (by simpa only [coefficient,Nat.mul_assoc] using hm)

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n k z (hkz : k≤z) (hz : z<2^(1+2*r)) K (F : Fin n → Formula),
    1≤K → (∀i,(F i).size≤K) → (prove r k z hkz hz F).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,inputCoefficient,pointCoefficient,conditionCoefficient,RankCutSyntax.coefficient,
      RankCutSyntax.zeroCoefficient,RankCutSyntax.oneCoefficient,OccurrenceTailCertificates.familyFactor,
      RankCutLowerRow.proofBudget,RankCutLowerRow.formulaBudget,RankCutRow.rowBudget,
      RankCutRow.sumThresholdBudget,thresholdBudget,eqBudget,GlobalSumConservation.leafSize,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n k z hkz hz K F hK hF
  exact Nat.le_trans (prove_symbols r k z K hkz hz F hK hF)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.RankCutLowerCounting
