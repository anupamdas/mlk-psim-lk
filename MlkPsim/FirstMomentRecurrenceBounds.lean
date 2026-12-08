import MlkPsim.FirstMomentRecurrenceCheck

namespace MlkPsim.LK.FirstMomentRecurrenceCheck
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates

def replicationBound (q a : Nat) := (2^(q+a+1))^10
def formulaBudget (W q a : Nat) := 2*eqBudget W*replicationBound q a+7*2^(8*W)+3
def proofBudget (W q a : Nat) := truthBudget (18*W) (formulaBudget W q a)+12*formulaBudget W q a

theorem template_size (r q a W E F : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p)
    (hE : E≤W) (hF : F≤W) : (template r q a W E F p hp).size≤formulaBudget W q a := by
  let z := HistogramPairProxy.proxy W p
  let hz := proxy_widths r q a W E F p hp
  let D := replicationBound q a
  have hD : 1≤D := Nat.pow_pos (Nat.two_pow_pos _)
  have hb (k) : PairBounded (z k) D :=
    ⟨bounded_mono _ hD (HistogramPairProxy.bounded W p k).1,bounded_mono _ hD (HistogramPairProxy.bounded W p k).2⟩
  have h0 := PortReplicationCertificates.repeated_bounded r q 1 (z 8) hz.base (by decide) (HistogramPairProxy.bounded W p 8)
  have h1 := PortReplicationCertificates.repeated_bounded r (q+a+1) 1 (z 8) hz.base (by decide) (HistogramPairProxy.bounded W p 8)
  have hd : (2^q)^10≤D := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 10
  simp only [Nat.mul_one] at h0 h1
  have hr0 : PairBounded (PortReplicationCertificates.repeated r q (z 8) hz.base) D :=
    ⟨bounded_mono _ hd h0.1,bounded_mono _ hd h0.2⟩
  have heq (V : Nat) (hV : V≤W) (x y : Pair) (hx : PairBounded x D) (hy : PairBounded y D) :
      (pairEq V x y).size≤eqBudget W*D := by
    have hv := pairEq_size V D x y hD hx hy
    have hh := Nat.mul_le_mul (show 10*(V+1)+1≤10*(W+1)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : V+1≤W+1))
    exact Nat.le_trans (by simpa only [eqBudget,Nat.mul_assoc] using hv) (Nat.mul_le_mul_right D hh)
  have hs0 := heq E hE ((z 1).1,[]) _ ⟨(hb 1).1,by intro f hf; cases hf⟩ hr0
  have hs1 := heq F hF ((z 2).1,[]) _ ⟨(hb 2).1,by intro f hf; cases hf⟩ h1
  have ht := BoundedMultiplication.select_size (pad (8*W) (HistogramSummaryPacking.pack W 8 (words z)))
    (CenteredDissipationCertificates.check W (2^a) 2) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (HistogramSummaryPacking.pack_bounded W 8 1 (words z) (by decide)
      (fun k _ => (HistogramPairProxy.bounded W p k).1)))
  simp only [pad_length,Nat.mul_one] at ht
  change (target a W z).size≤7*2^(8*W) at ht
  change (implies (source r q a E F z hz.base) (target a W z)).size≤_
  simp only [implies,source,Formula.size]
  unfold formulaBudget
  change _≤2*eqBudget W*D+7*2^(8*W)+3
  rw [Nat.mul_assoc]
  omega

theorem rule_symbols (r q a W E F K : Nat) (p : Nat → Pair) (hp : Widths r q a W E F p)
    (hE : E≤W) (hF : F≤W) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r q a W E F p hp).symbols≤proofBudget W q a*K := by
  have hs := template_size r q a W E F p hp hE hF
  have ht := tautology_symbols _ _ _ (template_atoms r q a W E F p hp) (template_valid r q a W E F p hp) hs
  have hu := useImp_symbols _ _ (templateProof r q a W E F p hp)
  change (templateProof r q a W E F p hp).symbols≤_ at ht
  change (templateRule r q a W E F p hp).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hs
  have hsize : (templateRule r q a W E F p hp).symbols≤proofBudget W q a := by
    unfold proofBudget; omega
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded W K p hK hb) _)
    (Nat.mul_le_mul_left K hsize)
  simpa only [Nat.mul_comm] using h

/-- An explicit polynomial bound in 2^R; q,a only affect its coefficient. -/
theorem formulaBudget_polynomial (R q a : Nat) :
    formulaBudget (1+2*R) q a≤2^(20+10*(q+a+1))*(2^R)^16 := by
  let D := replicationBound q a
  let P := (2^R)^16
  have hD : 1≤D := Nat.pow_pos (Nat.two_pow_pos _)
  have hP : 1≤P := Nat.pow_pos (Nat.two_pow_pos _)
  have he := Nat.le_trans (GlobalConservationBounds.eqBudget_polynomial R)
    (Nat.mul_le_mul_left (2^16) (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 11≤16)))
  have heD := Nat.mul_le_mul_right D he
  have hm : P≤D*P := by simpa using Nat.mul_le_mul_right P hD
  have hpow : 2^(8*(1+2*R))=2^8*P := by
    calc
      _ = 2^(8+R*16) := by congr 1; omega
      _ = _ := by rw [Nat.pow_add,Nat.pow_mul]
  have hc : 2^(20+10*(q+a+1))=2^20*D := by
    dsimp [D,replicationBound]
    rw [Nat.pow_add]
    congr 1
    rw [←Nat.pow_mul,Nat.mul_comm]
  unfold formulaBudget
  rw [hpow,hc]
  change 2*eqBudget (1+2*R)*D+7*(2^8*P)+3≤(2^20*D)*P
  simp only [Nat.mul_assoc] at heD ⊢
  have hDP : 1≤D*P := Nat.mul_pos hD hP
  have heD' : eqBudget (1+2*R)*D≤2^16*(D*P) := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using heD
  omega

def polynomialCoefficient (q a : Nat) :=
  2^(21+2*(20+10*(q+a+1)))+12*2^(20+10*(q+a+1))
theorem proofBudget_polynomial (R q a : Nat) :
    proofBudget (1+2*R) q a≤polynomialCoefficient q a*(2^R)^68 := by
  let C := 20+10*(q+a+1)
  have hv : 2^(18*(1+2*R))=2^18*(2^R)^36 := by
    rw [←Nat.pow_mul,←Nat.pow_add]; congr 1; omega
  have hl : 18*(1+2*R)+2≤56*(2^R) := by
    have := GlobalConservationBounds.linear_bound R 36 20; omega
  have hw : 18*(1+2*R)+2≤2^C*(2^R)^16 := Nat.le_trans hl
    (Nat.mul_le_mul (Nat.le_trans (by decide : 56≤2^20) (Nat.pow_le_pow_right (by decide) (by dsimp [C]; omega)))
      (Nat.le_pow (by decide)))
  have ht := GlobalConservationBounds.truthCost_polynomial (18*(1+2*R)) (formulaBudget (1+2*R) q a)
    (2^R) 18 36 C 16 (Nat.pow_pos (Nat.two_pow_pos R)) (Nat.le_of_eq hv) (formulaBudget_polynomial R q a) hw
  have hf := Nat.le_trans (formulaBudget_polynomial R q a)
    (Nat.mul_le_mul_left (2^C) (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 16≤68)))
  change truthBudget (18*(1+2*R)) (formulaBudget (1+2*R) q a)≤2^(18+C+C+3)*(2^R)^68 at ht
  have hx : 18+C+C+3=21+2*C := by omega
  rw [hx] at ht
  unfold proofBudget polynomialCoefficient
  rw [Nat.add_mul]
  simp only [Nat.mul_assoc]
  exact Nat.add_le_add ht (Nat.mul_le_mul_left 12 hf)

end MlkPsim.LK.FirstMomentRecurrenceCheck
