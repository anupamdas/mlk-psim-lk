import MlkPsim.HistogramRowCheck

/-! Polynomial budgets for Shannon checks on a fixed number of logarithmic
counter pairs. The exponent depends on the label alphabet, not graph size. -/
namespace MlkPsim.LK.HistogramCheckBounds
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramPoincareCertificates

def formulaBudget (Q R : Nat) := 2^(50+2*Q)*(2^R)^(35+2*Q)
def proofBudget (Q R : Nat) := 2^(104+6*Q)*(2^R)^(70+8*Q)

theorem raise (R c d C D : Nat) (hc : c≤C) (hd : d≤D) :
    2^c*(2^R)^d≤2^C*(2^R)^D :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd)

theorem check_size (m t R d a : Nat) (p : Nat → Pair) (c : PoincarePremiseAssembly.Check m)
    (ht : t≤R) (hp : ∀k, k<blocks m → PairBounded (p k) 1) :
    (HistogramCheckSyntax.formula m (1+2*t) d a p c).size≤2^(13+2*blocks m)*(2^R)^(10+2*blocks m) := by
  have h := HistogramCheckSyntax.formula_size m (1+2*t) d a 1 p c (by decide) hp
  have hs : 2^(blocks m*((1+2*t)+1))≤2^(2*blocks m)*(2^R)^(2*blocks m) := by
    have he : blocks m*((1+2*t)+1)=2*blocks m+t*(2*blocks m) := by
      simp only [Nat.two_mul,Nat.mul_add,Nat.mul_one]; ac_rfl
    rw [he,Nat.pow_add,Nat.pow_mul 2 t]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) ht) _)
  have h26 : 26^((1+2*t)+1)≤2^10*(2^R)^10 := by
    have h0 := GlobalConservationBounds.pow26_affine t 2 2
    apply Nat.le_trans (by simpa only [show (1+2*t)+1=2*t+2 by omega] using h0)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) ht) _)
  have H := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 7≤2^3) hs) h26
  have he : 2^3*(2^(2*blocks m)*(2^R)^(2*blocks m))*(2^10*(2^R)^10)=
      2^(13+2*blocks m)*(2^R)^(10+2*blocks m) := by
    rw [show 13+2*blocks m=3+2*blocks m+10 by omega]
    simp only [Nat.pow_add]; ac_rfl
  rw [he] at H
  exact Nat.le_trans (by simpa only [Nat.mul_one] using h) H

theorem implication_size (Q R : Nat) (A B : Formula)
    (hA : A.size≤2^41*(2^R)^35)
    (hB : B.size≤2^(13+2*Q)*(2^R)^(10+2*Q)) :
    (BalancedCountingCertificates.implies A B).size≤formulaBudget Q R := by
  have h0 := Nat.le_trans hA (raise R 41 35 (48+2*Q) (35+2*Q) (by omega) (by omega))
  have h1 := Nat.le_trans hB (raise R (13+2*Q) (10+2*Q) (48+2*Q) (35+2*Q) (by omega) (by omega))
  have hp : 1≤2^(48+2*Q)*(2^R)^(35+2*Q) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have he : formulaBudget Q R=4*(2^(48+2*Q)*(2^R)^(35+2*Q)) := by
    unfold formulaBudget
    rw [show 50+2*Q=2+(48+2*Q) by omega,Nat.pow_add]
    simp only [show (2^2:Nat)=4 from rfl,Nat.mul_assoc]
  rw [he]
  simp only [BalancedCountingCertificates.implies,Formula.size]
  omega

theorem variables_bound (Q R : Nat) : 2*Q*(1+2*R)+2≤formulaBudget Q R := by
  have hn : 2*Q+1≤2^(2*Q) := Nat.lt_two_pow_self
  have hc : 6*Q+2≤2^(50+2*Q) := by
    have H := Nat.mul_le_mul_left (2^50) hn
    rw [Nat.pow_add]
    omega
  exact GlobalConservationBounds.widthVariables_bound R (2*Q) (50+2*Q) (35+2*Q) (by simpa only [←Nat.mul_assoc] using hc) (by omega)

theorem template_rule_symbols (Q R : Nat) (A B : Formula)
    (ha : (BalancedCountingCertificates.implies A B).AllAtoms (fun k => k<2*Q*(1+2*R)))
    (hv : ∀v, (BalancedCountingCertificates.implies A B).beval v=true)
    (hs : (BalancedCountingCertificates.implies A B).size≤formulaBudget Q R) :
    (useImp A B (tautology _ _ ha hv)).symbols≤proofBudget Q R := by
  have ht := tautology_symbols _ _ _ ha hv hs
  have hb := GlobalConservationBounds.truthCost_polynomial (2*Q*(1+2*R)) (formulaBudget Q R)
    (2^R) (2*Q) (4*Q) (50+2*Q) (35+2*Q) (Nat.pow_pos (Nat.two_pow_pos _))
    (by simpa only [show 2*(2*Q)=4*Q by omega] using Nat.le_of_eq (GlobalConservationBounds.branches_affine R (2*Q)))
    (Nat.le_refl _) (variables_bound Q R)
  have hproof : (tautology _ _ ha hv).symbols≤2^(103+6*Q)*(2^R)^(70+8*Q) :=
    Nat.le_trans ht (by simpa only [show 2*Q+(50+2*Q)+(50+2*Q)+3=103+6*Q by omega,
      show 4*Q+(35+2*Q)+(35+2*Q)=70+8*Q by omega] using hb)
  have hcoeff : 12*2^(50+2*Q)≤2^(103+6*Q) := by
    have h0 := Nat.mul_le_mul_right (2^(50+2*Q)) (by decide : 12≤2^4)
    rw [←Nat.pow_add] at h0
    exact Nat.le_trans h0 (Nat.pow_le_pow_right (by decide) (by omega))
  have hf : 12*formulaBudget Q R≤2^(103+6*Q)*(2^R)^(70+8*Q) := by
    have H := Nat.mul_le_mul hcoeff (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by omega : 35+2*Q≤70+8*Q))
    simpa only [formulaBudget,Nat.mul_assoc] using H
  have hu := useImp_symbols A B (tautology _ _ ha hv)
  have hs' : A.size+B.size+1≤formulaBudget Q R := by
    simp only [BalancedCountingCertificates.implies,Formula.size] at hs
    omega
  have H := Nat.mul_le_mul_left 12 hs' 
  have he : proofBudget Q R=2*(2^(103+6*Q)*(2^R)^(70+8*Q)) := by
    unfold proofBudget
    rw [show 104+6*Q=(103+6*Q)+1 by omega,Nat.pow_succ]
    ac_rfl
  rw [he]
  omega

end MlkPsim.LK.HistogramCheckBounds
