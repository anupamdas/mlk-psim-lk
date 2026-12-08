import MlkPsim.ContractionSummaryArithmetic

namespace MlkPsim.LK.ContractionSummaryArithmetic
open CarrySave WordArithmetic BalancedCarrySave BalancedCountingCertificates
open CountingEquality BalancedSumCertificates EdgeExpansionEncoding

def operationBudget (U M : Nat) : Nat := 100*(U+2)*2^(2*U+4)*26^(2*U+3)*M

private theorem coefficient_bound (U M c e : Nat) (hc : c≤100*(U+2)) (he : e≤2*U+3) :
    c*(26^e*M)≤operationBudget U M := by
  have hh : 100*(U+2)≤100*(U+2)*2^(2*U+4) := by
    have h := Nat.mul_le_mul_left (100*(U+2)) (Nat.two_pow_pos (2*U+4))
    simpa only [Nat.mul_one] using h
  have h := Nat.mul_le_mul_right M (Nat.mul_le_mul (Nat.le_trans hc hh)
    (Nat.pow_le_pow_right (by decide : 1≤26) he))
  simpa only [operationBudget,Nat.mul_assoc] using h

theorem sumEq_size_common (W U M : Nat) (p q t u : Pair) (hW : W≤U) (hM : 1≤M)
    (hp : PairBounded p M) (hq : PairBounded q M) (ht : PairBounded t M) (hu : PairBounded u M) :
    (sumEq W p q t u).size≤operationBudget U M :=
  Nat.le_trans (sumEq_size W M p q t u hM hp hq ht hu)
    (coefficient_bound U M (10*(W+2)+1) (2*W+3) (by omega) (by omega))

theorem pairLe_size_common (W U M : Nat) (p q : Pair) (hW : W≤U) (hM : 1≤M)
    (hp : PairBounded p M) (hq : PairBounded q M) :
    (pairLe W p q).size≤operationBudget U M :=
  Nat.le_trans (pairLe_size W M p q hM hp hq)
    (coefficient_bound U M (15*(W+1)+1) (W+1) (by omega) (by omega))

theorem pairEq_size_common (W U M : Nat) (p q : Pair) (hW : W≤U) (hM : 1≤M)
    (hp : PairBounded p M) (hq : PairBounded q M) :
    (pairEq W p q).size≤operationBudget U M :=
  Nat.le_trans (pairEq_size W M p q hM hp hq)
    (coefficient_bound U M (10*(W+1)+1) (W+1) (by omega) (by omega))

theorem comparison_size_common (W V U n d a M : Nat) (p q : Pair)
    (hW : W≤U) (hV : V≤U) (hM : 1≤M) (hp : PairBounded p M) (hq : PairBounded q M) :
    (pairComparison W V n d a p q).size≤operationBudget U M := by
  have hP : 1≤26^(U+1)*M := Nat.mul_le_mul (Nat.pow_pos (by decide)) hM
  have hp' := bounded_mono (add_bounded W _ _ M hM hp.1 hp.2)
    (Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : W+1≤U+1)))
  have hq' := bounded_mono (add_bounded V _ _ M hM hq.1 hq.2)
    (Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : V+1≤U+1)))
  have h := compareWords_size n d a (26^(U+1)*M) _ _ hP hp' hq'
  simp only [add,ripple_length] at h
  have hh := Nat.mul_le_mul
    (Nat.mul_le_mul (show 7≤100*(U+2) by omega)
      (Nat.pow_le_pow_right (by decide : 1≤2) (show (W+1)+(V+1)≤2*U+4 by omega)))
    (Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 1≤26) (show U+1≤2*U+3 by omega)))
  exact Nat.le_trans h (by simpa only [operationBudget,Nat.mul_assoc] using hh)

def formulaBudget (R : Nat) : Nat := 16*operationBudget (1+2*R) (2*(2^R)^10)+16

theorem template_size (r s R n a : Nat) (hR : r+s≤R) :
    (template r s R n a).size≤formulaBudget R := by
  let U := 1+2*R
  let M := 2*(2^R)^10
  have hM : 1≤M := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos R))
  have hp (k : Nat) : PairBounded (atoms r s R k) M :=
    ⟨BalancedCarrySave.bounded_mono _ hM (atoms_bounded r s R k).1,
      BalancedCarrySave.bounded_mono _ hM (atoms_bounded r s R k).2⟩
  have hpos (m : Nat) := FiniteConstantCounters.positive_bounded r R m (by omega)
  have hneg (m : Nat) := FiniteConstantCounters.negative_bounded r R m (by omega)
  have h0 := sumEq_size_common (1+2*r) U M _ _ _ _ (by omega) hM (hp 0) (hp 1) (hpos n) (hneg n)
  have h1 := sumEq_size_common (1+2*r) U M _ _ _ _ (by omega) hM (hp 2) (hp 3) (hpos (2^r)) (hneg (2^r))
  have h2 := pairLe_size_common (1+2*r) U M _ _ (by omega) hM (hp 0) (hp 2)
  have h3 := pairLe_size_common (1+2*r) U M _ _ (by omega) hM (hp 1) (hp 3)
  have h4 := pairEq_size_common (1+2*(r+s)) U M _ _ (by omega) hM (hp 4) (hp 5)
  have h5 := pairEq_size_common U U M _ _ (Nat.le_refl _) hM (hp 4) (hp 6)
  have h6 := comparison_size_common (1+2*r) (1+2*(r+s)) U (2^r) (2^s) a M _ _
    (by omega) (by omega) hM (hp 2) (hp 4)
  have h7 := comparison_size_common (1+2*r) (1+2*(r+s)) U (2^r) (2^s) a M _ _
    (by omega) (by omega) hM (hp 3) (hp 5)
  have h8 := comparison_size_common (1+2*r) U U n (2*2^s) (2*a) M _ _
    (by omega) (Nat.le_refl _) hM (hp 0) (hp 6)
  dsimp only [U] at h5 h8
  simp only [template,structural,boundaries,expansions,conclusion,implies3,
    BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  change _≤16*operationBudget U M+16
  dsimp only [U] at *
  omega

theorem operationBudget_polynomial (R : Nat) :
    operationBudget (1+2*R) (2*(2^R)^10)≤2^41*(2^R)^35 := by
  have hl : 100*((1+2*R)+2)≤2^9*2^R := by
    have h := GlobalConservationBounds.linear_bound R 200 300
    have hh := Nat.mul_le_mul_right (2^R) (by decide : 500≤2^9)
    omega
  have he : 2^(2*(1+2*R)+4)=2^6*(2^R)^4 := by
    rw [show 2*(1+2*R)+4=6+R*4 by omega,Nat.pow_add,Nat.pow_mul]
  have h26 : 26^(2*(1+2*R)+3)≤2^25*(2^R)^20 := by
    simpa only [show 2*(1+2*R)+3=4*R+5 by omega] using
      GlobalConservationBounds.pow26_affine R 4 5
  have h := Nat.mul_le_mul_right (2*(2^R)^10)
    (Nat.mul_le_mul (Nat.mul_le_mul_right (2^(2*(1+2*R)+4)) hl) h26)
  rw [he] at h
  have rearrange : ((2^9*2^R)*(2^6*(2^R)^4))*(2^25*(2^R)^20)*(2*(2^R)^10)=
      2^41*(2^R)^35 := by
    rw [show (35:Nat)=1+4+20+10 from rfl]
    simp only [Nat.pow_add,Nat.pow_one]
    have hc : (2^41:Nat)=2^9*2^6*2^25*2 := by decide
    rw [hc]
    ac_rfl
  rw [rearrange] at h
  simpa only [operationBudget,he] using h

theorem formulaBudget_polynomial (R : Nat) : formulaBudget R≤2^46*(2^R)^35 := by
  have h := operationBudget_polynomial R
  have hp : 1≤(2^R)^35 := Nat.pow_pos (Nat.two_pow_pos R)
  have hc := Nat.mul_le_mul_right ((2^R)^35) (by decide : 16*2^41+16≤2^46)
  simp only [Nat.add_mul] at hc
  unfold formulaBudget
  omega

def proofBudget (R : Nat) : Nat := truthBudget (14*(1+2*R)) (formulaBudget R)+40*formulaBudget R

theorem templateRule_symbols (r s R n a : Nat) (hn : n≤2^r) (hR : r+s≤R) :
    (templateRule r s R n a hn hR).symbols≤proofBudget R := by
  have h := tautology_symbols _ _ _ (template_atoms r s R n a hR)
    (template_valid r s R n a hn hR) (template_size r s R n a hR)
  have hh := useImp3_symbols _ _ _ _ (templateProof r s R n a hn hR)
  have hf := template_size r s R n a hR
  simp only [template,implies3,BalancedCountingCertificates.implies,Formula.size] at hf
  have hm := Nat.mul_le_mul_left 40 (show
    (structural r n (atoms r s R)).size+(boundaries r s R (atoms r s R)).size+
      (expansions r s a (atoms r s R)).size+(conclusion r s R n a (atoms r s R)).size+1≤formulaBudget R by omega)
  exact Nat.le_trans hh (Nat.add_le_add h hm)

theorem proofBudget_polynomial (R : Nat) : proofBudget R≤2^110*(2^R)^98 := by
  have ht := GlobalConservationBounds.truthCost_polynomial (14*(1+2*R)) (formulaBudget R)
    (2^R) 14 28 46 35 (Nat.pow_pos (Nat.two_pow_pos R))
    (Nat.le_of_eq (GlobalConservationBounds.branches_affine R 14))
    (formulaBudget_polynomial R)
    (GlobalConservationBounds.widthVariables_bound R 14 46 35 (by decide) (by decide))
  change truthBudget (14*(1+2*R)) (formulaBudget R)≤2^109*(2^R)^98 at ht
  have hf := Nat.le_trans (formulaBudget_polynomial R)
    (Nat.mul_le_mul_left (2^46) (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 35≤98)))
  have hc := Nat.mul_le_mul_right ((2^R)^98) (by decide : 2^109+40*2^46≤2^110)
  rw [Nat.add_mul] at hc
  unfold proofBudget
  omega

theorem rule_symbols (r s R n a K : Nat) (hn : n≤2^r) (hR : r+s≤R)
    (p : Nat → Pair) (hp : Widths r s R p) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r s R n a hn hR p hp).symbols≤2^110*(2^R)^98*K := by
  have hi (i : Nat) : Bounded (inputs p i) K := by
    unfold inputs
    split
    · exact (hb _).1
    · exact (hb _).2
  have h := Proof.subst_symbols_le (blockSubst (1+2*R) (inputs p)) K hK
    (blockSubst_size _ _ _ hK hi) (templateRule r s R n a hn hR)
  have hh := Nat.mul_le_mul_left K (Nat.le_trans (templateRule_symbols r s R n a hn hR) (proofBudget_polynomial R))
  simp only [rule,DAG.castProof_symbols]
  exact Nat.le_trans h (by simpa only [Nat.mul_comm K] using hh)

end MlkPsim.LK.ContractionSummaryArithmetic
