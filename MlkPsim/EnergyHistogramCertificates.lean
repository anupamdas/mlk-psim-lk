import MlkPsim.EnergyHistogramSyntax

/-! Closed ordinary LK conversion of weighted bin counters to binary moment
words. Truth tables range only over the fixed-alphabet counter-pair proxy.
The final bound counts every formula occurrence in the substituted proof tree. -/
namespace MlkPsim.LK.EnergyHistogramCertificates
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramPoincareCertificates HistogramRowSyntax EnergyHistogramSyntax

def proxy (r s w : Nat) (p : Nat → Pair) := HistogramPairProxy.proxy (1+2*height r s w) p

def template (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :=
  formula r s w (proxy r s w p) (proxy_widths _ r s w p hp)

theorem template_atoms (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    (template r s w p hp).AllAtoms (fun k => k<2*blocks (2^w)*(1+2*height r s w)) := by
  apply formula_atoms
  intro k hk
  exact HistogramPairProxy.atoms _ _ p k hk
    (CounterPaddingStructure.width_mono _ (by simp only [height,EnergyWeightCopies.bins,EnergyWeightCopies.copies]; omega) (common_width r s w p hp k))

def templateProof (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) : Proof [] [template r s w p hp] :=
  tautology _ _ (template_atoms r s w p hp) (valid r s w _ (proxy_widths _ r s w p hp))

def prove (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) : Proof [] [formula r s w p hp] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,template,formula_subst,proxy]
    simp only [HistogramPairProxy.subst_all (1+2*height r s w) p
      (fun k => CounterPaddingStructure.width_mono _ (by simp only [height,EnergyWeightCopies.bins,EnergyWeightCopies.copies]; omega) (common_width r s w p hp k))])
    ((templateProof r s w p hp).subst (blockSubst (1+2*height r s w) (HistogramPairProxy.inputs p)))

theorem counter_bounded (r s w : Nat) (p : Nat → Pair)
    (hp : Widths r s w p) (hb : ∀k, PairBounded (p k) 1) :
    PairBounded (counter r s w p hp) ((2^height r s w)^20) := by
  have hn : 1≤(2^(r+s))^10 := Nat.pow_pos (Nat.two_pow_pos _)
  have hl (k : Nat) (hk : k<2^(EnergyWeightCopies.bins w+EnergyWeightCopies.copies w)) :
      PairBounded (HistogramCopiesTranspose.weightedLeaf (r+s) (EnergyWeightCopies.bins w) (EnergyWeightCopies.copies w) (EnergyWeightCopies.weight w) (EnergyHistogramSyntax.leaves r s w p hp) k).val ((2^(r+s))^10) := by
    dsimp only [HistogramCopiesTranspose.weightedLeaf]
    rw [dif_pos hk]
    split
    · dsimp only [EnergyHistogramSyntax.leaves]
      rw [dif_pos (BoundaryCountingCertificates.decode (EnergyWeightCopies.bins w) (EnergyWeightCopies.copies w) ⟨k,hk⟩).1.isLt]
      exact ⟨bounded_mono _ hn (hb _).1,bounded_mono _ hn (hb _).2⟩
    · simpa only [Nat.mul_one] using build_bounded_polynomial (r+s) (fun _ => Formula.bot) 1 (by decide) (by intro i hi; exact Nat.le_refl 1)
  have h := WeightedPairSum.bounded_polynomial (r+s) (EnergyWeightCopies.bins w+EnergyWeightCopies.copies w) _ _ hn hl
  have hr : r+s≤height r s w := by simp only [height,EnergyWeightCopies.bins,EnergyWeightCopies.copies]; omega
  have hw : EnergyWeightCopies.bins w+EnergyWeightCopies.copies w≤height r s w := by simp only [height,EnergyWeightCopies.bins,EnergyWeightCopies.copies]; omega
  have hm := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hw) 10)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hr) 10)
  rw [←Nat.pow_add] at hm
  exact ⟨bounded_mono _ hm h.1,bounded_mono _ hm h.2⟩

theorem encoding_budget (r s w : Nat) :
    7*2^(blocks (2^w)*((1+2*(r+s))+1))*26^((1+2*(r+s))+1)≤
      2^(13+2*blocks (2^w))*(2^height r s w)^(10+2*blocks (2^w)) := by
  let Q := blocks (2^w)
  let R := height r s w
  have ht : r+s≤R := by unfold R height; omega
  have hs : 2^(Q*((1+2*(r+s))+1))≤2^(2*Q)*(2^R)^(2*Q) := by
    have he : Q*((1+2*(r+s))+1)=2*Q+(r+s)*(2*Q) := by
      simp only [Nat.two_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one]; ac_rfl
    rw [he,Nat.pow_add,Nat.pow_mul 2 (r+s)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) ht) _)
  have h26 : 26^((1+2*(r+s))+1)≤2^10*(2^R)^10 := by
    have h := GlobalConservationBounds.pow26_affine (r+s) 2 2
    apply Nat.le_trans (by simpa only [show (1+2*(r+s))+1=2*(r+s)+2 by omega] using h)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) ht) _)
  have H := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 7≤2^3) hs) h26
  have he : 2^3*(2^(2*Q)*(2^R)^(2*Q))*(2^10*(2^R)^10)=2^(13+2*Q)*(2^R)^(10+2*Q) := by
    rw [show 13+2*Q=3+2*Q+10 by omega]
    simp only [Nat.pow_add]; ac_rfl
  rw [he] at H
  exact H

theorem word_bounded (r s w : Nat) (p : Nat → Pair)
    (hb : ∀k, PairBounded (p k) 1) :
    Bounded (word r s w p) (2^(13+2*blocks (2^w))*(2^height r s w)^(10+2*blocks (2^w))) := by
  have h := HistogramMomentWords.word_bounded w ((1+2*(r+s))+1) 2 (26^((1+2*(r+s))+1)) (HistogramPairPacking.input (2^w) (1+2*(r+s)) p) (Nat.pow_pos (by decide))
    (by simpa only [Nat.mul_one] using HistogramPairPacking.input_bounded (2^w) (1+2*(r+s)) 1 p (by decide) (fun k _ => hb k))
  exact bounded_mono _ (encoding_budget r s w) h

theorem formula_size (r s w : Nat) (p : Nat → Pair)
    (hp : Widths r s w p) (hb : ∀k, PairBounded (p k) 1) :
    (formula r s w p hp).size≤HistogramCheckBounds.formulaBudget (blocks (2^w)) (height r s w) := by
  let Q := blocks (2^w)
  let R := height r s w
  let B := 2^(13+2*Q)*(2^R)^(20+2*Q)
  have hB : 1≤B := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have hc := counter_bounded r s w p hp hb
  have hcb : (2^R)^20≤B := by
    have h := HistogramCheckBounds.raise R 0 20 (13+2*Q) (20+2*Q) (by omega) (by omega)
    simpa only [Nat.pow_zero,Nat.one_mul] using h
  have hw := word_bounded r s w p hb
  have hwb := HistogramCheckBounds.raise R (13+2*Q) (10+2*Q) (13+2*Q) (20+2*Q) (by omega) (by omega)
  have h := pairEq_size (1+2*R) B (counter r s w p hp) (word r s w p,[]) hB ⟨bounded_mono _ hcb hc.1,bounded_mono _ hcb hc.2⟩
    ⟨bounded_mono _ hwb hw,by intro F hF; cases hF⟩
  have h' : (formula r s w p hp).size≤(2^16*(2^R)^11)*B :=
    Nat.le_trans (by simpa only [eqBudget,Nat.mul_assoc] using h)
      (Nat.mul_le_mul_right B (GlobalConservationBounds.eqBudget_polynomial R))
  have he : (2^16*(2^R)^11)*B=2^(29+2*Q)*(2^R)^(31+2*Q) := by
    unfold B
    rw [show 29+2*Q=16+(13+2*Q) by omega,show 31+2*Q=11+(20+2*Q) by omega]
    simp only [Nat.pow_add]; ac_rfl
  rw [he] at h'
  exact Nat.le_trans h' (HistogramCheckBounds.raise R (29+2*Q) (31+2*Q) (50+2*Q) (35+2*Q) (by omega) (by omega))

theorem templateProof_symbols (r s w : Nat) (p : Nat → Pair) (hp : Widths r s w p) :
    (templateProof r s w p hp).symbols≤HistogramCheckBounds.proofBudget (blocks (2^w)) (height r s w) := by
  let Q := blocks (2^w)
  let R := height r s w
  have hs := formula_size r s w (proxy r s w p) (proxy_widths _ r s w p hp)
    (fun k => HistogramPairProxy.bounded _ p k)
  have ht := tautology_symbols _ _ _ (template_atoms r s w p hp)
    (valid r s w _ (proxy_widths _ r s w p hp)) hs
  have hb := GlobalConservationBounds.truthCost_polynomial (2*Q*(1+2*R)) (HistogramCheckBounds.formulaBudget Q R)
    (2^R) (2*Q) (4*Q) (50+2*Q) (35+2*Q) (Nat.pow_pos (Nat.two_pow_pos _))
    (by simpa only [show 2*(2*Q)=4*Q by omega] using Nat.le_of_eq (GlobalConservationBounds.branches_affine R (2*Q)))
    (Nat.le_refl _) (HistogramCheckBounds.variables_bound Q R)
  have hb' : (templateProof r s w p hp).symbols≤2^(103+6*Q)*(2^R)^(70+8*Q) :=
    Nat.le_trans ht (by simpa only [show 2*Q+(50+2*Q)+(50+2*Q)+3=103+6*Q by omega,
      show 4*Q+(35+2*Q)+(35+2*Q)=70+8*Q by omega] using hb)
  exact Nat.le_trans hb' (HistogramCheckBounds.raise R (103+6*Q) (70+8*Q) (104+6*Q) (70+8*Q) (by omega) (by omega))

theorem prove_symbols (r s w K : Nat) (p : Nat → Pair) (hp : Widths r s w p) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (prove r s w p hp).symbols≤HistogramCheckBounds.proofBudget (blocks (2^w)) (height r s w)*K := by
  simp only [prove,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded (1+2*height r s w) K p hK hb) _) (Nat.mul_le_mul_left K (templateProof_symbols r s w p hp))
  simpa only [Nat.mul_comm] using h

end MlkPsim.LK.EnergyHistogramCertificates
