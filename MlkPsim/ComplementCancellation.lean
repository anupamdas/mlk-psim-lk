import MlkPsim.GlobalConservationBounds

/-! Ordinary-LK cancellation of equal counts from equal complementary totals.
The rule is first constructed on eight width-W words, then instantiated by
formula substitution. It does not assume that the pairs encode complements. -/
namespace MlkPsim.LK.ComplementCancellation
open CarrySave BalancedCarrySave BalancedSumCertificates CountingEquality
open BalancedCountingCertificates (implies implies2 useImp2 useImp2_symbols
  pairWord pairWord_width pairWord_bounded pairWord_blockSubst blockSubst blockSubst_size)

theorem cancel_eval (W : Nat) (p pbar q qbar : Pair) (v : Nat → Bool)
    (hp : PairWidth p W) (hpb : PairWidth pbar W)
    (hq : PairWidth q W) (hqb : PairWidth qbar W)
    (ht : (sumEq W p pbar q qbar).beval v=true)
    (he : (pairEq W p q).beval v=true) : (pairEq W pbar qbar).beval v=true := by
  have ht' := (sumEq_eval W p pbar q qbar v hp hpb hq hqb).mp ht
  have he' := (pairEq_eval W p q v hp hq).mp he
  apply (pairEq_eval W pbar qbar v hpb hqb).mpr
  omega

def template (W : Nat) : Formula :=
  implies2 (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6))
    (pairEq W (pairWord W 0) (pairWord W 4))
    (pairEq W (pairWord W 2) (pairWord W 6))

theorem template_eval (W : Nat) (v : Nat → Bool) : (template W).beval v=true := by
  have h := cancel_eval W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) v
    (pairWord_width W 0) (pairWord_width W 2) (pairWord_width W 4) (pairWord_width W 6)
  cases h1 : (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).beval v <;>
    cases h2 : (pairEq W (pairWord W 0) (pairWord W 4)).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (W : Nat) : (template W).AllAtoms (fun i => i<8*W) := by
  have h0 := pairWord_atoms_below W 0 8 (by decide)
  have h2 := pairWord_atoms_below W 2 8 (by decide)
  have h4 := pairWord_atoms_below W 4 8 (by decide)
  have h6 := pairWord_atoms_below W 6 8 (by decide)
  exact ⟨⟨sumEq_atoms _ _ _ _ _ _ h0 h2 h4 h6,pairEq_atoms _ _ _ _ h0 h4⟩,
    pairEq_atoms _ _ _ _ h2 h6⟩

def formulaBudget (W : Nat) : Nat := (40*(W+2)+8)*26^(2*W+3)

theorem template_size (W : Nat) : (template W).size≤formulaBudget W := by
  have hs := sumEq_template_size W 0 2 4 6
  have he1 := pairEq_template_size W 0 4
  have he2 := pairEq_template_size W 2 6
  have hp : 26^(W+1)≤26^(2*W+3) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht := Nat.mul_le_mul_left (10*(W+1)+1) hp
  have hpow : 1≤26^(2*W+3) := Nat.pow_pos (by decide)
  have hb : sumBudget W+2*eqBudget W+3≤formulaBudget W := by
    calc
      sumBudget W+2*eqBudget W+3
          ≤sumBudget W+2*((10*(W+1)+1)*26^(2*W+3))+3 := by
            change (10*(W+1)+1)*26^(W+1)≤(10*(W+1)+1)*26^(2*W+3) at ht
            unfold eqBudget
            omega
      _ ≤sumBudget W+2*((10*(W+1)+1)*26^(2*W+3))+3*26^(2*W+3) := by omega
      _ = ((10*(W+2)+1)+2*(10*(W+1)+1)+3)*26^(2*W+3) := by
        simp only [sumBudget,Nat.add_mul,Nat.mul_assoc]
      _ ≤formulaBudget W :=
        Nat.mul_le_mul_right (26^(2*W+3))
          (show (10*(W+2)+1)+2*(10*(W+1)+1)+3≤40*(W+2)+8 by omega)
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size]
  omega

def templateProof (W : Nat) : Proof [] [template W] :=
  tautology _ (8*W) (template_atoms W) (template_eval W)

def templateRule (W : Nat) :
    Proof [sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6),
      pairEq W (pairWord W 0) (pairWord W 4)] [pairEq W (pairWord W 2) (pairWord W 6)] :=
  useImp2 _ _ _ (templateProof W)

def cancelBudget (W : Nat) : Nat := truthBudget (8*W) (formulaBudget W)+20*formulaBudget W

theorem templateRule_symbols (W : Nat) : (templateRule W).symbols≤cancelBudget W := by
  have hc := tautology_symbols _ (8*W) (formulaBudget W) (template_atoms W)
    (template_eval W) (template_size W)
  have hu := useImp2_symbols _ _ _ (templateProof W)
  have hf := template_size W
  have hparts :
      (sumEq W (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)).size+
      (pairEq W (pairWord W 0) (pairWord W 4)).size+
      (pairEq W (pairWord W 2) (pairWord W 6)).size+1≤formulaBudget W := by
    simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size] at hf
    omega
  exact Nat.le_trans hu (Nat.add_le_add hc (Nat.mul_le_mul_left 20 hparts))

def cancelRule (W : Nat) (p pbar q qbar : Pair)
    (hp : PairWidth p W) (hpb : PairWidth pbar W)
    (hq : PairWidth q W) (hqb : PairWidth qbar W) :
    Proof [sumEq W p pbar q qbar,pairEq W p q] [pairEq W pbar qbar] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W p pbar q qbar hp hpb hq hqb,
          pairEq_pad W p q hp hq])
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairEq_pad W pbar qbar hpb hqb])
    ((templateRule W).subst (blockSubst W (pairInputs [p,pbar,q,qbar])))

theorem cancelRule_symbols (W K : Nat) (p pbar q qbar : Pair) (hK : 1≤K)
    (hp : PairWidth p W) (hpb : PairWidth pbar W)
    (hq : PairWidth q W) (hqb : PairWidth qbar W)
    (hbp : PairBounded p K) (hbpb : PairBounded pbar K)
    (hbq : PairBounded q K) (hbqb : PairBounded qbar K) :
    (cancelRule W p pbar q qbar hp hpb hq hqb).symbols≤K*cancelBudget W := by
  simp only [cancelRule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size W K _ hK (pairInputs_bounded [p,pbar,q,qbar] K (by
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hbp
      · exact hbpb
      · exact hbq
      · exact hbqb))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W)

private theorem multiply_powers (a b p q n : Nat) :
    (2^a*n^p)*(2^b*n^q)=2^(a+b)*n^(p+q) := by
  simp only [Nat.pow_add]
  ac_rfl

theorem formulaBudget_polynomial (r : Nat) : formulaBudget (1+2*r)≤2^33*(2^r)^21 := by
  have hl : 40*((1+2*r)+2)+8≤2^8*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 80 128
    have hc := Nat.mul_le_mul_right (2^r) (by decide : 208≤2^8)
    omega
  have hp : 26^(2*(1+2*r)+3)≤2^25*(2^r)^20 := by
    simpa only [show 2*(1+2*r)+3=4*r+5 by omega] using GlobalConservationBounds.pow26_affine r 4 5
  have hm := Nat.mul_le_mul hl hp
  have he : (2^8*(2^r))*(2^25*(2^r)^20)=2^33*(2^r)^21 := by
    simpa only [Nat.pow_one] using multiply_powers 8 25 1 20 (2^r)
  simpa only [formulaBudget,he] using hm

theorem cancelBudget_polynomial (r : Nat) : cancelBudget (1+2*r)≤2^78*(2^r)^58 := by
  have hb : 2^(8*(1+2*r))=2^8*(2^r)^16 := by
    rw [←Nat.pow_mul,←Nat.pow_add]
    congr 1
    omega
  have hl : 8*(1+2*r)+2≤26*(2^r) := by
    have h := GlobalConservationBounds.linear_bound r 16 10
    omega
  have hp : 2^r≤(2^r)^21 := Nat.le_pow (by decide)
  have hw : 8*(1+2*r)+2≤2^33*(2^r)^21 :=
    Nat.le_trans hl (Nat.mul_le_mul (by decide : 26≤2^33) hp)
  have ht := GlobalConservationBounds.truthCost_polynomial (8*(1+2*r)) (formulaBudget (1+2*r))
    (2^r) 8 16 33 21 (Nat.pow_pos (Nat.two_pow_pos r)) (Nat.le_of_eq hb)
    (formulaBudget_polynomial r) hw
  change GlobalConservationBounds.truthCost (8*(1+2*r)) (formulaBudget (1+2*r))≤2^77*(2^r)^58 at ht
  have hform := Nat.le_trans (formulaBudget_polynomial r)
    (Nat.mul_le_mul_left (2^33) (Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide : 21≤58)))
  have hc := Nat.mul_le_mul_right ((2^r)^58) (by decide : 2^77+20*2^33≤2^78)
  unfold cancelBudget truthBudget
  unfold GlobalConservationBounds.truthCost at ht
  omega

end MlkPsim.LK.ComplementCancellation
