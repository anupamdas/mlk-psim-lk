import MlkPsim.MirroredHalverOverflowNumeric

namespace MlkPsim.LK.MirroredHalverOverflowCertificates
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates BalancedUpperCertificates OccurrenceTailInvariant
open HalverOverflowNumeric (sums coarse)
open MirroredHalverOverflowNumeric
open HalverOverflowCertificates (sums_subst coarse_subst sums_pad coarse_pad)

def template (W m q k : Nat) := stepFormula W m q k (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 8)

theorem template_atoms (W m q k : Nat) : (template W m q k).AllAtoms (fun i => i<10*W) := by
  have hp (j : Nat) (hj : j+2≤10) := pairWord_atoms_below W j 10 hj
  have hn (x : Nat) := natPair_atoms (fun i => i<10*W) W x
  have hz := zeroPair_atoms (fun i => i<10*W)
  have hS : (sums W m (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 8)).AllAtoms (fun i => i<10*W) :=
    ⟨sumEq_atoms _ W _ _ _ _ (hp 4 (by decide)) (hp 6 (by decide)) (hp 0 (by decide)) hz,
      ⟨sumEq_atoms _ W _ _ _ _ (hp 6 (by decide)) (hp 8 (by decide)) (hn m) hz,
        sumEq_atoms _ W _ _ _ _ (hp 0 (by decide)) (hp 2 (by decide)) (hn (2*m)) hz⟩⟩
  have hu (j x : Nat) (hj : j+2≤10) := pairUpper_atoms (fun i => i<10*W) W x (pairWord W j) (hp j hj)
  exact ⟨⟨hS,⟨⟨⟨hu 0 m (by decide),hu 4 (m/q) (by decide)⟩,⟨hu 2 m (by decide),hu 8 (m/q) (by decide)⟩⟩,hu 2 k (by decide)⟩⟩,hu 8 (k-m+m/q) (by decide)⟩

def formulaBudget (W : Nat) := 3*sumBudget W+6*thresholdBudget W+30
def proofBudget (W : Nat) := truthBudget (10*W) (formulaBudget W)+40*formulaBudget W

theorem upper_template_size (W j k : Nat) : (pairUpper W k (pairWord W j)).size≤thresholdBudget W+1 := by
  simpa only [Nat.mul_one,thresholdBudget] using pairUpper_size W k 1 (pairWord W j) (by decide) (pairWord_bounded W j)

theorem template_size (W m q k : Nat) : (template W m q k).size≤formulaBudget W := by
  have hA : (sumEq W (pairWord W 4) (pairWord W 6) (pairWord W 0) zeroPair).size≤sumBudget W := by
    simpa only [sumBudget,Nat.mul_one] using sumEq_size W 1 _ _ _ _ (by decide)
      (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _) (zeroPair_bounded 1)
  have hB : (sumEq W (pairWord W 6) (pairWord W 8) (natPair W m) zeroPair).size≤sumBudget W := by
    simpa only [sumBudget,Nat.mul_one] using sumEq_size W 1 _ _ _ _ (by decide)
      (pairWord_bounded _ _) (pairWord_bounded _ _) (natPair_bounded W m 1 (by decide)) (zeroPair_bounded 1)
  have hC : (sumEq W (pairWord W 0) (pairWord W 2) (natPair W (2*m)) zeroPair).size≤sumBudget W := by
    simpa only [sumBudget,Nat.mul_one] using sumEq_size W 1 _ _ _ _ (by decide)
      (pairWord_bounded _ _) (pairWord_bounded _ _) (natPair_bounded W (2*m) 1 (by decide)) (zeroPair_bounded 1)
  have h0 := upper_template_size W 0 m
  have h1 := upper_template_size W 4 (m/q)
  have h2 := upper_template_size W 2 m
  have h3 := upper_template_size W 8 (m/q)
  have h4 := upper_template_size W 2 k
  have h5 := upper_template_size W 8 (k-m+m/q)
  simp only [template,stepFormula,sums,coarse,implies3,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def templateProof (W m q k : Nat) (hm : 2*m<2^W) := tautology _ (10*W) (template_atoms W m q k)
  (stepFormula_eval W m q k hm _ _ _ _ _ (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _))
def templateRule (W m q k : Nat) (hm : 2*m<2^W) := useImp3 _ _ _ _ (templateProof W m q k hm)

theorem templateRule_symbols (W m q k : Nat) (hm : 2*m<2^W) : (templateRule W m q k hm).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W m q k)
    (stepFormula_eval W m q k hm _ _ _ _ _ (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)) (template_size W m q k)
  have hr := useImp3_symbols _ _ _ _ (templateProof W m q k hm)
  change (templateProof W m q k hm).symbols≤_ at hp
  change (templateRule W m q k hm).symbols≤_ at hr
  have hs := template_size W m q k
  simp only [template,stepFormula,implies3,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 40 (by omega)))

def rule (W m q k : Nat) (hm : 2*m<2^W) (X Y L R Z : Pair) (hX : PairWidth X W) (hY : PairWidth Y W)
    (hL : PairWidth L W) (hR : PairWidth R W) (hZ : PairWidth Z W) :
    Proof [sums W m X Y L R Z,coarse W m q X Y L Z,pairUpper W k Y] [pairUpper W (k-m+m/q) Z] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sums_subst,coarse_subst,pairUpper_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sums_pad W m X Y L R Z hX hY hL hR hZ,coarse_pad W m q X Y L Z hX hY hL hZ,pairUpper_pad W k Y hY])
    (by simp only [List.map_cons,List.map_nil,pairUpper_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,pairUpper_pad W (k-m+m/q) Z hZ])
    ((templateRule W m q k hm).subst (blockSubst W (pairInputs [X,Y,L,R,Z])))

theorem rule_symbols (W m q k M : Nat) (hm : 2*m<2^W) (X Y L R Z : Pair) (hX : PairWidth X W) (hY : PairWidth Y W)
    (hL : PairWidth L W) (hR : PairWidth R W) (hZ : PairWidth Z W) (hM : 1≤M)
    (hbX : PairBounded X M) (hbY : PairBounded Y M) (hbL : PairBounded L M) (hbR : PairBounded R M) (hbZ : PairBounded Z M) :
    (rule W m q k hm X Y L R Z hX hY hL hR hZ).symbols≤M*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ M hM (blockSubst_size W M _ hM (pairInputs_bounded [X,Y,L,R,Z] M (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hbX
    · exact hbY
    · exact hbL
    · exact hbR
    · exact hbZ))) _)
  exact Nat.mul_le_mul_left M (templateRule_symbols W m q k hm)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,sumBudget,thresholdBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.MirroredHalverOverflowCertificates
