import MlkPsim.RankCutRow

namespace MlkPsim.LK.RankCutLowerRow
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedSumCertificates
open RankCutRow OccurrenceTailInvariant GlobalSumConservation

def leaf (W k : Nat) (Z P0 P1 : Pair) (A : Formula) := GlobalSumConservation.leafEquation (row W k Z P0 P1 A) .bot A (zeroTail W k P0 A)
theorem leaf_eval (W k z : Nat) (hkz : k≤z) (hz : z<2^W) (Z P0 P1 : Pair) (A : Formula)
    (hZ : PairWidth Z W) (_h0 : PairWidth P0 W) (h1 : PairWidth P1 W) (v : Nat → Bool)
    (hE : (pairEq W Z (natPair W z)).beval v=true) : (leaf W k Z P0 P1 A).beval v=true := by
  have he := (pairEq_eval W Z (natPair W z) v hZ (natPair_width _ _)).mp hE
  rw [natPair_value W z v hz] at he
  have hOne : (BinaryThresholds.threshold (W+2) k (sumWord W Z P1)).beval v=true := by
    apply (BinaryThresholds.threshold_eval (W+2) k _ v (by rw [sumWord_length]; exact Nat.le_refl _)).mpr
    rw [sumWord_value W Z P1 v hZ h1,he]
    omega
  apply (GlobalSumConservation.leafEquation_eval (row W k Z P0 P1 A) .bot A (zeroTail W k P0 A) v).mpr
  cases hA : A.beval v <;>
    simp only [row,zeroTail,OccurrenceTailStepSyntax.selected,Formula.beval,hA,hOne,Bool.not_false,Bool.not_true,
      Bool.true_and,Bool.false_and,Bool.false_or,Bool.or_false,show BinaryAdder.bit false=0 by rfl,
      show BinaryAdder.bit true=1 by rfl,Nat.add_zero,Nat.zero_add]

def template (W k z : Nat) := implies (pairEq W (pairWord W 0) (natPair W z))
  (leaf W k (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W)))
theorem template_eval (W k z : Nat) (hkz : k≤z) (hz : z<2^W) (v : Nat → Bool) : (template W k z).beval v=true := by
  have step := leaf_eval W k z hkz hz (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W))
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) v
  cases h : (pairEq W (pairWord W 0) (natPair W z)).beval v
  · simp only [template,implies,Formula.beval,h,Bool.not_false,Bool.true_or]
  · simp only [template,implies,Formula.beval,h,Bool.not_true,Bool.false_or]
    exact step h

theorem template_atoms (W k z : Nat) (hW : 1≤W) : (template W k z).AllAtoms (fun i => i<8*W) := by
  have hZ := pairWord_atoms_below W 0 8 (by decide)
  have h0 := pairWord_atoms_below W 2 8 (by decide)
  have h1 := pairWord_atoms_below W 4 8 (by decide)
  have hA : (Formula.atom (6*W)).AllAtoms (fun i => i<8*W) := by change 6*W<8*W; omega
  refine ⟨pairEq_atoms _ W _ _ hZ (natPair_atoms _ W z),?_⟩
  exact sumEq_atoms _ 1 _ _ _ _ (OccurrenceTailStepSyntax.base_atoms _ _ (row_atoms _ W k _ _ _ _ hZ h0 h1 hA))
    (OccurrenceTailStepSyntax.base_atoms _ .bot True.intro) (OccurrenceTailStepSyntax.base_atoms _ _ hA)
    (OccurrenceTailStepSyntax.base_atoms _ _ (zeroTail_atoms _ W k _ _ h0 hA))

def formulaBudget (W : Nat) := eqBudget W+GlobalSumConservation.leafSize*rowBudget W+2
def proofBudget (W : Nat) := truthBudget (8*W) (formulaBudget W)+12*formulaBudget W
theorem template_size (W k z : Nat) : (template W k z).size≤formulaBudget W := by
  have hE := pairEq_size W 1 (pairWord W 0) (natPair W z) (by decide) (pairWord_bounded _ _) (natPair_bounded W z 1 (by decide))
  have hB : 1≤rowBudget W := by unfold rowBudget; omega
  have hR : (row W k (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W))).size≤rowBudget W := by
    simpa only [Nat.mul_one] using row_size W k 1 _ _ _ (.atom (6*W)) (by decide) (pairWord_bounded _ _)
      (pairWord_bounded _ _) (pairWord_bounded _ _) (Nat.le_refl _)
  have hT : (zeroTail W k (pairWord W 2) (.atom (6*W))).size≤rowBudget W := by
    simpa only [Nat.mul_one] using zeroTail_size W k 1 _ (.atom (6*W)) (by decide) (pairWord_bounded _ _) (Nat.le_refl _)
  have hL := GlobalSumConservation.leafEquation_size _ .bot (.atom (6*W)) _ (rowBudget W) hB hR hB hB hT
  change (leaf W k (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W))).size≤_ at hL
  simp only [template,implies,Formula.size,formulaBudget]
  dsimp only [eqBudget] at *
  simp only [Nat.mul_one] at hE
  omega

def templateProof (W k z : Nat) (hW : 1≤W) (hkz : k≤z) (hz : z<2^W) :=
  tautology _ (8*W) (template_atoms W k z hW) (template_eval W k z hkz hz)
def templateRule (W k z : Nat) (hW : 1≤W) (hkz : k≤z) (hz : z<2^W) := useImp _ _ (templateProof W k z hW hkz hz)
theorem templateRule_symbols (W k z : Nat) (hW : 1≤W) (hkz : k≤z) (hz : z<2^W) :
    (templateRule W k z hW hkz hz).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W k z hW) (template_eval W k z hkz hz) (template_size W k z)
  have hr := useImp_symbols _ _ (templateProof W k z hW hkz hz)
  change (templateProof W k z hW hkz hz).symbols≤_ at hp
  change (templateRule W k z hW hkz hz).symbols≤_ at hr
  have hs := template_size W k z
  simp only [template,implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 12 (by omega)))

theorem inputAtom_subst (W : Nat) (hW : 1≤W) (Z P0 P1 : Pair) (A : Formula) :
    blockSubst W (pairInputs [Z,P0,P1,base A]) (6*W)=A := by
  simp only [Formula.subst,blockSubst,Nat.mul_div_left 6 (show 0<W by omega),Nat.mul_mod_left,pairInputs,inputPair,base]
  rfl

def rule (W k z : Nat) (hW : 1≤W) (hkz : k≤z) (hz : z<2^W) (Z P0 P1 : Pair) (A : Formula)
    (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) :
    Proof [pairEq W Z (natPair W z)] [leaf W k Z P0 P1 A] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,natPair_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,condition_pad W z Z hZ])
    (by simp only [List.map_cons,List.map_nil,leaf,GlobalSumConservation.leafEquation_subst,row_subst,zeroTail_subst,Formula.subst,
          pairWord_blockSubst,inputAtom_subst W hW]
        simp [pairInputs,inputPair,row_pad W k Z P0 P1 A hZ h0 h1,zeroTail_pad W k P0 A h0])
    ((templateRule W k z hW hkz hz).subst (blockSubst W (pairInputs [Z,P0,P1,base A])))
theorem rule_symbols (W k z K : Nat) (hW : 1≤W) (hkz : k≤z) (hz : z<2^W) (Z P0 P1 : Pair) (A : Formula)
    (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) (hK : 1≤K)
    (hbZ : PairBounded Z K) (hb0 : PairBounded P0 K) (hb1 : PairBounded P1 K) (hA : A.size≤K) :
    (rule W k z hW hkz hz Z P0 P1 A hZ h0 h1).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK
    (pairInputs_bounded [Z,P0,P1,base A] K (by
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hbZ
      · exact hb0
      · exact hb1
      · exact SingletonCounterCertificates.base_bounded K hK A hA))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W k z hW hkz hz)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,eqBudget,GlobalSumConservation.leafSize,rowBudget,thresholdBudget,sumThresholdBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.RankCutLowerRow
