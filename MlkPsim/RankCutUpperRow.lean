import MlkPsim.RankCutLowerRow

namespace MlkPsim.LK.RankCutUpperRow
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates BalancedSumCertificates
open RankCutRow OccurrenceTailInvariant OccurrenceTailStepSyntax

def leaf (W k z : Nat) (Z P0 P1 : Pair) (A : Formula) :=
  GlobalSumConservation.leafEquation (row W k Z P0 P1 A) .bot (selected W (k-z) P1 A) .bot

theorem leaf_eval (W k z : Nat) (hzk : z<k) (hz : z<2^W) (Z P0 P1 : Pair) (A : Formula)
    (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) (v : Nat → Bool)
    (hE : (pairEq W Z (natPair W z)).beval v=true) (hLe : (pairLe W P0 Z).beval v=true) : (leaf W k z Z P0 P1 A).beval v=true := by
  have he := (pairEq_eval W Z (natPair W z) v hZ (natPair_width _ _)).mp hE
  rw [natPair_value W z v hz] at he
  have hp := (pairLe_eval W P0 Z v h0 hZ).mp hLe
  have hZero : (BalancedThresholds.pairThreshold W k P0).beval v=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hb := (BalancedThresholds.pairThreshold_eval W k P0 v h0).mp h
    omega
  have hOne := BinaryThresholds.threshold_eval (W+2) k (sumWord W Z P1) v (by rw [sumWord_length]; exact Nat.le_refl _)
  rw [sumWord_value W Z P1 v hZ h1,he] at hOne
  have hTail := BalancedThresholds.pairThreshold_eval W (k-z) P1 v h1
  have hBool : (BinaryThresholds.threshold (W+2) k (sumWord W Z P1)).beval v=(BalancedThresholds.pairThreshold W (k-z) P1).beval v := by
    apply Bool.eq_iff_iff.mpr
    rw [hOne,hTail]
    omega
  apply (GlobalSumConservation.leafEquation_eval _ .bot _ .bot v).mpr
  simp only [row,selected,Formula.beval,hZero,hBool,Bool.and_false,Bool.false_or]

def template (W k z : Nat) := implies2 (pairEq W (pairWord W 0) (natPair W z)) (pairLe W (pairWord W 2) (pairWord W 0))
  (leaf W k z (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W)))
theorem template_eval (W k z : Nat) (hzk : z<k) (hz : z<2^W) (v : Nat → Bool) : (template W k z).beval v=true := by
  have step := leaf_eval W k z hzk hz (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W))
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) v
  cases hE : (pairEq W (pairWord W 0) (natPair W z)).beval v <;> cases hP : (pairLe W (pairWord W 2) (pairWord W 0)).beval v <;>
    cases hL : (leaf W k z (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W))).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]
theorem template_atoms (W k z : Nat) (hW : 1≤W) : (template W k z).AllAtoms (fun i => i<8*W) := by
  have hZ := pairWord_atoms_below W 0 8 (by decide)
  have h0 := pairWord_atoms_below W 2 8 (by decide)
  have h1 := pairWord_atoms_below W 4 8 (by decide)
  have hA : (Formula.atom (6*W)).AllAtoms (fun i => i<8*W) := by change 6*W<8*W; omega
  refine ⟨⟨pairEq_atoms _ W _ _ hZ (natPair_atoms _ W z),pairLe_atoms _ W _ _ h0 hZ⟩,?_⟩
  exact sumEq_atoms _ 1 _ _ _ _ (base_atoms _ _ (row_atoms _ W k _ _ _ _ hZ h0 h1 hA))
    (base_atoms _ .bot True.intro) (base_atoms _ _ (selected_atoms _ W (k-z) _ _ h1 hA)) (base_atoms _ .bot True.intro)

def formulaBudget (W : Nat) := eqBudget W+thresholdBudget W+GlobalSumConservation.leafSize*rowBudget W+4
def proofBudget (W : Nat) := truthBudget (8*W) (formulaBudget W)+20*formulaBudget W
theorem template_size (W k z : Nat) : (template W k z).size≤formulaBudget W := by
  have hE := pairEq_size W 1 (pairWord W 0) (natPair W z) (by decide) (pairWord_bounded _ _) (natPair_bounded W z 1 (by decide))
  have hP := pairLe_size W 1 (pairWord W 2) (pairWord W 0) (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _)
  have hB : 1≤rowBudget W := by unfold rowBudget; omega
  have hR : (row W k (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W))).size≤rowBudget W := by
    simpa only [Nat.mul_one] using row_size W k 1 _ _ _ (.atom (6*W)) (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _) (Nat.le_refl _)
  have hT : (selected W (k-z) (pairWord W 4) (.atom (6*W))).size≤rowBudget W := by
    have h := selected_size W (k-z) 1 (pairWord W 4) (.atom (6*W)) (by decide) (pairWord_bounded _ _) (Nat.le_refl _)
    simp only [Nat.mul_one] at h
    unfold rowBudget
    omega
  have hL := GlobalSumConservation.leafEquation_size _ .bot _ .bot (rowBudget W) hB hR hB hT hB
  change (leaf W k z (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (6*W))).size≤_ at hL
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  dsimp only [eqBudget,thresholdBudget] at *
  simp only [Nat.mul_one] at hE hP
  omega

def templateProof (W k z : Nat) (hW : 1≤W) (hzk : z<k) (hz : z<2^W) :=
  tautology _ (8*W) (template_atoms W k z hW) (template_eval W k z hzk hz)
def templateRule (W k z : Nat) (hW : 1≤W) (hzk : z<k) (hz : z<2^W) := useImp2 _ _ _ (templateProof W k z hW hzk hz)
theorem templateRule_symbols (W k z : Nat) (hW : 1≤W) (hzk : z<k) (hz : z<2^W) :
    (templateRule W k z hW hzk hz).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W k z hW) (template_eval W k z hzk hz) (template_size W k z)
  have hr := useImp2_symbols _ _ _ (templateProof W k z hW hzk hz)
  change (templateProof W k z hW hzk hz).symbols≤_ at hp
  change (templateRule W k z hW hzk hz).symbols≤_ at hr
  have hs := template_size W k z
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 20 (by omega)))

def rule (W k z : Nat) (hW : 1≤W) (hzk : z<k) (hz : z<2^W) (Z P0 P1 : Pair) (A : Formula)
    (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) :
    Proof [pairEq W Z (natPair W z),pairLe W P0 Z] [leaf W k z Z P0 P1 A] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,natPair_subst,pairLe_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,condition_pad W z Z hZ,pairLe_pad W P0 Z h0 hZ])
    (by simp only [List.map_cons,List.map_nil,leaf,GlobalSumConservation.leafEquation_subst,row_subst,selected_subst,Formula.subst,
          pairWord_blockSubst,RankCutLowerRow.inputAtom_subst W hW]
        simp [pairInputs,inputPair,row_pad W k Z P0 P1 A hZ h0 h1,
          OccurrenceTailStepCertificates.selected_pad W (k-z) P1 A h1])
    ((templateRule W k z hW hzk hz).subst (blockSubst W (pairInputs [Z,P0,P1,base A])))
theorem rule_symbols (W k z K : Nat) (hW : 1≤W) (hzk : z<k) (hz : z<2^W) (Z P0 P1 : Pair) (A : Formula)
    (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) (hK : 1≤K)
    (hbZ : PairBounded Z K) (hb0 : PairBounded P0 K) (hb1 : PairBounded P1 K) (hA : A.size≤K) :
    (rule W k z hW hzk hz Z P0 P1 A hZ h0 h1).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK (pairInputs_bounded [Z,P0,P1,base A] K (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hbZ
    · exact hb0
    · exact hb1
    · exact SingletonCounterCertificates.base_bounded K hK A hA))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W k z hW hzk hz)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,eqBudget,GlobalSumConservation.leafSize,rowBudget,thresholdBudget,sumThresholdBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.RankCutUpperRow
