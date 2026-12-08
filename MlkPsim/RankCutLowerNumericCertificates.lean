import MlkPsim.RankCutLowerNumeric

namespace MlkPsim.LK.RankCutLowerNumericCertificates
open CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates OccurrenceTailInvariant
open RankCutLowerNumeric

def template (W k n z : Nat) := stepFormula W k n z (pairWord W 0) (pairWord W 2) (pairWord W 4)
  (pairWord W 6) (pairWord W 8) (pairWord W 10) (pairWord W 12)
theorem template_eval (W k n z : Nat) (hkz : k≤z) (hn : n<2^W) (hz : z<2^W) (v : Nat → Bool) : (template W k n z).beval v=true :=
  stepFormula_eval W k n z hkz hn hz _ _ _ _ _ _ _ (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _)
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) v

theorem template_atoms (W k n z : Nat) : (template W k n z).AllAtoms (fun i => i<14*W) := by
  have hp (j : Nat) (hj : j+2≤14) := pairWord_atoms_below W j 14 hj
  have hE := pairEq_atoms _ W (pairWord W 0) (natPair W z) (hp 0 (by decide)) (natPair_atoms _ _ _)
  have hG := sumEq_atoms _ W (pairWord W 6) (pairWord W 8) (pairWord W 2) (pairWord W 4)
    (hp 6 (by decide)) (hp 8 (by decide)) (hp 2 (by decide)) (hp 4 (by decide))
  have hI := invariant_atoms _ W k (pairWord W 0) (pairWord W 4) (hp 0 (by decide)) (hp 4 (by decide))
  have hP := sumEq_atoms _ W (pairWord W 2) (pairWord W 0) (pairWord W 10) (pairWord W 12)
    (hp 2 (by decide)) (hp 0 (by decide)) (hp 10 (by decide)) (hp 12 (by decide))
  have hPos := pairEq_atoms _ W (pairWord W 10) (natPair W n) (hp 10 (by decide)) (natPair_atoms _ _ _)
  have hNeg := pairEq_atoms _ W (pairWord W 12) zeroPair (hp 12 (by decide)) (zeroPair_atoms _)
  have hZero := pairEq_atoms _ W (pairWord W 8) zeroPair (hp 8 (by decide)) (zeroPair_atoms _)
  have hTarget := pairEq_atoms _ W (pairWord W 6) (natPair W (n-k)) (hp 6 (by decide)) (natPair_atoms _ _ _)
  exact ⟨⟨hE,⟨⟨hG,hI⟩,⟨hP,⟨hPos,⟨hNeg,hZero⟩⟩⟩⟩⟩,hTarget⟩

def formulaBudget (W : Nat) := 5*eqBudget W+2*sumBudget W+invariantBudget W+16
def proofBudget (W : Nat) := truthBudget (14*W) (formulaBudget W)+40*formulaBudget W
theorem constantEq_size (W j x : Nat) : (pairEq W (pairWord W j) (natPair W x)).size≤eqBudget W := by
  simpa only [eqBudget,Nat.mul_one] using pairEq_size W 1 _ _ (by decide) (pairWord_bounded W j) (natPair_bounded W x 1 (by decide))
theorem zeroEq_size (W j : Nat) : (pairEq W (pairWord W j) zeroPair).size≤eqBudget W := by
  simpa only [eqBudget,Nat.mul_one] using pairEq_size W 1 _ _ (by decide) (pairWord_bounded W j) (zeroPair_bounded 1)
theorem template_size (W k n z : Nat) : (template W k n z).size≤formulaBudget W := by
  have hE := constantEq_size W 0 z
  have hG := sumEq_template_size W 6 8 2 4
  have hI := invariant_size W k 1 (pairWord W 0) (pairWord W 4) (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _)
  have hP := sumEq_template_size W 2 0 10 12
  have hPos := constantEq_size W 10 n
  have hNeg := zeroEq_size W 12
  have hZero := zeroEq_size W 8
  have hTarget := constantEq_size W 6 (n-k)
  simp only [template,stepFormula,countAndTail,complementAndConstants,implies3,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  simp only [Nat.mul_one] at hI
  omega

def templateProof (W k n z : Nat) (hkz : k≤z) (hn : n<2^W) (hz : z<2^W) :=
  tautology _ (14*W) (template_atoms W k n z) (template_eval W k n z hkz hn hz)
def templateRule (W k n z : Nat) (hkz : k≤z) (hn : n<2^W) (hz : z<2^W) := useImp3 _ _ _ _ (templateProof W k n z hkz hn hz)
theorem templateRule_symbols (W k n z : Nat) (hkz : k≤z) (hn : n<2^W) (hz : z<2^W) :
    (templateRule W k n z hkz hn hz).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W k n z) (template_eval W k n z hkz hn hz) (template_size W k n z)
  have hr := useImp3_symbols _ _ _ _ (templateProof W k n z hkz hn hz)
  change (templateProof W k n z hkz hn hz).symbols≤_ at hp
  change (templateRule W k n z hkz hn hz).symbols≤_ at hr
  have hs := template_size W k n z
  simp only [template,stepFormula,implies3,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 40 (by omega)))

def rule (W k n z : Nat) (hkz : k≤z) (hn : n<2^W) (hz : z<2^W) (Z O T R Q P N : Pair)
    (hZ : PairWidth Z W) (hO : PairWidth O W) (hT : PairWidth T W) (hR : PairWidth R W)
    (hQ : PairWidth Q W) (hP : PairWidth P W) (hN : PairWidth N W) :
    Proof [pairEq W Z (natPair W z),countAndTail W k Z O T R Q,complementAndConstants W n Z O Q P N]
      [pairEq W R (natPair W (n-k))] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,natPair_subst,countAndTail_subst,complementAndConstants_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,fixedEq_pad W Z (natPair W z) hZ,countAndTail_pad W k Z O T R Q hZ hO hT hR hQ,
          complementAndConstants_pad W n Z O Q P N hZ hO hQ hP hN])
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,natPair_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,fixedEq_pad W R (natPair W (n-k)) hR])
    ((templateRule W k n z hkz hn hz).subst (blockSubst W (pairInputs [Z,O,T,R,Q,P,N])))
theorem rule_symbols (W k n z K : Nat) (hkz : k≤z) (hn : n<2^W) (hz : z<2^W) (Z O T R Q P N : Pair)
    (hZ : PairWidth Z W) (hO : PairWidth O W) (hT : PairWidth T W) (hR : PairWidth R W)
    (hQ : PairWidth Q W) (hP : PairWidth P W) (hN : PairWidth N W) (hK : 1≤K)
    (hbZ : PairBounded Z K) (hbO : PairBounded O K) (hbT : PairBounded T K) (hbR : PairBounded R K)
    (hbQ : PairBounded Q K) (hbP : PairBounded P K) (hbN : PairBounded N K) :
    (rule W k n z hkz hn hz Z O T R Q P N hZ hO hT hR hQ hP hN).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK
    (pairInputs_bounded [Z,O,T,R,Q,P,N] K (by
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbZ
      · exact hbO
      · exact hbT
      · exact hbR
      · exact hbQ
      · exact hbP
      · exact hbN))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W k n z hkz hn hz)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,eqBudget,sumBudget,invariantBudget,thresholdBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.RankCutLowerNumericCertificates
