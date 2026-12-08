import MlkPsim.RankCutUpperNumericCertificates

namespace MlkPsim.LK.RankIntervalNumeric
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates OccurrenceTailInvariant
open RankCutLowerNumeric (fixedEq_pad)
open RankCutLowerNumericCertificates (constantEq_size zeroEq_size)

def counts (W n a b : Nat) (B A Q : Pair) : Formula :=
  .conj (pairEq W A (natPair W (n-a))) (.conj (pairEq W B (natPair W (n-b))) (pairEq W Q zeroPair))
def stepFormula (W n a b : Nat) (I B A Q : Pair) :=
  implies2 (sumEq W I B A Q) (counts W n a b B A Q) (pairEq W I (natPair W (b-a)))

theorem step_eval (W n a b : Nat) (hab : a≤b) (hb : b≤n) (hn : n<2^W)
    (I B A Q : Pair) (hI : PairWidth I W) (hB : PairWidth B W) (hA : PairWidth A W) (hQ : PairWidth Q W)
    (v : Nat → Bool) (hs : (sumEq W I B A Q).beval v=true) (hc : (counts W n a b B A Q).beval v=true) :
    (pairEq W I (natPair W (b-a))).beval v=true := by
  have he := (sumEq_eval W I B A Q v hI hB hA hQ).mp hs
  have hcs := Bool.and_eq_true_iff.mp hc
  have hcz := Bool.and_eq_true_iff.mp hcs.2
  have ha := (pairEq_eval W A (natPair W (n-a)) v hA (natPair_width _ _)).mp hcs.1
  have hb' := (pairEq_eval W B (natPair W (n-b)) v hB (natPair_width _ _)).mp hcz.1
  have hq := (pairEq_eval W Q zeroPair v hQ (zeroPair_width _)).mp hcz.2
  rw [natPair_value W (n-a) v (by omega)] at ha
  rw [natPair_value W (n-b) v (by omega)] at hb'
  rw [zeroPair_value] at hq
  apply (pairEq_eval W I (natPair W (b-a)) v hI (natPair_width _ _)).mpr
  rw [natPair_value W (b-a) v (by omega)]
  omega

theorem stepFormula_eval (W n a b : Nat) (hab : a≤b) (hb : b≤n) (hn : n<2^W)
    (I B A Q : Pair) (hI : PairWidth I W) (hB : PairWidth B W) (hA : PairWidth A W) (hQ : PairWidth Q W)
    (v : Nat → Bool) : (stepFormula W n a b I B A Q).beval v=true := by
  have step := step_eval W n a b hab hb hn I B A Q hI hB hA hQ v
  cases hs : (sumEq W I B A Q).beval v <;> cases hc : (counts W n a b B A Q).beval v <;>
    cases ht : (pairEq W I (natPair W (b-a))).beval v <;>
      simp_all [stepFormula,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem counts_subst (σ : Nat → Formula) (W n a b : Nat) (B A Q : Pair) :
    (counts W n a b B A Q).subst σ=counts W n a b (substPair σ B) (substPair σ A) (substPair σ Q) := by
  simp only [counts,Formula.subst,pairEq_subst,natPair_subst,zeroPair_subst]
theorem counts_pad (W n a b : Nat) (B A Q : Pair) (hB : PairWidth B W) (hA : PairWidth A W) (hQ : PairWidth Q W) :
    counts W n a b (pad W B.1,pad W B.2) (pad W A.1,pad W A.2) (pad W Q.1,pad W Q.2)=counts W n a b B A Q := by
  simp only [counts,fixedEq_pad W A (natPair W (n-a)) hA,fixedEq_pad W B (natPair W (n-b)) hB,fixedEq_pad W Q zeroPair hQ]

def template (W n a b : Nat) := stepFormula W n a b (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6)
theorem template_eval (W n a b : Nat) (hab : a≤b) (hb : b≤n) (hn : n<2^W) (v : Nat → Bool) :
    (template W n a b).beval v=true :=
  stepFormula_eval W n a b hab hb hn _ _ _ _ (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) v

theorem template_atoms (W n a b : Nat) : (template W n a b).AllAtoms (fun i => i<8*W) := by
  have hp (j : Nat) (hj : j+2≤8) := pairWord_atoms_below W j 8 hj
  have hI := hp 0 (by decide)
  have hB := hp 2 (by decide)
  have hA := hp 4 (by decide)
  have hQ := hp 6 (by decide)
  exact ⟨⟨sumEq_atoms _ W _ _ _ _ hI hB hA hQ,
    ⟨pairEq_atoms _ W _ _ hA (natPair_atoms _ _ _),⟨pairEq_atoms _ W _ _ hB (natPair_atoms _ _ _),
      pairEq_atoms _ W _ _ hQ (zeroPair_atoms _)⟩⟩⟩,pairEq_atoms _ W _ _ hI (natPair_atoms _ _ _)⟩

def formulaBudget (W : Nat) := sumBudget W+4*eqBudget W+20
def proofBudget (W : Nat) := truthBudget (8*W) (formulaBudget W)+20*formulaBudget W

theorem template_size (W n a b : Nat) : (template W n a b).size≤formulaBudget W := by
  have hs := sumEq_template_size W 0 2 4 6
  have ha := constantEq_size W 4 (n-a)
  have hb := constantEq_size W 2 (n-b)
  have hq := zeroEq_size W 6
  have hi := constantEq_size W 0 (b-a)
  simp only [template,stepFormula,counts,implies2,BalancedCountingCertificates.implies,Formula.size,formulaBudget]
  omega

def templateProof (W n a b : Nat) (hab : a≤b) (hb : b≤n) (hn : n<2^W) :=
  tautology _ (8*W) (template_atoms W n a b) (template_eval W n a b hab hb hn)
def templateRule (W n a b : Nat) (hab : a≤b) (hb : b≤n) (hn : n<2^W) := useImp2 _ _ _ (templateProof W n a b hab hb hn)

theorem templateRule_symbols (W n a b : Nat) (hab : a≤b) (hb : b≤n) (hn : n<2^W) :
    (templateRule W n a b hab hb hn).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W n a b) (template_eval W n a b hab hb hn) (template_size W n a b)
  have hr := useImp2_symbols _ _ _ (templateProof W n a b hab hb hn)
  change (templateProof W n a b hab hb hn).symbols≤_ at hp
  change (templateRule W n a b hab hb hn).symbols≤_ at hr
  have hs := template_size W n a b
  simp only [template,stepFormula,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 20 (by omega)))

def rule (W n a b : Nat) (hab : a≤b) (hb : b≤n) (hn : n<2^W)
    (I B A Q : Pair) (hI : PairWidth I W) (hB : PairWidth B W) (hA : PairWidth A W) (hQ : PairWidth Q W) :
    Proof [sumEq W I B A Q,counts W n a b B A Q] [pairEq W I (natPair W (b-a))] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,sumEq_subst,counts_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,sumEq_pad W I B A Q hI hB hA hQ,counts_pad W n a b B A Q hB hA hQ])
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,natPair_subst,pairWord_blockSubst]
        simp [pairInputs,inputPair,fixedEq_pad W I (natPair W (b-a)) hI])
    ((templateRule W n a b hab hb hn).subst (blockSubst W (pairInputs [I,B,A,Q])))

theorem rule_symbols (W n a b K : Nat) (hab : a≤b) (hb : b≤n) (hn : n<2^W)
    (I B A Q : Pair) (hI : PairWidth I W) (hB : PairWidth B W) (hA : PairWidth A W) (hQ : PairWidth Q W)
    (hK : 1≤K) (hbI : PairBounded I K) (hbB : PairBounded B K) (hbA : PairBounded A K) (hbQ : PairBounded Q K) :
    (rule W n a b hab hb hn I B A Q hI hB hA hQ).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK
    (pairInputs_bounded [I,B,A,Q] K (by
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hbI
      · exact hbB
      · exact hbA
      · exact hbQ))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W n a b hab hb hn)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,eqBudget,sumBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.RankIntervalNumeric
