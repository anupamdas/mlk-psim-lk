import MlkPsim.RankCutCountingBounds

namespace MlkPsim.LK.RankCutProjectionRow
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates OccurrenceTailInvariant
open RankCutRow
open RankCutLowerNumeric (fixedEq_pad)

def equivalence (A B : Formula) : Formula := .conj (BalancedCountingCertificates.implies A B) (BalancedCountingCertificates.implies B A)
theorem equivalence_eval (A B : Formula) (v : Nat → Bool) : (equivalence A B).beval v=true ↔ A.beval v=B.beval v := by
  cases hA : A.beval v <;> cases hB : B.beval v <;> simp [equivalence,BalancedCountingCertificates.implies,Formula.beval,hA,hB]
def evidence (W : Nat) (Z P0 Pnext Q : Pair) (A : Formula) : Formula :=
  .conj (sumEq W Pnext Q P0 (base (.neg A))) (.conj (pairLe W Pnext Z) (pairEq W Q zeroPair))
def formula (W k : Nat) (Z P0 P1 : Pair) (A : Formula) := equivalence (row W k Z P0 P1 A) A

theorem step_eval (W k : Nat) (hk : k<2^W) (Z P0 P1 Pnext Q : Pair) (A : Formula)
    (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) (hn : PairWidth Pnext W) (hQ : PairWidth Q W)
    (hW : 1≤W) (v : Nat → Bool) (hE : (pairEq W Z (natPair W k)).beval v=true)
    (hEv : (evidence W Z P0 Pnext Q A).beval v=true) : (formula W k Z P0 P1 A).beval v=true := by
  have hZval := (pairEq_eval W Z (natPair W k) v hZ (natPair_width _ _)).mp hE
  rw [natPair_value W k v hk] at hZval
  have he := Bool.and_eq_true_iff.mp hEv
  have he' := Bool.and_eq_true_iff.mp he.2
  have hUpdate := (sumEq_eval W Pnext Q P0 (base (.neg A)) v hn hQ h0 (SingletonCounterCertificates.base_width W hW _)).mp he.1
  have hLe := (pairLe_eval W Pnext Z v hn hZ).mp he'.1
  have hZero := (pairEq_eval W Q zeroPair v hQ (zeroPair_width _)).mp he'.2
  rw [zeroPair_value] at hZero
  rw [OccurrenceTailStepSyntax.base_value] at hUpdate
  apply (equivalence_eval _ _ v).mpr
  cases hA : A.beval v
  · have hP : pairValue v P0<k := by simp only [Formula.beval,hA,Bool.not_false,BinaryAdder.bit,ite_true] at hUpdate; omega
    have hThreshold : (BalancedThresholds.pairThreshold W k P0).beval v=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have ht := (BalancedThresholds.pairThreshold_eval W k P0 v h0).mp h
      omega
    simp only [row,Formula.beval,hA,hThreshold,Bool.and_false,Bool.false_and,Bool.or_false]
  · have hThreshold : (BinaryThresholds.threshold (W+2) k (sumWord W Z P1)).beval v=true := by
      apply (BinaryThresholds.threshold_eval (W+2) k (sumWord W Z P1) v (by rw [sumWord_length]; exact Nat.le_refl _)).mpr
      rw [sumWord_value W Z P1 v hZ h1,hZval]
      omega
    simp only [row,Formula.beval,hA,hThreshold,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_or]

def template (W k : Nat) := implies2 (pairEq W (pairWord W 0) (natPair W k))
  (evidence W (pairWord W 0) (pairWord W 2) (pairWord W 6) (pairWord W 8) (.atom (10*W)))
  (formula W k (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (10*W)))
theorem template_eval (W k : Nat) (hW : 1≤W) (hk : k<2^W) (v : Nat → Bool) : (template W k).beval v=true := by
  have h := step_eval W k hk (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 8) (.atom (10*W))
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) hW v
  cases hE : (pairEq W (pairWord W 0) (natPair W k)).beval v <;>
    cases hEv : (evidence W (pairWord W 0) (pairWord W 2) (pairWord W 6) (pairWord W 8) (.atom (10*W))).beval v <;>
    cases hF : (formula W k (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (10*W))).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem template_atoms (W k : Nat) (hW : 1≤W) : (template W k).AllAtoms (fun i => i<12*W) := by
  have hp (j : Nat) (hj : j+2≤12) := pairWord_atoms_below W j 12 hj
  have hA : (Formula.atom (10*W)).AllAtoms (fun i => i<12*W) := by change 10*W<12*W; omega
  have hRow := row_atoms _ W k _ _ _ _ (hp 0 (by decide)) (hp 2 (by decide)) (hp 4 (by decide)) hA
  exact ⟨⟨pairEq_atoms _ W _ _ (hp 0 (by decide)) (natPair_atoms _ _ _),
    ⟨sumEq_atoms _ W _ _ _ _ (hp 6 (by decide)) (hp 8 (by decide)) (hp 2 (by decide))
      (OccurrenceTailStepSyntax.base_atoms _ _ hA),
      ⟨pairLe_atoms _ W _ _ (hp 6 (by decide)) (hp 0 (by decide)),pairEq_atoms _ W _ _ (hp 8 (by decide)) (zeroPair_atoms _)⟩⟩⟩,
    ⟨⟨hRow,hA⟩,⟨hA,hRow⟩⟩⟩

def formulaBudget (W : Nat) := 2*eqBudget W+2*sumBudget W+thresholdBudget W+2*rowBudget W+20
def proofBudget (W : Nat) := truthBudget (12*W) (formulaBudget W)+20*formulaBudget W
theorem template_size (W k : Nat) : (template W k).size≤formulaBudget W := by
  have hEq := RankCutLowerNumericCertificates.constantEq_size W 0 k
  have grow {p : Pair} (h : PairBounded p 1) : PairBounded p 2 :=
    ⟨fun A hA => Nat.le_trans (h.1 A hA) (by decide),fun A hA => Nat.le_trans (h.2 A hA) (by decide)⟩
  have hUpdate := sumEq_size W 2 (pairWord W 6) (pairWord W 8) (pairWord W 2) (base (.neg (.atom (10*W)))) (by decide)
    (grow (pairWord_bounded _ _)) (grow (pairWord_bounded _ _)) (grow (pairWord_bounded _ _))
    (SingletonCounterCertificates.base_bounded 2 (by decide) _ (Nat.le_refl _))
  have hLe := pairLe_size W 1 (pairWord W 6) (pairWord W 0) (by decide) (pairWord_bounded _ _) (pairWord_bounded _ _)
  have hZero := RankCutLowerNumericCertificates.zeroEq_size W 8
  have hRow := row_size W k 1 (pairWord W 0) (pairWord W 2) (pairWord W 4) (.atom (10*W)) (by decide)
    (pairWord_bounded _ _) (pairWord_bounded _ _) (pairWord_bounded _ _) (Nat.le_refl _)
  have he : (10*(W+2)+1)*(26^(2*W+3)*2)=2*sumBudget W := by dsimp only [sumBudget]; ac_rfl
  rw [he] at hUpdate
  simp only [Nat.mul_one] at hLe
  change (pairLe W (pairWord W 6) (pairWord W 0)).size≤thresholdBudget W at hLe
  simp only [Nat.mul_one] at hRow
  simp only [template,implies2,BalancedCountingCertificates.implies,evidence,formula,equivalence,Formula.size,formulaBudget]
  omega

def templateProof (W k : Nat) (hW : 1≤W) (hk : k<2^W) := tautology _ (12*W) (template_atoms W k hW) (template_eval W k hW hk)
def templateRule (W k : Nat) (hW : 1≤W) (hk : k<2^W) := useImp2 _ _ _ (templateProof W k hW hk)
theorem templateRule_symbols (W k : Nat) (hW : 1≤W) (hk : k<2^W) : (templateRule W k hW hk).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W k hW) (template_eval W k hW hk) (template_size W k)
  have hr := useImp2_symbols _ _ _ (templateProof W k hW hk)
  change (templateProof W k hW hk).symbols≤_ at hp
  change (templateRule W k hW hk).symbols≤_ at hr
  have hs := template_size W k
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 20 (by omega)))

theorem evidence_subst (σ : Nat → Formula) (W : Nat) (Z P0 Pnext Q : Pair) (A : Formula) :
    (evidence W Z P0 Pnext Q A).subst σ=evidence W (substPair σ Z) (substPair σ P0) (substPair σ Pnext) (substPair σ Q) (A.subst σ) := by
  simp only [evidence,Formula.subst,sumEq_subst,OccurrenceTailStepSyntax.base_subst,pairLe_subst,pairEq_subst,zeroPair_subst]
theorem evidence_pad (W : Nat) (Z P0 Pnext Q : Pair) (A : Formula) (hZ : PairWidth Z W) (h0 : PairWidth P0 W)
    (hn : PairWidth Pnext W) (hQ : PairWidth Q W) :
    evidence W (pad W Z.1,pad W Z.2) (pad W P0.1,pad W P0.2) (pad W Pnext.1,pad W Pnext.2) (pad W Q.1,pad W Q.2) A=evidence W Z P0 Pnext Q A := by
  simp only [evidence,pairLe_pad W Pnext Z hn hZ,fixedEq_pad W Q zeroPair hQ]
  simp only [sumEq,sumWord,add_pad W W W Pnext.1 Pnext.2 hn.1 hn.2,
    add_pad W W W Q.1 Q.2 hQ.1 hQ.2,add_pad W W W P0.1 P0.2 h0.1 h0.2]

theorem formula_subst (σ : Nat → Formula) (W k : Nat) (Z P0 P1 : Pair) (A : Formula) :
    (formula W k Z P0 P1 A).subst σ=formula W k (substPair σ Z) (substPair σ P0) (substPair σ P1) (A.subst σ) := by
  simp only [formula,equivalence,BalancedCountingCertificates.implies,Formula.subst,row_subst]
theorem formula_pad (W k : Nat) (Z P0 P1 : Pair) (A : Formula) (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) :
    formula W k (pad W Z.1,pad W Z.2) (pad W P0.1,pad W P0.2) (pad W P1.1,pad W P1.2) A=formula W k Z P0 P1 A := by
  simp only [formula,row_pad W k Z P0 P1 A hZ h0 h1]

def rule (W k : Nat) (hW : 1≤W) (hk : k<2^W) (Z P0 P1 Pnext Q : Pair) (A : Formula)
    (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) (hn : PairWidth Pnext W) (hQ : PairWidth Q W) :
    Proof [pairEq W Z (natPair W k),evidence W Z P0 Pnext Q A] [formula W k Z P0 P1 A] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,pairEq_subst,natPair_subst,evidence_subst,pairWord_blockSubst,Formula.subst,RankCutExhaustion.inputAtom_subst W hW]
        simp [pairInputs,inputPair,fixedEq_pad W Z (natPair W k) hZ,evidence_pad W Z P0 Pnext Q A hZ h0 hn hQ])
    (by simp only [List.map_cons,List.map_nil,formula_subst,pairWord_blockSubst,Formula.subst,RankCutExhaustion.inputAtom_subst W hW]
        simp [pairInputs,inputPair,formula_pad W k Z P0 P1 A hZ h0 h1])
    ((templateRule W k hW hk).subst (blockSubst W (pairInputs [Z,P0,P1,Pnext,Q,base A])))

theorem rule_symbols (W k K : Nat) (hW : 1≤W) (hk : k<2^W) (Z P0 P1 Pnext Q : Pair) (A : Formula)
    (hZ : PairWidth Z W) (h0 : PairWidth P0 W) (h1 : PairWidth P1 W) (hn : PairWidth Pnext W) (hQ : PairWidth Q W) (hK : 1≤K)
    (hbZ : PairBounded Z K) (hb0 : PairBounded P0 K) (hb1 : PairBounded P1 K) (hbn : PairBounded Pnext K) (hbQ : PairBounded Q K) (hA : A.size≤K) :
    (rule W k hW hk Z P0 P1 Pnext Q A hZ h0 h1 hn hQ).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK (pairInputs_bounded [Z,P0,P1,Pnext,Q,base A] K (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbZ
    · exact hb0
    · exact hb1
    · exact hbn
    · exact hbQ
    · exact SingletonCounterCertificates.base_bounded K hK A hA))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W k hW hk)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    dsimp only [proofBudget,formulaBudget,eqBudget,sumBudget,thresholdBudget,rowBudget,sumThresholdBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩
end MlkPsim.LK.RankCutProjectionRow

