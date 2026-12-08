import MlkPsim.RankCutUpperCaseBounds
import MlkPsim.SummaryConjunctionCertificates

namespace MlkPsim.LK.RankCutExhaustion
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates OccurrenceTailInvariant
open RankCutLowerNumeric (complementAndConstants complementAndConstants_subst complementAndConstants_pad fixedEq_pad)
open HistogramAllSubsetsCertificates (conjunction conjunction_eval)

def casesFormula (W n : Nat) (Z : Pair) (A : Formula) :=
  conjunction (fun z => BalancedCountingCertificates.implies (pairEq W Z (natPair W z)) A) (List.range (n+1))

theorem casesFormula_eval (W n : Nat) (hn : n<2^W) (Z : Pair) (A : Formula) (hZ : PairWidth Z W) (v : Nat → Bool)
    (hBound : pairValue v Z≤n) (hS : (casesFormula W n Z A).beval v=true) : A.beval v=true := by
  have hall := (conjunction_eval _ _ v).mp hS
  have he : (pairEq W Z (natPair W (pairValue v Z))).beval v=true := by
    apply (pairEq_eval W _ _ v hZ (natPair_width _ _)).mpr
    rw [natPair_value W (pairValue v Z) v (by omega)]
  have h := hall (pairValue v Z) (List.mem_range.mpr (by omega))
  simpa only [BalancedCountingCertificates.implies,Formula.beval,he,Bool.not_true,Bool.false_or] using h

theorem step_eval (W n : Nat) (hn : n<2^W) (Z O Q P N : Pair) (A : Formula)
    (hZ : PairWidth Z W) (hO : PairWidth O W) (_hQ : PairWidth Q W) (hP : PairWidth P W) (hN : PairWidth N W) (v : Nat → Bool)
    (hC : (complementAndConstants W n Z O Q P N).beval v=true) (hS : (casesFormula W n Z A).beval v=true) : A.beval v=true := by
  have hc := Bool.and_eq_true_iff.mp hC
  have hcs := Bool.and_eq_true_iff.mp hc.2
  have hcz := Bool.and_eq_true_iff.mp hcs.2
  have hComp := (sumEq_eval W O Z P N v hO hZ hP hN).mp hc.1
  have hPos := (pairEq_eval W P (natPair W n) v hP (natPair_width _ _)).mp hcs.1
  have hNeg := (pairEq_eval W N zeroPair v hN (zeroPair_width _)).mp hcz.1
  rw [natPair_value W n v hn] at hPos
  rw [zeroPair_value] at hNeg
  exact casesFormula_eval W n hn Z A hZ v (by omega) hS

def template (W n : Nat) := implies2
  (complementAndConstants W n (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 8))
  (casesFormula W n (pairWord W 0) (.atom (10*W))) (.atom (10*W))
theorem template_eval (W n : Nat) (hn : n<2^W) (v : Nat → Bool) : (template W n).beval v=true := by
  have h := step_eval W n hn (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 8) (.atom (10*W))
    (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) (pairWord_width _ _) v
  cases hC : (complementAndConstants W n (pairWord W 0) (pairWord W 2) (pairWord W 4) (pairWord W 6) (pairWord W 8)).beval v <;>
    cases hS : (casesFormula W n (pairWord W 0) (.atom (10*W))).beval v <;> cases hA : (Formula.atom (10*W)).beval v <;>
      simp_all [template,implies2,BalancedCountingCertificates.implies,Formula.beval]

theorem casesFormula_atoms (W n : Nat) (H : Nat → Prop) (Z : Pair) (A : Formula) (hZ : PairAtoms H Z) (hA : A.AllAtoms H) :
    (casesFormula W n Z A).AllAtoms H := by
  apply SummaryConjunctionCertificates.conjunction_atoms
  intro z _
  exact ⟨pairEq_atoms _ W Z (natPair W z) hZ (natPair_atoms _ _ _),hA⟩
theorem template_atoms (W n : Nat) (hW : 1≤W) : (template W n).AllAtoms (fun i => i<12*W) := by
  have hp (j : Nat) (hj : j+2≤12) := pairWord_atoms_below W j 12 hj
  have hA : (Formula.atom (10*W)).AllAtoms (fun i => i<12*W) := by change 10*W<12*W; omega
  exact ⟨⟨⟨sumEq_atoms _ W _ _ _ _ (hp 2 (by decide)) (hp 0 (by decide)) (hp 6 (by decide)) (hp 8 (by decide)),
    ⟨pairEq_atoms _ W _ _ (hp 6 (by decide)) (natPair_atoms _ _ _),
      ⟨pairEq_atoms _ W _ _ (hp 8 (by decide)) (zeroPair_atoms _),pairEq_atoms _ W _ _ (hp 4 (by decide)) (zeroPair_atoms _)⟩⟩⟩,
    casesFormula_atoms W n _ _ _ (hp 0 (by decide)) hA⟩,hA⟩

def formulaBudget (W n : Nat) := (n+2)*(eqBudget W+4)+sumBudget W+3*eqBudget W+20
def proofBudget (W n : Nat) := truthBudget (12*W) (formulaBudget W n)+20*formulaBudget W n

theorem template_size (W n : Nat) : (template W n).size≤formulaBudget W n := by
  have hComp := sumEq_template_size W 2 0 6 8
  have hPos := RankCutLowerNumericCertificates.constantEq_size W 6 n
  have hNeg := RankCutLowerNumericCertificates.zeroEq_size W 8
  have hZero := RankCutLowerNumericCertificates.zeroEq_size W 4
  have hCases := SummaryConjunctionCertificates.conjunction_size
    (fun z => BalancedCountingCertificates.implies (pairEq W (pairWord W 0) (natPair W z)) (.atom (10*W))) (List.range (n+1)) (eqBudget W+3) (by
      intro z _
      have h := RankCutLowerNumericCertificates.constantEq_size W 0 z
      change (pairEq W (pairWord W 0) (natPair W z)).size+1+1+1≤_
      omega)
  simp only [List.length_range,show n+1+1=n+2 by omega] at hCases
  change (casesFormula W n (pairWord W 0) (.atom (10*W))).size≤(n+2)*(eqBudget W+4) at hCases
  simp only [template,implies2,BalancedCountingCertificates.implies,complementAndConstants,Formula.size,formulaBudget]
  omega

def templateProof (W n : Nat) (hW : 1≤W) (hn : n<2^W) :=
  tautology _ (12*W) (template_atoms W n hW) (template_eval W n hn)
def templateRule (W n : Nat) (hW : 1≤W) (hn : n<2^W) := useImp2 _ _ _ (templateProof W n hW hn)
theorem templateRule_symbols (W n : Nat) (hW : 1≤W) (hn : n<2^W) :
    (templateRule W n hW hn).symbols≤proofBudget W n := by
  have hp := tautology_symbols _ _ _ (template_atoms W n hW) (template_eval W n hn) (template_size W n)
  have hr := useImp2_symbols _ _ _ (templateProof W n hW hn)
  change (templateProof W n hW hn).symbols≤_ at hp
  change (templateRule W n hW hn).symbols≤_ at hr
  simp only [Formula.size] at hr
  have hs := template_size W n
  simp only [template,implies2,BalancedCountingCertificates.implies,Formula.size] at hs
  exact Nat.le_trans hr (Nat.add_le_add hp (Nat.mul_le_mul_left 20 (by omega)))

theorem casesFormula_subst (σ : Nat → Formula) (W n : Nat) (Z : Pair) (A : Formula) :
    (casesFormula W n Z A).subst σ=casesFormula W n (substPair σ Z) (A.subst σ) := by
  simp only [casesFormula,SummaryConjunctionCertificates.conjunction_subst,BalancedCountingCertificates.implies,Formula.subst,pairEq_subst,natPair_subst]
theorem casesFormula_pad (W n : Nat) (Z : Pair) (A : Formula) (hZ : PairWidth Z W) :
    casesFormula W n (pad W Z.1,pad W Z.2) A=casesFormula W n Z A := by
  simp only [casesFormula,fixedEq_pad W Z _ hZ]
theorem inputAtom_subst (W : Nat) (hW : 1≤W) (Z O Q P N : Pair) (A : Formula) :
    blockSubst W (pairInputs [Z,O,Q,P,N,base A]) (10*W)=A := by
  simp only [blockSubst,Nat.mul_div_left 10 (show 0<W by omega),Nat.mul_mod_left,pairInputs,inputPair,base]
  rfl

def rule (W n : Nat) (hW : 1≤W) (hn : n<2^W) (Z O Q P N : Pair) (A : Formula)
    (hZ : PairWidth Z W) (hO : PairWidth O W) (hQ : PairWidth Q W) (hP : PairWidth P W) (hN : PairWidth N W) :
    Proof [complementAndConstants W n Z O Q P N,casesFormula W n Z A] [A] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,complementAndConstants_subst,casesFormula_subst,pairWord_blockSubst,Formula.subst,inputAtom_subst W hW]
        simp [pairInputs,inputPair,complementAndConstants_pad W n Z O Q P N hZ hO hQ hP hN,casesFormula_pad W n Z A hZ])
    (by simp only [List.map_cons,List.map_nil,Formula.subst,inputAtom_subst W hW])
    ((templateRule W n hW hn).subst (blockSubst W (pairInputs [Z,O,Q,P,N,base A])))
theorem rule_symbols (W n K : Nat) (hW : 1≤W) (hn : n<2^W) (Z O Q P N : Pair) (A : Formula)
    (hZ : PairWidth Z W) (hO : PairWidth O W) (hQ : PairWidth Q W) (hP : PairWidth P W) (hN : PairWidth N W) (hK : 1≤K)
    (hbZ : PairBounded Z K) (hbO : PairBounded O K) (hbQ : PairBounded Q K) (hbP : PairBounded P K) (hbN : PairBounded N K) (hA : A.size≤K) :
    (rule W n hW hn Z O Q P N A hZ hO hQ hP hN).symbols≤K*proofBudget W n := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K _ hK (pairInputs_bounded [Z,O,Q,P,N,base A] K (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbZ
    · exact hbO
    · exact hbQ
    · exact hbP
    · exact hbN
    · exact SingletonCounterCertificates.base_bounded K hK A hA))) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W n hW hn)

theorem proofBudget_mono (W n m : Nat) (h : n≤m) : proofBudget W n≤proofBudget W m := by
  have ha := Nat.mul_le_mul_right (eqBudget W+4) (Nat.add_le_add_right h 2)
  have hf : formulaBudget W n≤formulaBudget W m :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ha (sumBudget W)) (3*eqBudget W)) 20
  have hs := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hf) 2
  have ht := Nat.add_le_add_right (Nat.add_le_add_left hf (12*W)) 2
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left (2^(12*W)) hs) ht) (Nat.mul_le_mul_left 20 hf)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r n,n≤2^r → proofBudget (1+2*r) n≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r) (2^r)) := by
    dsimp only [proofBudget,formulaBudget,eqBudget,sumBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r n hn => Nat.le_trans (proofBudget_mono _ n _ hn) (by simpa only [Nat.add_zero] using h r 0)⟩
end MlkPsim.LK.RankCutExhaustion
