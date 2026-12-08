import MlkPsim.RankIntervalNumeric
import MlkPsim.CountingSumInequality
import MlkPsim.UpperComparisonTransport

namespace MlkPsim.LK.MissingMassNumeric
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedSumCertificates BalancedCountingCertificates BalancedUpperCertificates OccurrenceTailInvariant
open CountingSumInequality

def facts (W T S E B : Nat) (P : Nat → Pair) : Formula :=
  .conj (sumLe W (P 0) (P 1) (P 2))
    (.conj (sumEq W (P 1) (P 4) (P 3) (P 10))
      (.conj (sumEq W (P 3) (P 5) (P 6) (P 7))
        (.conj (sumEq W (P 0) (P 8) (P 9) (P 10))
          (.conj (pairEq W (P 2) (natPair W T))
            (.conj (pairEq W (P 6) (natPair W S))
              (.conj (pairEq W (P 7) zeroPair)
                (.conj (pairEq W (P 10) zeroPair)
                  (.conj (pairUpper W E (P 4))
                    (.conj (pairUpper W E (P 5)) (pairUpper W B (P 8)))))))))))

def stepFormula (W T S E B L : Nat) (P : Nat → Pair) :=
  implies (facts W T S E B P) (pairUpper W L (P 9))

theorem step_eval (W T S E B L : Nat) (hT : T<2^W) (hS : S<2^W) (hL : T+2*E+B≤S+L)
    (P : Nat → Pair) (hP : ∀j,PairWidth (P j) W) (v : Nat → Bool)
    (hf : (facts W T S E B P).beval v=true) : (pairUpper W L (P 9)).beval v=true := by
  have h0 := Bool.and_eq_true_iff.mp hf
  have h1 := Bool.and_eq_true_iff.mp h0.2
  have h2 := Bool.and_eq_true_iff.mp h1.2
  have h3 := Bool.and_eq_true_iff.mp h2.2
  have h4 := Bool.and_eq_true_iff.mp h3.2
  have h5 := Bool.and_eq_true_iff.mp h4.2
  have h6 := Bool.and_eq_true_iff.mp h5.2
  have h7 := Bool.and_eq_true_iff.mp h6.2
  have h8 := Bool.and_eq_true_iff.mp h7.2
  have h9 := Bool.and_eq_true_iff.mp h8.2
  have hDis := (sumLe_eval W (P 0) (P 1) (P 2) v (hP 0) (hP 1) (hP 2)).mp h0.1
  have hInt := (sumEq_eval W (P 1) (P 4) (P 3) (P 10) v (hP 1) (hP 4) (hP 3) (hP 10)).mp h1.1
  have hComp := (sumEq_eval W (P 3) (P 5) (P 6) (P 7) v (hP 3) (hP 5) (hP 6) (hP 7)).mp h2.1
  have hParent := (sumEq_eval W (P 0) (P 8) (P 9) (P 10) v (hP 0) (hP 8) (hP 9) (hP 10)).mp h3.1
  have hTotal := (pairEq_eval W (P 2) (natPair W T) v (hP 2) (natPair_width _ _)).mp h4.1
  have hMass := (pairEq_eval W (P 6) (natPair W S) v (hP 6) (natPair_width _ _)).mp h5.1
  have hNegTop := (pairEq_eval W (P 7) zeroPair v (hP 7) (zeroPair_width _)).mp h6.1
  have hZero := (pairEq_eval W (P 10) zeroPair v (hP 10) (zeroPair_width _)).mp h7.1
  have hUpper := (pairUpper_eval W E (P 4) v (hP 4)).mp h8.1
  have hLower := (pairUpper_eval W E (P 5) v (hP 5)).mp h9.1
  have hOuter := (pairUpper_eval W B (P 8) v (hP 8)).mp h9.2
  rw [natPair_value W T v hT] at hTotal
  rw [natPair_value W S v hS] at hMass
  rw [zeroPair_value] at hNegTop hZero
  apply (pairUpper_eval W L (P 9) v (hP 9)).mpr
  omega

theorem stepFormula_eval (W T S E B L : Nat) (hT : T<2^W) (hS : S<2^W) (hL : T+2*E+B≤S+L)
    (P : Nat → Pair) (hP : ∀j,PairWidth (P j) W) (v : Nat → Bool) : (stepFormula W T S E B L P).beval v=true := by
  have hs := step_eval W T S E B L hT hS hL P hP v
  cases hf : (facts W T S E B P).beval v <;> cases ht : (pairUpper W L (P 9)).beval v <;>
    simp_all [stepFormula,implies,Formula.beval]

def pairs (W : Nat) (j : Nat) := pairWord W (2*j)
def template (W T S E B L : Nat) := stepFormula W T S E B L (pairs W)

theorem template_eval (W T S E B L : Nat) (hT : T<2^W) (hS : S<2^W) (hL : T+2*E+B≤S+L) (v : Nat → Bool) :
    (template W T S E B L).beval v=true :=
  stepFormula_eval W T S E B L hT hS hL (pairs W) (fun _ => pairWord_width _ _) v

theorem template_atoms (W T S E B L : Nat) : (template W T S E B L).AllAtoms (fun i => i<22*W) := by
  have hp (j : Nat) (hj : j<11) : PairAtoms (fun i => i<22*W) (pairs W j) :=
    pairWord_atoms_below W (2*j) 22 (by omega)
  exact ⟨⟨sumLe_atoms _ W _ _ _ (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide)),
    ⟨sumEq_atoms _ W _ _ _ _ (hp 1 (by decide)) (hp 4 (by decide)) (hp 3 (by decide)) (hp 10 (by decide)),
      ⟨sumEq_atoms _ W _ _ _ _ (hp 3 (by decide)) (hp 5 (by decide)) (hp 6 (by decide)) (hp 7 (by decide)),
        ⟨sumEq_atoms _ W _ _ _ _ (hp 0 (by decide)) (hp 8 (by decide)) (hp 9 (by decide)) (hp 10 (by decide)),
          ⟨pairEq_atoms _ W _ _ (hp 2 (by decide)) (natPair_atoms _ _ _),
            ⟨pairEq_atoms _ W _ _ (hp 6 (by decide)) (natPair_atoms _ _ _),
              ⟨pairEq_atoms _ W _ _ (hp 7 (by decide)) (zeroPair_atoms _),
                ⟨pairEq_atoms _ W _ _ (hp 10 (by decide)) (zeroPair_atoms _),
                  ⟨pairUpper_atoms _ W E _ (hp 4 (by decide)),
                    ⟨pairUpper_atoms _ W E _ (hp 5 (by decide)),pairUpper_atoms _ W B _ (hp 8 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
    pairUpper_atoms _ W L _ (hp 9 (by decide))⟩

def formulaBudget (W : Nat) := sumLeBudget W+3*sumBudget W+4*eqBudget W+4*(UpperComparisonTransport.baseBudget W+1)+30
def proofBudget (W : Nat) := truthBudget (22*W) (formulaBudget W)+20*formulaBudget W

theorem template_size (W T S E B L : Nat) : (template W T S E B L).size≤formulaBudget W := by
  have h0 := sumLe_template_size W 0 2 4
  have h1 := sumEq_template_size W 2 8 6 20
  have h2 := sumEq_template_size W 6 10 12 14
  have h3 := sumEq_template_size W 0 16 18 20
  have h4 := RankCutLowerNumericCertificates.constantEq_size W 4 T
  have h5 := RankCutLowerNumericCertificates.constantEq_size W 12 S
  have h6 := RankCutLowerNumericCertificates.zeroEq_size W 14
  have h7 := RankCutLowerNumericCertificates.zeroEq_size W 20
  have hu (j k : Nat) : (pairUpper W k (pairWord W j)).size≤UpperComparisonTransport.baseBudget W+1 := by
    simpa only [UpperComparisonTransport.baseBudget,Nat.mul_one] using pairUpper_size W k 1 (pairWord W j) (by decide) (pairWord_bounded _ _)
  have h8 := hu 8 E
  have h9 := hu 10 E
  have h10 := hu 16 B
  have h11 := hu 18 L
  simp only [template,stepFormula,facts,pairs,implies,Formula.size,formulaBudget]
  simp only [show (2:Nat)*0=0 from rfl,show (2:Nat)*1=2 from rfl,show (2:Nat)*2=4 from rfl,
    show (2:Nat)*3=6 from rfl,show (2:Nat)*4=8 from rfl,show (2:Nat)*5=10 from rfl,
    show (2:Nat)*6=12 from rfl,show (2:Nat)*7=14 from rfl,show (2:Nat)*8=16 from rfl,
    show (2:Nat)*9=18 from rfl,show (2:Nat)*10=20 from rfl]
  omega

def templateProof (W T S E B L : Nat) (hT : T<2^W) (hS : S<2^W) (hL : T+2*E+B≤S+L) :=
  tautology _ (22*W) (template_atoms W T S E B L) (template_eval W T S E B L hT hS hL)
def templateRule (W T S E B L : Nat) (hT : T<2^W) (hS : S<2^W) (hL : T+2*E+B≤S+L) :=
  useImp _ _ (templateProof W T S E B L hT hS hL)

theorem templateRule_symbols (W T S E B L : Nat) (hT : T<2^W) (hS : S<2^W) (hL : T+2*E+B≤S+L) :
    (templateRule W T S E B L hT hS hL).symbols≤proofBudget W := by
  have hp := tautology_symbols _ _ _ (template_atoms W T S E B L) (template_eval W T S E B L hT hS hL) (template_size W T S E B L)
  have hr := useImp_symbols _ _ (templateProof W T S E B L hT hS hL)
  have hs := template_size W T S E B L
  change (templateProof W T S E B L hT hS hL).symbols≤_ at hp
  change (templateRule W T S E B L hT hS hL).symbols≤_ at hr
  simp only [template,stepFormula,implies,Formula.size] at hs
  dsimp only [proofBudget]
  omega

def inputs (P : Nat → Pair) (j : Nat) := if j%2=0 then (P (j/2)).1 else (P (j/2)).2
theorem inputs_even (P : Nat → Pair) (j : Nat) : inputs P (2*j)=(P j).1 := by
  unfold inputs
  rw [show (2*j)%2=0 by omega,show 2*j/2=j by omega,if_pos rfl]
theorem inputs_odd (P : Nat → Pair) (j : Nat) : inputs P (2*j+1)=(P j).2 := by
  unfold inputs
  rw [show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega,if_neg (by decide : ¬(1:Nat)=0)]

theorem pairs_subst (W : Nat) (P : Nat → Pair) (j : Nat) :
    substPair (blockSubst W (inputs P)) (pairs W j)=(pad W (P j).1,pad W (P j).2) := by
  rw [pairs,pairWord_blockSubst,inputs_even,inputs_odd]

theorem facts_subst (σ : Nat → Formula) (W T S E B : Nat) (P : Nat → Pair) :
    (facts W T S E B P).subst σ=facts W T S E B (fun j => substPair σ (P j)) := by
  simp only [facts,Formula.subst,sumLe_subst,sumEq_subst,pairEq_subst,natPair_subst,zeroPair_subst,pairUpper_subst]

theorem facts_pad (W T S E B : Nat) (P : Nat → Pair) (hP : ∀j,PairWidth (P j) W) :
    facts W T S E B (fun j => (pad W (P j).1,pad W (P j).2))=facts W T S E B P := by
  have he (j : Nat) (Q : Pair) := RankCutLowerNumeric.fixedEq_pad W (P j) Q (hP j)
  have hs (i j k l : Nat) := sumEq_pad W (P i) (P j) (P k) (P l) (hP i) (hP j) (hP k) (hP l)
  have hu (j k : Nat) := pairUpper_pad W k (P j) (hP j)
  have hl (i j k : Nat) := sumLe_pad W (P i) (P j) (P k) (hP i) (hP j) (hP k)
  simp only [facts,he,hs,hu,hl]

def rule (W T S E B L : Nat) (hT : T<2^W) (hS : S<2^W) (hL : T+2*E+B≤S+L)
    (P : Nat → Pair) (hP : ∀j,PairWidth (P j) W) :
    Proof [facts W T S E B P] [pairUpper W L (P 9)] :=
  DAG.castProof
    (by simp only [List.map_cons,List.map_nil,facts_subst,pairs_subst,facts_pad W T S E B P hP])
    (by simp only [List.map_cons,List.map_nil,pairUpper_subst,pairs_subst,pairUpper_pad W L (P 9) (hP 9)])
    ((templateRule W T S E B L hT hS hL).subst (blockSubst W (inputs P)))

theorem rule_symbols (W T S E B L K : Nat) (hT : T<2^W) (hS : S<2^W) (hL : T+2*E+B≤S+L)
    (P : Nat → Pair) (hP : ∀j,PairWidth (P j) W) (hK : 1≤K) (hBound : ∀j,PairBounded (P j) K) :
    (rule W T S E B L hT hS hL P hP).symbols≤K*proofBudget W := by
  simp only [rule,DAG.castProof_symbols]
  apply Nat.le_trans (Proof.subst_symbols_le _ K hK (blockSubst_size W K (inputs P) hK (by
    intro j
    unfold inputs
    split
    · exact (hBound _).1
    · exact (hBound _).2)) _)
  exact Nat.mul_le_mul_left K (templateRule_symbols W T S E B L hT hS hL)

theorem budget_polynomial : ∃C d : Nat,1≤C ∧ ∀r,proofBudget (1+2*r)≤C*(2^r)^d := by
  have hg : DyadicGrowth.Bound (fun r _ => proofBudget (1+2*r)) := by
    unfold proofBudget formulaBudget sumLeBudget sumBudget eqBudget UpperComparisonTransport.baseBudget truthBudget
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using hg r 0⟩
end MlkPsim.LK.MissingMassNumeric
