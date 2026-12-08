import MlkPsim.FiniteDisjunctionCover
import MlkPsim.FiniteUnionUpper
import MlkPsim.UpperComparisonTransport

namespace MlkPsim.LK.FiniteCoverUpper
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedCountingCertificates
open NetworkFormulaUpper
variable {n : Nat}

def unionFamily (F : Fin 5 → FormulaWires n) := FiniteUnionUpper.family F (List.finRange 5)

theorem list_cover (H : FormulaWires n) (F : Fin 5 → FormulaWires n)
    (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) (i : Fin n) : H i=.bot ∨ ∃b,b∈List.finRange 5 ∧ F b i=H i := by
  rcases h i with hi | ⟨b,hb⟩
  · exact Or.inl hi
  · exact Or.inr ⟨b,FiniteListPermutation.finRange_mem b,hb⟩

noncomputable def point (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) (i : Fin n) :
    Proof [H i] [unionFamily F i] := FiniteDisjunction.coverProof (H i) (fun b => F b i) (List.finRange 5) (list_cover H F h i)

noncomputable def padded (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) (j : Nat) :
    Proof [extend H j] [extend (unionFamily F) j] :=
  if hj : j<n then DAG.castProof (by rw [extend_below _ j hj]) (by rw [extend_below _ j hj]) (point H F h ⟨j,hj⟩)
  else DAG.castProof (by simp only [extend,hj,↓reduceDIte]) (by simp only [extend,hj,↓reduceDIte]) (RankCutMonotonicity.identity .bot)

noncomputable def comparison (R : Nat) (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) :
    Proof [] [pairLe (1+2*R) (FinitePaddedCounting.counter R H) (FinitePaddedCounting.counter R (unionFamily F))] :=
  FinitePaddedCounting.prove R H (unionFamily F) (fun j _ => padded H F h j)

theorem input_size (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (B : Nat) (hB : 1≤B) (hF : ∀b i,(F b i).size≤B) (i : Fin n) : (H i).size≤B :=
  FiniteDisjunction.covered_size (H i) (fun b => F b i) (List.finRange 5) (list_cover H F h i) B hB (fun b _ => hF b i)

theorem union_size (F : Fin 5 → FormulaWires n) (B : Nat) (hF : ∀b i,(F b i).size≤B) (i : Fin n) :
    (unionFamily F i).size≤6*(B+1) := by
  simpa only [List.length_finRange] using FiniteUnionUpper.family_size F (List.finRange 5) B (fun b _ => hF b) i

theorem point_symbols (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (B : Nat) (hF : ∀b i,(F b i).size≤B) (i : Fin n) : (point H F h i).symbols≤225*(B+1) := by
  simpa only [point,List.length_finRange,show (5+1)^2*6+(5+1)+3=(225:Nat) from rfl] using
    FiniteDisjunction.coverProof_symbols (H i) (fun b => F b i) (List.finRange 5) (list_cover H F h i) B (fun b _ => hF b i)

theorem padded_symbols (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (B : Nat) (hF : ∀b i,(F b i).size≤B) (j : Nat) : (padded H F h j).symbols≤225*(B+1) := by
  unfold padded
  split
  · simp only [DAG.castProof_symbols]
    exact point_symbols H F h B hF _
  · simp only [DAG.castProof_symbols,RankCutMonotonicity.identity_symbols,Formula.size]
    omega

def comparisonCoefficient (R : Nat) := 3000*(2^94*(BalancedCountingCertificates.leafBudget+1)*(2^R)^49)

theorem comparison_symbols (R B : Nat) (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (hB : 1≤B) (hF : ∀b i,(F b i).size≤B) : (comparison R H F h).symbols≤comparisonCoefficient R*B := by
  have hK : 1≤6*(B+1) := by omega
  have hH (i : Fin n) : (H i).size≤6*(B+1) := by have := input_size H F h B hB hF i; omega
  have hs := FinitePaddedCounting.prove_symbols R H (unionFamily F) (fun j _ => padded H F h j)
    (6*(B+1)) (225*(B+1)) hK hH (union_size F B hF) (fun j _ => padded_symbols H F h B hF j)
  change (comparison R H F h).symbols≤_ at hs
  have hp : 6*(B+1)+6*(225*(B+1))+1≤3000*B := by omega
  have hm := Nat.mul_le_mul_left (2^94*(BalancedCountingCertificates.leafBudget+1)*(2^R)^49) hp
  have he (A B : Nat) : A*(3000*B)=(3000*A)*B := by ac_rfl
  exact Nat.le_trans hs (by simpa only [comparisonCoefficient,he] using hm)

noncomputable def prove (R k : Nat) (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) :
    Proof [upper false R k (unionFamily F)] [upper false R k H] :=
  UpperComparisonTransport.fromComparison (1+2*R) k _ _ (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (comparison R H F h)

def coefficient (R : Nat) := comparisonCoefficient R+36*(2^R)^10*UpperComparisonTransport.proofBudget (1+2*R)

theorem prove_symbols (R k B : Nat) (H : FormulaWires n) (F : Fin 5 → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (hB : 1≤B) (hF : ∀b i,(F b i).size≤B) : (prove R k H F h).symbols≤coefficient R*B := by
  let K := 6*(B+1)
  let M := (2^R)^10*K
  have hK : 1≤K := by dsimp only [K]; omega
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have hH (i : Fin n) : (H i).size≤K := by have := input_size H F h B hB hF i; dsimp only [K]; omega
  have hs := UpperComparisonTransport.fromComparison_symbols (1+2*R) k M _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (comparison R H F h) hM
    (FiniteNetworkCounting.counter_bounded R K H hK hH) (FiniteNetworkCounting.counter_bounded R K _ hK (union_size F B hF))
  change (prove R k H F h).symbols≤_ at hs
  have hc := comparison_symbols R B H F h hB hF
  have hParam : K≤12*B := by dsimp only [K]; omega
  have hm := Nat.mul_le_mul_right (UpperComparisonTransport.proofBudget (1+2*R)) (Nat.mul_le_mul_left ((2^R)^10) hParam)
  have hm3 := Nat.mul_le_mul_left 3 hm
  have he (A P B : Nat) : 3*((A*(12*B))*P)=(36*A*P)*B := by ac_rfl
  simp only [M,he] at hm3
  dsimp only [coefficient]
  rw [Nat.add_mul]
  dsimp only [M] at hs
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n k B (H : FormulaWires n) (F : Fin 5 → FormulaWires n)
    (h : ∀i,H i=.bot ∨ ∃b,F b i=H i),1≤B → (∀b i,(F b i).size≤B) → (prove R k H F h).symbols≤C*(2^R)^d*B := by
  have hg : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,comparisonCoefficient,UpperComparisonTransport.proofBudget,UpperComparisonTransport.formulaBudget,
      UpperComparisonTransport.baseBudget,CountingEquality.truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun R n k B H F h hB hF => Nat.le_trans (prove_symbols R k B H F h hB hF)
    (Nat.mul_le_mul_right B (by simpa only [Nat.add_zero] using hg R 0))⟩
end MlkPsim.LK.FiniteCoverUpper
