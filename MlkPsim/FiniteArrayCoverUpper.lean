import MlkPsim.FiniteDisjunctionCover
import MlkPsim.FiniteUnionUpper
import MlkPsim.UpperComparisonTransport

namespace MlkPsim.LK.FiniteArrayCoverUpper
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedCountingCertificates
open NetworkFormulaUpper
variable {n S : Nat}

def unionFamily (F : Fin S → FormulaWires n) := FiniteUnionUpper.family F (List.finRange S)

theorem list_cover (H : FormulaWires n) (F : Fin S → FormulaWires n)
    (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) (i : Fin n) : H i=.bot ∨ ∃b,b∈List.finRange S ∧ F b i=H i := by
  rcases h i with hi | ⟨b,hb⟩
  · exact Or.inl hi
  · exact Or.inr ⟨b,FiniteListPermutation.finRange_mem b,hb⟩

noncomputable def point (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) (i : Fin n) :
    Proof [H i] [unionFamily F i] := FiniteDisjunction.coverProof (H i) (fun b => F b i) (List.finRange S) (list_cover H F h i)

noncomputable def padded (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) (j : Nat) :
    Proof [extend H j] [extend (unionFamily F) j] :=
  if hj : j<n then DAG.castProof (by rw [extend_below _ j hj]) (by rw [extend_below _ j hj]) (point H F h ⟨j,hj⟩)
  else DAG.castProof (by simp only [extend,hj,↓reduceDIte]) (by simp only [extend,hj,↓reduceDIte]) (RankCutMonotonicity.identity .bot)

noncomputable def comparison (R : Nat) (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) :
    Proof [] [pairLe (1+2*R) (FinitePaddedCounting.counter R H) (FinitePaddedCounting.counter R (unionFamily F))] :=
  FinitePaddedCounting.prove R H (unionFamily F) (fun j _ => padded H F h j)

theorem input_size (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (B : Nat) (hB : 1≤B) (hF : ∀b i,(F b i).size≤B) (i : Fin n) : (H i).size≤B :=
  FiniteDisjunction.covered_size (H i) (fun b => F b i) (List.finRange S) (list_cover H F h i) B hB (fun b _ => hF b i)

theorem union_size (F : Fin S → FormulaWires n) (B : Nat) (hF : ∀b i,(F b i).size≤B) (i : Fin n) :
    (unionFamily F i).size≤(S+1)*(B+1) := by
  simpa only [List.length_finRange] using FiniteUnionUpper.family_size F (List.finRange S) B (fun b _ => hF b) i

def sourceCoefficient (S : Nat) := (S+1)^2*6+(S+1)+3

theorem sourceCoefficient_pos (S : Nat) : 1≤sourceCoefficient S := by unfold sourceCoefficient; omega

theorem sourceCoefficient_mono {S T : Nat} (h : S≤T) : sourceCoefficient S≤sourceCoefficient T := by
  have hp := Nat.mul_le_mul_right 6 (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2)
  unfold sourceCoefficient
  omega

theorem point_symbols (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (B : Nat) (hF : ∀b i,(F b i).size≤B) (i : Fin n) : (point H F h i).symbols≤sourceCoefficient S*(B+1) := by
  simpa only [point,List.length_finRange,sourceCoefficient] using
    FiniteDisjunction.coverProof_symbols (H i) (fun b => F b i) (List.finRange S) (list_cover H F h i) B (fun b _ => hF b i)

theorem padded_symbols (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (B : Nat) (hF : ∀b i,(F b i).size≤B) (j : Nat) : (padded H F h j).symbols≤sourceCoefficient S*(B+1) := by
  unfold padded
  split
  · simp only [DAG.castProof_symbols]
    exact point_symbols H F h B hF _
  · simp only [DAG.castProof_symbols,RankCutMonotonicity.identity_symbols,Formula.size]
    have hQ : 4≤sourceCoefficient S := by unfold sourceCoefficient; omega
    have h := Nat.mul_le_mul_left (sourceCoefficient S) (show 1≤B+1 by omega)
    simp only [Nat.mul_one] at h
    omega

def comparisonCoefficient (R : Nat) := 20*(2^94*(BalancedCountingCertificates.leafBudget+1)*(2^R)^49)

theorem comparison_symbols (R B : Nat) (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (hB : 1≤B) (hF : ∀b i,(F b i).size≤B) : (comparison R H F h).symbols≤comparisonCoefficient R*sourceCoefficient S*B := by
  let Q := sourceCoefficient S
  have hQ : 1≤Q := sourceCoefficient_pos S
  have hSQ : S+1≤Q := by unfold Q sourceCoefficient; omega
  have hK : 1≤Q*(B+1) := Nat.mul_pos hQ (by omega)
  have hH (i : Fin n) : (H i).size≤Q*(B+1) := by
    have hi := input_size H F h B hB hF i
    have hh := Nat.mul_le_mul_left Q (show 1≤B+1 by omega)
    simp only [Nat.mul_one] at hh
    have hB' := Nat.mul_le_mul_right (B+1) hQ
    simp only [Nat.one_mul] at hB'
    omega
  have hU (i : Fin n) : (unionFamily F i).size≤Q*(B+1) :=
    Nat.le_trans (union_size F B hF i) (Nat.mul_le_mul_right _ hSQ)
  have hs := FinitePaddedCounting.prove_symbols R H (unionFamily F) (fun j _ => padded H F h j)
    (Q*(B+1)) (Q*(B+1)) hK hH hU (fun j _ => padded_symbols H F h B hF j)
  change (comparison R H F h).symbols≤_ at hs
  have hQB : Q≤Q*B := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left Q hB
  have hp : Q*(B+1)+6*(Q*(B+1))+1≤20*(Q*B) := by
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  have hm := Nat.mul_le_mul_left (2^94*(BalancedCountingCertificates.leafBudget+1)*(2^R)^49) hp
  have he (A X B : Nat) : A*(20*(X*B))=(20*A)*X*B := by ac_rfl
  exact Nat.le_trans hs (by simpa only [Q,comparisonCoefficient,he] using hm)

noncomputable def prove (R k : Nat) (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i) :
    Proof [upper false R k (unionFamily F)] [upper false R k H] :=
  UpperComparisonTransport.fromComparison (1+2*R) k _ _ (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (comparison R H F h)

def coefficient (R : Nat) := comparisonCoefficient R+6*(2^R)^10*UpperComparisonTransport.proofBudget (1+2*R)

theorem prove_symbols (R k B : Nat) (H : FormulaWires n) (F : Fin S → FormulaWires n) (h : ∀i,H i=.bot ∨ ∃b,F b i=H i)
    (hB : 1≤B) (hF : ∀b i,(F b i).size≤B) : (prove R k H F h).symbols≤coefficient R*sourceCoefficient S*B := by
  let Q := sourceCoefficient S
  let K := Q*(B+1)
  let M := (2^R)^10*K
  have hQ : 1≤Q := sourceCoefficient_pos S
  have hSQ : S+1≤Q := by unfold Q sourceCoefficient; omega
  have hK : 1≤K := Nat.mul_pos hQ (by omega)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have hH (i : Fin n) : (H i).size≤K := by
    have hi := input_size H F h B hB hF i
    have hB' := Nat.mul_le_mul_right (B+1) hQ
    simp only [Nat.one_mul] at hB'
    dsimp only [K]
    omega
  have hU (i : Fin n) : (unionFamily F i).size≤K := Nat.le_trans (union_size F B hF i) (Nat.mul_le_mul_right _ hSQ)
  have hs := UpperComparisonTransport.fromComparison_symbols (1+2*R) k M _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (comparison R H F h) hM
    (FiniteNetworkCounting.counter_bounded R K H hK hH) (FiniteNetworkCounting.counter_bounded R K _ hK hU)
  change (prove R k H F h).symbols≤_ at hs
  have hc := comparison_symbols R B H F h hB hF
  have hQB : Q≤Q*B := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left Q hB
  have hParam : K≤2*(Q*B) := by dsimp only [K]; simp only [Nat.mul_add,Nat.mul_one]; omega
  have hm := Nat.mul_le_mul_right (UpperComparisonTransport.proofBudget (1+2*R)) (Nat.mul_le_mul_left ((2^R)^10) hParam)
  have hm3 := Nat.mul_le_mul_left 3 hm
  have he (A P Q B : Nat) : 3*((A*(2*(Q*B)))*P)=(6*A*P)*Q*B := by ac_rfl
  simp only [he] at hm3
  dsimp only [coefficient]
  rw [Nat.add_mul,Nat.add_mul]
  dsimp only [M] at hs
  change (comparison R H F h).symbols≤comparisonCoefficient R*Q*B at hc
  dsimp only [Q] at hc hm3
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R S n k B (H : FormulaWires n) (F : Fin S → FormulaWires n)
    (h : ∀i,H i=.bot ∨ ∃b,F b i=H i),1≤B → (∀b i,(F b i).size≤B) →
      (prove R k H F h).symbols≤C*(2^R)^d*sourceCoefficient S*B := by
  have hg : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,comparisonCoefficient,UpperComparisonTransport.proofBudget,UpperComparisonTransport.formulaBudget,
      UpperComparisonTransport.baseBudget,CountingEquality.truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  exact ⟨C,d,hC,fun R S n k B H F h hB hF => Nat.le_trans (prove_symbols R k B H F h hB hF)
    (Nat.mul_le_mul_right B (Nat.mul_le_mul_right (sourceCoefficient S) (by simpa only [Nat.add_zero] using hg R 0)))⟩
end MlkPsim.LK.FiniteArrayCoverUpper

