import MlkPsim.BaseZeroCertificates
import MlkPsim.NetworkFormulaRun

namespace MlkPsim.LK.SingletonComparison
open Network CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates PermutationCounting
open SingletonCounterCertificates (single)
variable {n : Nat}

def pointLeaf (F : FormulaWires n) (i j : Fin n) : Proof [single i (F i) j] [F j] :=
  if h : j=i then DAG.castProof (by simp only [single,h,↓reduceIte]) (by rw [h]) (RankCutMonotonicity.identity (F i))
  else .botL (by simp only [single,h,↓reduceIte,List.mem_singleton])

def pointwise (F : FormulaWires n) (i : Fin n) (j : Nat) :
    Proof [extend (single i (F i)) j] [extend F j] :=
  if hj : j<n then DAG.castProof (by rw [extend_below _ j hj]) (by rw [extend_below _ j hj]) (pointLeaf F i ⟨j,hj⟩)
  else DAG.castProof (by simp only [extend,hj,↓reduceDIte]) (by simp only [extend,hj,↓reduceDIte])
    (RankCutMonotonicity.identity .bot)

def prove (r : Nat) (F : FormulaWires n) (i : Fin n) : Proof [] [pairLe (1+2*r)
    (FinitePaddedCounting.counter r (single i (F i))) (FinitePaddedCounting.counter r F)] :=
  FinitePaddedCounting.prove r (single i (F i)) F (fun j _ => pointwise F i j)

theorem local_symbols (K : Nat) (F : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i j : Fin n) :
    (pointLeaf F i j).symbols≤3*K := by
  have hi := hF i
  have hj := hF j
  unfold pointLeaf
  split
  · simp only [DAG.castProof_symbols,RankCutMonotonicity.identity_symbols]
    omega
  · simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,single]
    rename_i h
    simp only [h,↓reduceIte,Formula.size]
    omega

theorem pointwise_symbols (K : Nat) (F : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i : Fin n) (j : Nat) :
    (pointwise F i j).symbols≤3*K := by
  unfold pointwise
  split
  · simp only [DAG.castProof_symbols]
    exact local_symbols K F hK hF i _
  · simp only [DAG.castProof_symbols,RankCutMonotonicity.identity_symbols,Formula.size]
    omega

def coefficient (r : Nat) := (2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49)*20

theorem prove_symbols (r K : Nat) (F : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i : Fin n) :
    (prove r F i).symbols≤coefficient r*K := by
  have hSingle (j : Fin n) : (single i (F i) j).size≤K := by
    unfold single
    split
    · exact hF i
    · exact hK
  have hs := FinitePaddedCounting.prove_symbols r (single i (F i)) F (fun j _ => pointwise F i j)
    K (3*K) hK hSingle hF (fun j _ => pointwise_symbols K F hK hF i j)
  change (prove r F i).symbols≤_ at hs
  have hm := Nat.mul_le_mul_left (2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49)
    (show K+6*(3*K)+1≤20*K by omega)
  exact Nat.le_trans hs (by simpa only [coefficient,Nat.mul_assoc] using hm)

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n K (F : FormulaWires n),1≤K → (∀i,(F i).size≤K) →
    ∀i,(prove r F i).symbols≤C*(2^r)^d*K := by
  have hg : DyadicGrowth.Bound (fun r _ => coefficient r) := by dsimp only [coefficient]; dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro r n K F hK hF i
  exact Nat.le_trans (prove_symbols r K F hK hF i)
    (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.SingletonComparison
