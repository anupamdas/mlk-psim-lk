import MlkPsim.DisjointMaskCertificates
import MlkPsim.FinitePaddedCounting
import MlkPsim.FiniteMaskPartition
import MlkPsim.NetworkFormulaRun
import MlkPsim.RankCutMonotonicity

namespace MlkPsim.LK.MaskedDisjointPadded
open Network CarrySave BalancedCarrySave PermutationCounting FiniteMaskPartition
variable {n : Nat}

def inclusion (a : Fin n → Bool) (F : FormulaWires n) (j : Nat) : Proof [extend (selected a F) j] [extend F j] :=
  if hj : j<n then DAG.castProof (by rw [extend_below _ j hj]; rfl) (by rw [extend_below _ j hj])
    (DisjointMaskCertificates.inclusion (a ⟨j,hj⟩) (F ⟨j,hj⟩))
  else DAG.castProof (by simp only [extend,hj,↓reduceDIte]) (by simp only [extend,hj,↓reduceDIte])
    (RankCutMonotonicity.identity .bot)

def disjoint (a b : Fin n → Bool) (F : FormulaWires n) (hd : ∀i,(a i && b i)=false) (j : Nat) :
    Proof [extend (selected a F) j,extend (selected b F) j] [] :=
  if hj : j<n then DAG.castProof (by rw [extend_below _ j hj,extend_below _ j hj]; rfl) rfl
    (DisjointMaskCertificates.disjoint (a ⟨j,hj⟩) (b ⟨j,hj⟩) (F ⟨j,hj⟩) (hd ⟨j,hj⟩))
  else DAG.castProof (by simp only [extend,hj,↓reduceDIte]) rfl ((.botL (by simp)) : Proof [.bot,.bot] [])

def formula (R : Nat) (a b : Fin n → Bool) (F : FormulaWires n) :=
  CountingSumInequality.sumLe (1+2*R) (FinitePaddedCounting.counter R (selected a F))
    (FinitePaddedCounting.counter R (selected b F)) (FinitePaddedCounting.counter R F)

def prove (R : Nat) (a b : Fin n → Bool) (F : FormulaWires n) (hd : ∀i,(a i && b i)=false) :
    Proof [] [formula R a b F] :=
  DisjointCounting.ofProofs R (extend (selected a F)) (extend (selected b F)) (extend F)
    (fun j _ => inclusion a F j) (fun j _ => inclusion b F j) (fun j _ => disjoint a b F hd j)

theorem inclusion_symbols (a : Fin n → Bool) (F : FormulaWires n) K (hK : 1≤K) (hF : ∀i,(F i).size≤K) (j : Nat) :
    (inclusion a F j).symbols≤3*K+3 := by
  unfold inclusion
  split
  · simp only [DAG.castProof_symbols]
    exact DisjointMaskCertificates.inclusion_symbols _ _ K hK (hF _)
  · simp only [DAG.castProof_symbols,RankCutMonotonicity.identity_symbols,Formula.size]
    omega

theorem disjoint_symbols (a b : Fin n → Bool) (F : FormulaWires n) (hd : ∀i,(a i && b i)=false)
    K (hK : 1≤K) (hF : ∀i,(F i).size≤K) (j : Nat) : (disjoint a b F hd j).symbols≤3*K+3 := by
  unfold disjoint
  split
  · simp only [DAG.castProof_symbols]
    exact DisjointMaskCertificates.disjoint_symbols _ _ _ _ K hK (hF _)
  · simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
    omega

theorem prove_symbols (R : Nat) (a b : Fin n → Bool) (F : FormulaWires n) (hd : ∀i,(a i && b i)=false)
    K (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (prove R a b F hd).symbols≤2^159*(DisjointCountingRules.leafBudget+1)*(2^R)^77*K := by
  have hs := DisjointCountingBounds.ofProofs_symbols_polynomial R
    (extend (selected a F)) (extend (selected b F)) (extend F)
    (fun j _ => inclusion a F j) (fun j _ => inclusion b F j) (fun j _ => disjoint a b F hd j)
    K (3*K+3) hK
    (fun j _ => extend_bounded _ K hK (selected_size a F K hK hF) j)
    (fun j _ => extend_bounded _ K hK (selected_size b F K hK hF) j)
    (fun j _ => extend_bounded F K hK hF j)
    (fun j _ => inclusion_symbols a F K hK hF j)
    (fun j _ => inclusion_symbols b F K hK hF j)
    (fun j _ => disjoint_symbols a b F hd K hK hF j)
  change (prove R a b F hd).symbols≤_ at hs
  have hm := Nat.mul_le_mul_left (2^156*(DisjointCountingRules.leafBudget+1)*(2^R)^77) (show K+(3*K+3)+1≤8*K by omega)
  have he : 2^156*(DisjointCountingRules.leafBudget+1)*(2^R)^77*(8*K)=
      2^159*(DisjointCountingRules.leafBudget+1)*(2^R)^77*K := by
    rw [show (2^159:Nat)=2^156*8 by decide]
    ac_rfl
  exact Nat.le_trans hs (by simpa only [he] using hm)
end MlkPsim.LK.MaskedDisjointPadded
