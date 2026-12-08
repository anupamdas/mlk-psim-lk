import MlkPsim.FalseUpperCertificates
import MlkPsim.UnionUpper
import MlkPsim.UpperComparisonTransport

namespace MlkPsim.LK.PointwiseZeroUpper
open Network CarrySave BalancedCarrySave BalancedCountingCertificates BalancedUpperCertificates PermutationCounting
variable {n : Nat} {Γ : Context}

def toBottom {A : Formula} (p : Proof Γ [.neg A]) : Proof Γ [implies A .bot] :=
  .orR (.neg A) .bot (.weak p (fun _ h => h) (by intro F hF; simp only [List.mem_cons,List.not_mem_nil,or_false] at hF ⊢; exact Or.inl hF))

theorem toBottom_symbols {A : Formula} (p : Proof Γ [.neg A]) : (toBottom p).symbols≤20*p.symbols := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size] at hp
  simp only [toBottom,implies,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
  omega

def point (F : FormulaWires n) (p : ∀i,Proof Γ [.neg (F i)]) (j : Nat) :
    Proof Γ [implies (extend F j) (extend (FalseUpperCertificates.family n) j)] :=
  if hj : j<n then DAG.castProof rfl (by rw [extend_below _ j hj,extend_below _ j hj]; rfl) (toBottom (p ⟨j,hj⟩))
  else DAG.castProof rfl (by simp only [extend,hj,↓reduceDIte])
    (UnionUpper.under Γ (RankCutMonotonicity.identity .bot).closeImplication)

theorem point_symbols (F : FormulaWires n) (p : ∀i,Proof Γ [.neg (F i)]) P (hp : ∀i,(p i).symbols≤P) (j : Nat) :
    (point F p j).symbols≤20*P+24+ctxSize Γ := by
  unfold point
  split
  · rename_i hj
    simp only [DAG.castProof_symbols]
    have h0 := toBottom_symbols (p ⟨j,hj⟩)
    have h1 := Nat.mul_le_mul_left 20 (hp ⟨j,hj⟩)
    omega
  · simp only [DAG.castProof_symbols]
    have h := UnionUpper.under_symbols Γ (RankCutMonotonicity.identity .bot).closeImplication
    simp only [Proof.closeImplication_symbols,RankCutMonotonicity.identity_symbols,Formula.size] at h
    omega

def comparison (R : Nat) (F : FormulaWires n) (p : ∀i,Proof Γ [.neg (F i)]) :
    Proof Γ [BalancedCountingCertificates.pairLe (1+2*R) (FinitePaddedCounting.counter R F)
      (FinitePaddedCounting.counter R (FalseUpperCertificates.family n))] :=
  GlobalCounting.proveUnder R (extend F) (extend (FalseUpperCertificates.family n)) (fun j _ => point F p j)

def prove (R : Nat) (hn : n≤2^R) (F : FormulaWires n) (p : ∀i,Proof Γ [.neg (F i)]) :
    Proof Γ [NetworkFormulaUpper.upper false R 0 F] :=
  (UpperComparisonTransport.rule (1+2*R) 0 (FinitePaddedCounting.counter R F) (FinitePaddedCounting.counter R (FalseUpperCertificates.family n))
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)).applyUnderTwo
      (comparison R F p) (UnionUpper.under Γ (FalseUpperCertificates.prove R n hn 0))

theorem comparison_symbols (R K P : Nat) (F : FormulaWires n) (p : ∀i,Proof Γ [.neg (F i)])
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) (hp : ∀i,(p i).symbols≤P) :
    (comparison R F p).symbols≤2^94*(BalancedCountingCertificates.leafBudget+1)*(2^R)^49*
      (K+6*(20*P+24+ctxSize Γ)+ctxSize Γ+1) := by
  have hs := GlobalCounting.proveUnder_symbols R (extend F) (extend (FalseUpperCertificates.family n)) (fun j _ => point F p j)
    K (6*(20*P+24+ctxSize Γ)) (ctxSize Γ) hK (fun j _ => extend_bounded F K hK hF j)
    (fun j _ => extend_bounded (FalseUpperCertificates.family n) K hK (fun _ => hK) j)
    (fun j _ => by dsimp only; have h := point_symbols F p P hp j; omega) (Nat.le_refl _)
  change (comparison R F p).symbols≤_ at hs
  exact Nat.le_trans hs (GlobalCountingBounds.budget_polynomial R K (6*(20*P+24+ctxSize Γ)) (ctxSize Γ))

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n (Γ : Context) (hn : n≤2^R) K P (F : FormulaWires n)
    (p : ∀i,Proof Γ [.neg (F i)]),1≤K → (∀i,(F i).size≤K) → (∀i,(p i).symbols≤P) →
      (prove R hn F p).symbols≤C*(2^R)^d*(K+P+ctxSize Γ+1) := by
  obtain ⟨CZ,dZ,_hCZ,hZero⟩ := FalseUpperCertificates.budget_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 200*(2^94*(BalancedCountingCertificates.leafBudget+1)*(2^r)^49)+
      2*(CZ*(2^r)^dZ)+6*(2^r)^10*UpperComparisonTransport.proofBudget (1+2*r)+6) := by
    unfold UpperComparisonTransport.proofBudget UpperComparisonTransport.formulaBudget UpperComparisonTransport.baseBudget CountingEquality.truthBudget
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro R n Γ hn K P F p hK hF hp
  let S := K+P+ctxSize Γ+1
  have hS : 1≤S := by dsimp only [S]; omega
  let M := (2^R)^10*K
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  let rule := UpperComparisonTransport.rule (1+2*R) 0 (FinitePaddedCounting.counter R F)
    (FinitePaddedCounting.counter R (FalseUpperCertificates.family n))
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
  let z := UnionUpper.under Γ (FalseUpperCertificates.prove R n hn 0)
  have hrule := UpperComparisonTransport.rule_symbols (1+2*R) 0 M _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) hM
    (FiniteNetworkCounting.counter_bounded R K F hK hF)
    (FiniteNetworkCounting.counter_bounded R K (FalseUpperCertificates.family n) hK (fun _ => hK))
  change rule.symbols≤_ at hrule
  have hz := UnionUpper.under_symbols Γ (FalseUpperCertificates.prove R n hn 0)
  have h0 := FalseUpperCertificates.prove_symbols R n hn 0
  have hZ := hZero R
  change z.symbols≤_ at hz
  have hzBound : z.symbols≤2*(CZ*(2^R)^dZ)+ctxSize Γ := by omega
  have hc := comparison_symbols R K P F p hK hF hp
  have hInside : K+6*(20*P+24+ctxSize Γ)+ctxSize Γ+1≤200*S := by dsimp only [S]; omega
  have hComp := Nat.mul_le_mul_left (2^94*(BalancedCountingCertificates.leafBudget+1)*(2^R)^49) hInside
  have hComm (X Y : Nat) : X*(200*Y)=200*(X*Y) := by ac_rfl
  rw [hComm] at hComp
  have hCost := GlobalCounting.applyUnderTwo_symbols_le rule (comparison R F p) z
  change (prove R hn F p).symbols≤_ at hCost
  have hRuleS := Nat.mul_le_mul_right (UpperComparisonTransport.proofBudget (1+2*R))
    (Nat.mul_le_mul_left ((2^R)^10) (show K≤S by dsimp only [S]; omega))
  have hZS := Nat.mul_le_mul_left (2*(CZ*(2^R)^dZ)) hS
  have hGS : ctxSize Γ≤S := by dsimp only [S]; omega
  simp only [Nat.mul_assoc,Nat.mul_comm S (UpperComparisonTransport.proofBudget (1+2*R))] at hRuleS
  have hb : (prove R hn F p).symbols≤
      (200*(2^94*(BalancedCountingCertificates.leafBudget+1)*(2^R)^49)+2*(CZ*(2^R)^dZ)+
        6*(2^R)^10*UpperComparisonTransport.proofBudget (1+2*R)+6)*S := by
    dsimp only [M] at hrule
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.one_mul] at hc hComp hrule hCost hRuleS hZS hzBound hGS ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right S (by simpa only [Nat.add_zero] using hg R 0))
end MlkPsim.LK.PointwiseZeroUpper
