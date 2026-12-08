import MlkPsim.UnionCounterConservation
import MlkPsim.SumUpperCertificates
import MlkPsim.LKTripleComposition

namespace MlkPsim.LK.UnionUpper
open Network CarrySave BalancedCarrySave BalancedUpperCertificates
open UnionCounterConservation (unionFamily intersectionFamily)
variable {n : Nat}

def under {A : Formula} (Γ : Context) (p : Proof [] [A]) : Proof Γ [A] :=
  .weak p (by intro F h; cases h) (fun _ h => h)

theorem under_symbols {A : Formula} (Γ : Context) (p : Proof [] [A]) : (under Γ p).symbols≤2*p.symbols+ctxSize Γ := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp
  simp only [under,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero]
  omega

def rule (R a b : Nat) (F G : FormulaWires n) : Proof [UnionCounterConservation.formula R F G,
    NetworkFormulaUpper.upper false R a F,NetworkFormulaUpper.upper false R b G]
    [NetworkFormulaUpper.upper false R (a+b) (unionFamily F G)] :=
  SumUpperCertificates.rule (1+2*R) a b (a+b) (Nat.le_refl _) _ _ _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)

def prove {Γ : Context} (R a b : Nat) (F G : FormulaWires n)
    (p : Proof Γ [NetworkFormulaUpper.upper false R a F]) (q : Proof Γ [NetworkFormulaUpper.upper false R b G]) :
    Proof Γ [NetworkFormulaUpper.upper false R (a+b) (unionFamily F G)] :=
  (rule R a b F G).applyUnderThree (under Γ (UnionCounterConservation.prove R F G)) p q

def ruleCoefficient (R : Nat) := 3*(2^R)^10*SumUpperCertificates.proofBudget (1+2*R)

theorem rule_symbols (R a b K : Nat) (F G : FormulaWires n) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (hG : ∀i,(G i).size≤K) :
    (rule R a b F G).symbols≤ruleCoefficient R*K := by
  let M := (2^R)^10*(3*K)
  have h3 : 1≤3*K := by omega
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) h3
  have hF3 (i : Fin n) : (F i).size≤3*K := by have := hF i; omega
  have hG3 (i : Fin n) : (G i).size≤3*K := by have := hG i; omega
  have hs := SumUpperCertificates.rule_symbols (1+2*R) a b (a+b) M (Nat.le_refl _) _ _ _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) hM
    (FiniteNetworkCounting.counter_bounded R (3*K) _ h3 (UnionCounterConservation.union_size K F G hK hF hG))
    (FiniteNetworkCounting.counter_bounded R (3*K) _ h3 (UnionCounterConservation.intersection_size K F G hK hF hG))
    (FiniteNetworkCounting.counter_bounded R (3*K) F h3 hF3) (FiniteNetworkCounting.counter_bounded R (3*K) G h3 hG3)
  change (rule R a b F G).symbols≤_ at hs
  have he (N B K : Nat) : (N*(3*K))*B=(3*N*B)*K := by ac_rfl
  simpa only [M,ruleCoefficient,he] using hs

theorem prove_symbols {Γ : Context} (R a b : Nat) (F G : FormulaWires n)
    (p : Proof Γ [NetworkFormulaUpper.upper false R a F]) (q : Proof Γ [NetworkFormulaUpper.upper false R b G]) :
    (prove R a b F G p q).symbols≤p.symbols+q.symbols+2*(UnionCounterConservation.prove R F G).symbols+
      14*(rule R a b F G).symbols+7*ctxSize Γ := by
  have hu := under_symbols Γ (UnionCounterConservation.prove R F G)
  have hs := Proof.applyUnderThree_symbols_le (rule R a b F G) (under Γ (UnionCounterConservation.prove R F G)) p q
  change (prove R a b F G p q).symbols≤_ at hs
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n (Γ : Context) a b K (F G : FormulaWires n)
    (p : Proof Γ [NetworkFormulaUpper.upper false R a F]) (q : Proof Γ [NetworkFormulaUpper.upper false R b G]),
    1≤K → (∀i,(F i).size≤K) → (∀i,(G i).size≤K) →
      (prove R a b F G p q).symbols≤p.symbols+q.symbols+C*(2^R)^d*(K+ctxSize Γ) := by
  obtain ⟨CE,dE,_hCE,hE⟩ := UnionCounterConservation.polynomial
  have hg : DyadicGrowth.Bound (fun r _ => 2*(CE*(2^r)^dE)+14*ruleCoefficient r+7) := by
    dsimp only [ruleCoefficient,SumUpperCertificates.proofBudget,SumUpperCertificates.formulaBudget,SumUpperCertificates.baseBudget,
      BalancedSumCertificates.comparisonBudget,CountingEquality.truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro R n Γ a b K F G p q hK hF hG
  have he := hE R n K F G hK hF hG
  have hr := rule_symbols R a b K F G hK hF hG
  have hs := prove_symbols R a b F G p q
  have hb : (prove R a b F G p q).symbols≤p.symbols+q.symbols+
      (2*(CE*(2^R)^dE)+14*ruleCoefficient R+7)*(K+ctxSize Γ) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at he hr hs ⊢
    omega
  exact Nat.le_trans hb (Nat.add_le_add_left (Nat.mul_le_mul_right (K+ctxSize Γ) (by simpa only [Nat.add_zero] using hg R 0)) _)
end MlkPsim.LK.UnionUpper
