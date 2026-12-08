import MlkPsim.RankCaseElimination

namespace MlkPsim.LK.RankCaseElimination
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates
variable {n : Nat}

theorem rule_symbols (R K S : Nat) (hn : n≤2^R) (F : FormulaWires n) (A : Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) (hA : A.size≤S) :
    (rule R hn F A).symbols≤((2^R)^10*(2*K)+S+1)*RankCutExhaustion.proofBudget (1+2*R) n := by
  let B := (2^R)^10*(2*K)
  let M := B+S+1
  have h2 : 1≤2*K := by omega
  have hB : 1≤B := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) h2
  have hM : 1≤M := by dsimp only [M]; omega
  have hBM : B≤M := by dsimp only [M]; omega
  have grow {p : Pair} (h : PairBounded p B) : PairBounded p M :=
    ⟨fun X hX => Nat.le_trans (h.1 X hX) hBM,fun X hX => Nat.le_trans (h.2 X hX) hBM⟩
  have hInput (i) : (F i).size≤2*K := by have h := hF i; omega
  have hNeg (i) : (RankCutSyntax.negative F i).size≤2*K := RankCutSyntax.negative_size K F hK hF i
  have hZ := grow (FiniteNetworkCounting.counter_bounded R (2*K) (RankCutSyntax.negative F) h2 hNeg)
  have hO := grow (FiniteNetworkCounting.counter_bounded R (2*K) F h2 hInput)
  have hQ := grow (build_bounded_polynomial R (fun _ => .bot) (2*K) h2 (fun _ _ => h2))
  have hP := grow (FiniteNetworkCounting.counter_bounded R (2*K) (fun _ : Fin n => .top) h2 (fun _ => h2))
  have hN := grow (FiniteNetworkCounting.counter_bounded R (2*K) (fun _ : Fin n => .neg .top) h2 (fun _ => by change 2≤2*K; omega))
  exact RankCutExhaustion.rule_symbols (1+2*R) n M (by omega) (ConstantCounterCanonical.capacity R n hn)
    (RankCutSyntax.totalZero R F) (FinitePaddedCounting.counter R F) (FiniteMaskPartition.zero R)
    (FiniteConstantCounters.positive R n) (FiniteConstantCounters.negative R n) A
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _) hM hZ hO hQ hP hN (by dsimp only [M]; omega)

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R n (hn : n≤2^R) K P (F : FormulaWires n) (A : Formula)
    (p : ∀k,k≤n → Proof [RankCutLowerCounting.condition R k F] [A]),
    1≤K → (∀i,(F i).size≤K) → (∀k hk,(p k hk).symbols≤P) →
      (prove R hn F A p).symbols≤C*(2^R)^d*(K+P+1) := by
  obtain ⟨CE,dE,_hCE,hExhaustion⟩ := RankCutExhaustion.budget_polynomial
  have hg : DyadicGrowth.Bound (fun R _ => RankCutLowerCase.complementCoefficient R+8*(2^R+2)^2+
      6*(CE*(2^R)^dE*(2*(2^R)^10+1))) := by
    dsimp only [RankCutLowerCase.complementCoefficient,RankCutLowerCase.partitionCoefficient,
      ConstantCounterCanonical.proofBudget,ConstantCounterCanonical.formulaBudget,ConstantCounterCanonical.bitBound,
      OccurrenceTailInvariant.thresholdBudget,transBudget,transFormulaBudget,sumBudget,eqBudget,truthBudget]
    dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro R n hn K P F A p hK hF hp
  let S := K+P+1
  have hS : 1≤S := by dsimp only [S]; omega
  have hKS : K≤S := by dsimp only [S]; omega
  have hPS : P≤S := by dsimp only [S]; omega
  have hA : A.size≤P := by
    have hs := (p 0 (Nat.zero_le _)).endSize_le_symbols
    have hc := hp 0 (Nat.zero_le _)
    simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
    omega
  have hRule := rule_symbols R K P hn F A hK hF hA
  have hBudget := hExhaustion R n hn
  have hDouble (X K : Nat) : X*(2*K)=(2*X)*K := by ac_rfl
  have hM : (2^R)^10*(2*K)+P+1≤(2*(2^R)^10+1)*S := by
    have hBase := Nat.mul_le_mul_left (2*(2^R)^10) hKS
    have hRest : P+1≤S := by dsimp only [S]; omega
    have hs := Nat.add_le_add hBase hRest
    simpa only [hDouble,Nat.add_assoc,Nat.add_mul,Nat.one_mul] using hs
  have hRuleCost := Nat.le_trans hRule (Nat.mul_le_mul hM hBudget)
  have hReorder (X A S : Nat) : (X*S)*A=(A*X)*S := by ac_rfl
  rw [hReorder] at hRuleCost
  have hCases := casesProof_symbols R P F A p hp
  have hLen := Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) 2
  have hInside : 6*P+2≤8*S := by omega
  have hCasesCost := Nat.le_trans hCases (Nat.mul_le_mul hLen hInside)
  have hEight (X S : Nat) : X*(8*S)=(8*X)*S := by ac_rfl
  rw [hEight] at hCasesCost
  have hComp := RankCutLowerCase.complementProof_symbols R K hn F hK hF
  have hCompCost := Nat.le_trans hComp (Nat.mul_le_mul_left (RankCutLowerCase.complementCoefficient R) hKS)
  have hs := PermutationCounting.applyClosedTwo_symbols_le (rule R hn F A) (RankCutLowerCase.complementProof R hn F) (casesProof R F A p)
  change (prove R hn F A p).symbols≤_ at hs
  have hb : (prove R hn F A p).symbols≤(RankCutLowerCase.complementCoefficient R+8*(2^R+2)^2+
      6*(CE*(2^R)^dE*(2*(2^R)^10+1)))*S := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hRuleCost hCasesCost hCompCost hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right S (by simpa only [Nat.add_zero] using hg R 0))
end MlkPsim.LK.RankCaseElimination
