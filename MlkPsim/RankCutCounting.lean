import MlkPsim.RankCutExhaustion

namespace MlkPsim.LK.RankCutCounting
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant
open RankCutLowerCase (target complementProof)
open RankCutExhaustion (casesFormula)
open HistogramAllSubsetsCertificates (conjunction)
variable {n : Nat}

def caseProof (r : Nat) (hn : n≤2^r) (k : Nat) (hk : k≤n) (z : Nat) (hz : z≤n) (F : Fin n → Formula) :
    Proof [RankCutLowerCounting.condition r z F] [target r k F] :=
  if h : k≤z then RankCutLowerCase.prove r k z hn h (Nat.lt_of_le_of_lt hz (ConstantCounterCanonical.capacity r n hn)) F
  else RankCutUpperCase.prove r k z hn (by omega) hk (Nat.lt_of_le_of_lt hz (ConstantCounterCanonical.capacity r n hn)) F

def certificate (r : Nat) (hn : n≤2^r) (k : Nat) (hk : k≤n) (F : Fin n → Formula) (z : Nat) : CertificateBatch.Certificate :=
  if hz : z≤n then ⟨BalancedCountingCertificates.implies (RankCutLowerCounting.condition r z F) (target r k F),
    (caseProof r hn k hk z hz F).closeImplication⟩
  else ⟨.top,.topR (by simp)⟩

theorem conjunction_congr {α : Type} (F G : α → Formula) (xs : List α) (h : ∀x,x∈xs → F x=G x) :
    conjunction F xs=conjunction G xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [conjunction,conjunction,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem packed_eq (r : Nat) (hn : n≤2^r) (k : Nat) (hk : k≤n) (F : Fin n → Formula) :
    CertificateBatch.packed ((List.range (n+1)).map (certificate r hn k hk F))=
      casesFormula (1+2*r) n (RankCutSyntax.totalZero r F) (target r k F) := by
  rw [HistogramAllSubsetsCertificates.packed_map]
  apply conjunction_congr
  intro z hz
  have h : z≤n := by have := List.mem_range.mp hz; omega
  simp only [certificate,dif_pos h]
  rfl

def casesProof (r : Nat) (hn : n≤2^r) (k : Nat) (hk : k≤n) (F : Fin n → Formula) :
    Proof [] [casesFormula (1+2*r) n (RankCutSyntax.totalZero r F) (target r k F)] :=
  DAG.castProof rfl (by rw [packed_eq]) (CertificateBatch.prove ((List.range (n+1)).map (certificate r hn k hk F)))

def exhaustionRule (r : Nat) (hn : n≤2^r) (k : Nat) (F : Fin n → Formula) :=
  RankCutExhaustion.rule (1+2*r) n (by omega) (ConstantCounterCanonical.capacity r n hn)
    (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F) (FiniteMaskPartition.zero r)
    (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n) (target r k F)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _)

def prove (r : Nat) (hn : n≤2^r) (k : Nat) (hk : k≤n) (F : Fin n → Formula) : Proof [] [target r k F] :=
  (exhaustionRule r hn k F).applyClosedTwo (complementProof r hn F) (casesProof r hn k hk F)

def caseCoefficient (r : Nat) := RankCutLowerCase.coefficient r+RankCutUpperCase.coefficient r
def batchCoefficient (r : Nat) := (2^r+1)*(6*caseCoefficient r)+
  (2^r+2)*((2^r+1)*(6*caseCoefficient r)+2^r+3)
def summaryCoefficient (r : Nat) := (eqBudget (1+2*r)+1)*RankCutLowerCase.wordFactor r
def exhaustionCoefficient (r : Nat) := summaryCoefficient r*RankCutExhaustion.proofBudget (1+2*r) (2^r)
def coefficient (r : Nat) := RankCutLowerCase.complementCoefficient r+batchCoefficient r+6*exhaustionCoefficient r

theorem caseProof_symbols (r k z K : Nat) (hn : n≤2^r) (hk : k≤n) (hz : z≤n) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (caseProof r hn k hk z hz F).symbols≤caseCoefficient r*K := by
  unfold caseProof
  split
  · rename_i h
    exact Nat.le_trans (RankCutLowerCase.prove_symbols r k z K hn h _ F hK hF) (Nat.mul_le_mul_right K (Nat.le_add_right _ _))
  · rename_i h
    exact Nat.le_trans (RankCutUpperCase.prove_symbols r k z K hn (by omega) hk _ F hK hF) (Nat.mul_le_mul_right K (Nat.le_add_left _ _))

theorem certificate_symbols (r k z K : Nat) (hn : n≤2^r) (hk : k≤n) (hz : z≤n) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (certificate r hn k hk F z).proof.symbols≤6*caseCoefficient r*K := by
  have he : certificate r hn k hk F z=⟨BalancedCountingCertificates.implies (RankCutLowerCounting.condition r z F) (target r k F),
      (caseProof r hn k hk z hz F).closeImplication⟩ := dif_pos hz
  calc
    _ = (caseProof r hn k hk z hz F).closeImplication.symbols := congrArg (fun c : CertificateBatch.Certificate => c.proof.symbols) he
    _ ≤ 6*(caseProof r hn k hk z hz F).symbols := GlobalCounting.closeImplication_symbols_le _
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 6 (caseProof_symbols r k z K hn hk hz F hK hF)

theorem casesProof_symbols (r k K : Nat) (hn : n≤2^r) (hk : k≤n) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (casesProof r hn k hk F).symbols≤batchCoefficient r*K := by
  let cs := (List.range (n+1)).map (certificate r hn k hk F)
  have hc (c : CertificateBatch.Certificate) (h : c∈cs) : c.proof.symbols≤6*caseCoefficient r*K := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have hz' := List.mem_range.mp hz
    exact certificate_symbols r k z K hn hk (by omega) F hK hF
  have hs := CertificateBatch.prove_symbols_bounded cs (6*caseCoefficient r*K) (6*caseCoefficient r*K) hc
    (fun c h => Nat.le_trans c.formula_le_symbols (hc c h))
  have hs' : (casesProof r hn k hk F).symbols≤cs.length*(6*caseCoefficient r*K)+(cs.length+1)*(cs.length*(6*caseCoefficient r*K)+cs.length+2) := by
    simpa only [casesProof,DAG.castProof_symbols] using hs
  have hlen : cs.length≤2^r+1 := by simp only [cs,List.length_map,List.length_range]; omega
  have hA := Nat.mul_le_mul_right (6*caseCoefficient r*K) hlen
  have hInside : cs.length*(6*caseCoefficient r*K)+cs.length+2≤
      ((2^r+1)*(6*caseCoefficient r)+2^r+3)*K := by
    have hU : 2^r+3≤(2^r+3)*K := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^r+3) hK
    have hX : cs.length*(6*caseCoefficient r*K)+cs.length+2≤(2^r+1)*(6*caseCoefficient r*K)+(2^r+3)*K := by omega
    exact Nat.le_trans hX (Nat.le_of_eq (by simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]))
  have hM := Nat.mul_le_mul (show cs.length+1≤2^r+2 by omega) hInside
  have hAll := Nat.add_le_add hA hM
  exact Nat.le_trans hs' (by simpa only [batchCoefficient,Nat.add_mul,Nat.mul_assoc] using hAll)

theorem exhaustionRule_symbols (r k K : Nat) (hn : n≤2^r) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (exhaustionRule r hn k F).symbols≤exhaustionCoefficient r*K := by
  let S := RankCutLowerCase.commonInputFactor r*K
  let M := (2^r)^10*S
  let T := summaryCoefficient r*K
  have h2 : 2*K≤S := Nat.mul_le_mul_right K (by unfold RankCutLowerCase.commonInputFactor; omega)
  have hS : 1≤S := by omega
  have hM : 1≤M := by
    exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hS
  have hMT : M≤T := by
    have h := Nat.mul_le_mul_right M (show 1≤eqBudget (1+2*r)+1 by omega)
    simpa only [Nat.one_mul,summaryCoefficient,M,T,S,RankCutLowerCase.wordFactor,Nat.mul_assoc] using h
  have hT : 1≤T := Nat.le_trans hM hMT
  have hInput (i : Fin n) : (F i).size≤S := Nat.le_trans (hF i) (by omega)
  have hNegative (i : Fin n) : (RankCutSyntax.negative F i).size≤S := Nat.le_trans (RankCutSyntax.negative_size K F hK hF i) h2
  have hRank (i : Fin n) : (RankCutSyntax.family r k F i).size≤S :=
    Nat.le_trans (RankCutSyntax.family_size r k K F hK hF i) (Nat.mul_le_mul_right K (by unfold RankCutLowerCase.commonInputFactor; omega))
  have hZ : PairBounded (RankCutSyntax.totalZero r F) M := FiniteNetworkCounting.counter_bounded r S (RankCutSyntax.negative F) hS hNegative
  have hO : PairBounded (FinitePaddedCounting.counter r F) M := FiniteNetworkCounting.counter_bounded r S F hS hInput
  have hQ : PairBounded (FiniteMaskPartition.zero r) M := build_bounded_polynomial r (fun _ => .bot) S hS (fun _ _ => hS)
  have hP : PairBounded (FiniteConstantCounters.positive r n) M := FiniteNetworkCounting.counter_bounded r S (fun _ : Fin n => .top) hS (fun _ => hS)
  have hN : PairBounded (FiniteConstantCounters.negative r n) M :=
    FiniteNetworkCounting.counter_bounded r S (fun _ : Fin n => .neg .top) hS (fun _ => by change 2≤S; omega)
  have hRankCounter : PairBounded (FinitePaddedCounting.counter r (RankCutSyntax.family r k F)) M :=
    FiniteNetworkCounting.counter_bounded r S (RankCutSyntax.family r k F) hS hRank
  have hTarget := pairEq_size (1+2*r) M _ (natPair (1+2*r) (n-k)) hM hRankCounter (natPair_bounded _ _ _ hM)
  have hEq : (10*((1+2*r)+1)+1)*(26^((1+2*r)+1)*M)=eqBudget (1+2*r)*M := by dsimp only [eqBudget]; ac_rfl
  rw [hEq] at hTarget
  have hTargetT : (target r k F).size≤T := by
    apply Nat.le_trans hTarget
    have h := Nat.mul_le_mul_right M (Nat.le_add_right (eqBudget (1+2*r)) 1)
    simpa only [summaryCoefficient,M,T,S,RankCutLowerCase.wordFactor,Nat.mul_assoc] using h
  have grow {p : Pair} (h : PairBounded p M) : PairBounded p T := ⟨fun A hA => Nat.le_trans (h.1 A hA) hMT,fun A hA => Nat.le_trans (h.2 A hA) hMT⟩
  have hs := RankCutExhaustion.rule_symbols (1+2*r) n T (by omega) (ConstantCounterCanonical.capacity r n hn)
    (RankCutSyntax.totalZero r F) (FinitePaddedCounting.counter r F) (FiniteMaskPartition.zero r)
    (FiniteConstantCounters.positive r n) (FiniteConstantCounters.negative r n) (target r k F)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (FiniteConstantCounters.positive_width _ _) (FiniteConstantCounters.negative_width _ _) hT (grow hZ) (grow hO) (grow hQ) (grow hP) (grow hN) hTargetT
  change (exhaustionRule r hn k F).symbols≤_ at hs
  have hh := Nat.mul_le_mul_left T (RankCutExhaustion.proofBudget_mono (1+2*r) n (2^r) hn)
  exact Nat.le_trans hs (Nat.le_trans hh (by dsimp only [exhaustionCoefficient,T]; exact Nat.le_of_eq (by ac_rfl)))

theorem prove_symbols (r k K : Nat) (hn : n≤2^r) (hk : k≤n) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (prove r hn k hk F).symbols≤coefficient r*K := by
  have hc := RankCutLowerCase.complementProof_symbols r K hn F hK hF
  have hb := casesProof_symbols r k K hn hk F hK hF
  have hr := exhaustionRule_symbols r k K hn F hK hF
  have he := (exhaustionRule r hn k F).endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at he
  have hs := Proof.applyClosedTwo_symbols (exhaustionRule r hn k F) (complementProof r hn F) (casesProof r hn k hk F)
  change (prove r hn k hk F).symbols=_ at hs
  unfold coefficient
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega
end MlkPsim.LK.RankCutCounting
