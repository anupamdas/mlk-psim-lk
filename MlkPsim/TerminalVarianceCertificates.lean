import MlkPsim.CenteredVarianceNumeric
import MlkPsim.ClosedConjunction
import MlkPsim.HistogramSummaryPacking
import MlkPsim.SumEqualityWidth

/-! Actual ordinary-LK arithmetic rules, compiled on 6 bounded words before
substitution. The graph-specific proofs of the four checks are explicit inputs;
this module does not claim those representation bridges have been discharged. -/
namespace MlkPsim.LK.TerminalVarianceCertificates
open CarrySave WordArithmetic
open HistogramPoincareCertificates (decode)

def blocks : Nat := 6
def holds (q k : Nat) (x : Nat → Nat) : Bool :=
  if k=0 then decide (x 1≤x 0)
  else if k=1 then decide (x 2+x 4=q^2*x 1)
  else if k=2 then decide (x 3=q*x 1)
  else decide (x 5+(x 3)^2=x 0*x 4)
def check (W q k : Nat) (bs : List Bool) : Bool := holds q k (fun j => decode W j bs)
def post (W q : Nat) (bs : List Bool) : Bool :=
  let x := fun j => decode W j bs
  decide (x 0*x 2+x 5=q^2*x 1*(x 0-x 1))
def pre (W q : Nat) (bs : List Bool) : Bool :=
  (List.range 4).all (fun k => check W q k bs)

theorem valid (W q : Nat) (bs : List Bool) (H : pre W q bs=true) : post W q bs=true := by
  have hh : ∀k, k<4 → check W q k bs=true := by
    simpa only [pre,List.all_eq_true,List.mem_range] using H
  let x := fun j => decode W j bs
  have h0 : x 1≤x 0 := by simpa [check,holds,x] using hh 0 (by decide)
  have h1 : x 2+x 4=q^2*x 1 := by simpa [check,holds,x] using hh 1 (by decide)
  have h2 : x 3=q*x 1 := by simpa [check,holds,x] using hh 2 (by decide)
  have h3 : x 5+(x 3)^2=x 0*x 4 := by simpa [check,holds,x] using hh 3 (by decide)
  apply decide_eq_true
  exact Expander.CenteredVarianceNumeric.terminal (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) q h0 h1 h2 h3

def antecedent (W q : Nat) (a : Word) := ShortSummaryCertificates.formula (blocks*W) a (pre W q)
def consequent (W q : Nat) (a : Word) := ShortSummaryCertificates.formula (blocks*W) a (post W q)
def checkFormula (W q : Nat) (a : Word) (k : Nat) := ShortSummaryCertificates.formula (blocks*W) a (check W q k)
def rule (W q : Nat) (a : Word) : Proof [antecedent W q a] [consequent W q a] :=
  ShortSummaryCertificates.rule (blocks*W) a (pre W q) (post W q) (valid W q)

def assemble (W q : Nat) (a : Word)
    (p : ∀k, k∈List.range 4 → Proof [] [checkFormula W q a k]) : Proof [] [antecedent W q a] :=
  (SummaryConjunctionCertificates.rule (blocks*W) a (check W q) (List.range 4)).applyClosed
    (ClosedConjunction.prove (checkFormula W q a) (List.range 4) p)

def proveFromChecks (W q : Nat) (a : Word)
    (p : ∀k, k∈List.range 4 → Proof [] [checkFormula W q a k]) : Proof [] [consequent W q a] :=
  (rule W q a).applyClosed (assemble W q a p)

theorem rule_symbols (W q K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (rule W q a).symbols≤2^12*(2^(blocks*W))^3*K :=
  ShortSummaryCertificates.rule_symbols _ K a _ _ (valid W q) hK ha

theorem rule_symbols_polynomial (r q K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (rule (1+2*r) q a).symbols≤2^30*(2^r)^36*K := by
  have hh : blocks*(1+2*r)=(12)*r+6 := by unfold blocks; omega
  have H := ShortSummaryCertificates.rule_symbols_affine r 12 6 K a
    (pre (1+2*r) q) (post (1+2*r) q) (valid (1+2*r) q) hK ha
  change (ShortSummaryCertificates.rule (blocks*(1+2*r)) a _ _ _).symbols≤_
  rw [hh]
  exact H

def budget (W K M : Nat) := 25*(M+2)+3*(2^28*(2^(blocks*W))^3*K)+3*(2^12*(2^(blocks*W))^3*K)

theorem proveFromChecks_symbols (W q K M : Nat) (a : Word)
    (p : ∀k, k∈List.range 4 → Proof [] [checkFormula W q a k])
    (hK : 1≤K) (ha : Bounded a K) (hp : ∀k hk, (p k hk).symbols≤M) :
    (proveFromChecks W q a p).symbols≤budget W K M := by
  have hc := ClosedConjunction.prove_symbols (checkFormula W q a) (List.range 4) p M hp
  have hr := SummaryConjunctionCertificates.rule_symbols (blocks*W) K a (check W q) (List.range 4) hK ha
  have h1 := SumEqualityWidth.applyClosed_symbols_le
    (SummaryConjunctionCertificates.rule (blocks*W) a (check W q) (List.range 4))
    (ClosedConjunction.prove (checkFormula W q a) (List.range 4) p)
  have h2 := SumEqualityWidth.applyClosed_symbols_le (rule W q a) (assemble W q a p)
  have ht := rule_symbols W q K a hK ha
  change (assemble W q a p).symbols≤_ at h1
  change (proveFromChecks W q a p).symbols≤_ at h2
  simp only [List.length_range] at hc hr
  simp only [show (2*4+20:Nat)=28 from rfl] at hr
  unfold budget
  omega

/-- No truncation is hidden by the summary encoding: every original word is
recovered exactly, provided its length is at most W. -/
theorem packed_decode (W k : Nat) (p : Nat → Word) (hk : k<blocks) (v : Nat → Bool)
    (hp : (p k).length≤W) :
    decode W k ((pad (blocks*W) (HistogramSummaryPacking.pack W blocks p)).map (fun F => F.beval v))=value v (p k) := by
  rw [HistogramSummaryPacking.pack_pad]
  exact HistogramSummaryPacking.decode_pack W blocks k p hk v hp

theorem check_eval (W q k : Nat) (p : Nat → Word) (v : Nat → Bool)
    (hp : ∀j, j<blocks → (p j).length≤W) :
    (checkFormula W q (HistogramSummaryPacking.pack W blocks p) k).beval v=
      holds q k (fun j => value v (p j)) := by
  simp only [checkFormula,ShortSummaryCertificates.formula_eval,check,holds]
  simp only [packed_decode W 0 p (by decide) v (hp 0 (by decide)),packed_decode W 1 p (by decide) v (hp 1 (by decide)),packed_decode W 2 p (by decide) v (hp 2 (by decide)),packed_decode W 3 p (by decide) v (hp 3 (by decide)),packed_decode W 4 p (by decide) v (hp 4 (by decide)),packed_decode W 5 p (by decide) v (hp 5 (by decide))]

theorem consequent_eval (W q : Nat) (p : Nat → Word) (v : Nat → Bool)
    (hp : ∀k, k<blocks → (p k).length≤W) :
    (consequent W q (HistogramSummaryPacking.pack W blocks p)).beval v=true ↔
      let x := fun k => value v (p k)
      x 0*x 2+x 5=q^2*x 1*(x 0-x 1) := by
  simp only [consequent,ShortSummaryCertificates.formula_eval,post,decide_eq_true_eq]
  simp only [packed_decode W 0 p (by decide) v (hp 0 (by decide)),packed_decode W 1 p (by decide) v (hp 1 (by decide)),packed_decode W 2 p (by decide) v (hp 2 (by decide)),packed_decode W 5 p (by decide) v (hp 5 (by decide))]

theorem budget_polynomial (r K M : Nat) :
    budget (1+2*r) K M≤25*(M+2)+2^48*(2^r)^36*K := by
  have he : (2^(blocks*(1+2*r)))^3=2^18*(2^r)^36 := by
    rw [←Nat.pow_mul,show blocks*(1+2*r)*3=18+r*36 by unfold blocks; omega,Nat.pow_add,Nat.pow_mul]
  unfold budget
  rw [he]
  have hc : 3*2^28+3*2^12≤(2^30:Nat) := by decide
  have H := Nat.mul_le_mul_right (2^18*(2^r)^36*K) hc
  have hx : 2^48=2^30*2^18 := by decide
  rw [hx]
  simp only [Nat.add_mul,Nat.mul_assoc] at H ⊢
  omega

theorem proveFromChecks_symbols_polynomial (r q K M : Nat) (a : Word)
    (p : ∀k, k∈List.range 4 → Proof [] [checkFormula (1+2*r) q a k])
    (hK : 1≤K) (ha : Bounded a K) (hp : ∀k hk, (p k hk).symbols≤M) :
    (proveFromChecks (1+2*r) q a p).symbols≤25*(M+2)+2^48*(2^r)^36*K :=
  Nat.le_trans (proveFromChecks_symbols (1+2*r) q K M a p hK ha hp) (budget_polynomial r K M)

end MlkPsim.LK.TerminalVarianceCertificates
