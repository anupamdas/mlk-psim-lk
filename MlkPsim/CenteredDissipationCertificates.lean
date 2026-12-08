import MlkPsim.CenteredVarianceNumeric
import MlkPsim.ClosedConjunction
import MlkPsim.HistogramSummaryPacking
import MlkPsim.SumEqualityWidth

/-! Actual ordinary-LK arithmetic rules, compiled on 8 bounded words before
substitution. The graph-specific proofs of the four checks are explicit inputs;
this module does not claim those representation bridges have been discharged. -/
namespace MlkPsim.LK.CenteredDissipationCertificates
open CarrySave WordArithmetic
open HistogramPoincareCertificates (decode)

def blocks : Nat := 8
def holds (d k : Nat) (x : Nat → Nat) : Bool :=
  if k=0 then decide (x 5+(x 1)^2=x 0*x 3)
  else if k=1 then decide (x 6+(x 2)^2=x 0*x 4)
  else if k=2 then decide (x 2=2*d*x 1)
  else decide (x 4+d*x 7≤(2*d)^2*x 3)
def check (W d k : Nat) (bs : List Bool) : Bool := holds d k (fun j => decode W j bs)
def post (W d : Nat) (bs : List Bool) : Bool :=
  let x := fun j => decode W j bs
  decide (x 6+x 0*d*x 7≤(2*d)^2*x 5)
def pre (W d : Nat) (bs : List Bool) : Bool :=
  (List.range 4).all (fun k => check W d k bs)

theorem valid (W d : Nat) (bs : List Bool) (H : pre W d bs=true) : post W d bs=true := by
  have hh : ∀k, k<4 → check W d k bs=true := by
    simpa only [pre,List.all_eq_true,List.mem_range] using H
  let x := fun j => decode W j bs
  have h0 : x 5+(x 1)^2=x 0*x 3 := by simpa [check,holds,x] using hh 0 (by decide)
  have h1 : x 6+(x 2)^2=x 0*x 4 := by simpa [check,holds,x] using hh 1 (by decide)
  have h2 : x 2=2*d*x 1 := by simpa [check,holds,x] using hh 2 (by decide)
  have h3 : x 4+d*x 7≤(2*d)^2*x 3 := by simpa [check,holds,x] using hh 3 (by decide)
  apply decide_eq_true
  exact Expander.CenteredVarianceNumeric.dissipation (x 0) d (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) h0 h1 h2 h3

def antecedent (W d : Nat) (a : Word) := ShortSummaryCertificates.formula (blocks*W) a (pre W d)
def consequent (W d : Nat) (a : Word) := ShortSummaryCertificates.formula (blocks*W) a (post W d)
def checkFormula (W d : Nat) (a : Word) (k : Nat) := ShortSummaryCertificates.formula (blocks*W) a (check W d k)
def rule (W d : Nat) (a : Word) : Proof [antecedent W d a] [consequent W d a] :=
  ShortSummaryCertificates.rule (blocks*W) a (pre W d) (post W d) (valid W d)

def assemble (W d : Nat) (a : Word)
    (p : ∀k, k∈List.range 4 → Proof [] [checkFormula W d a k]) : Proof [] [antecedent W d a] :=
  (SummaryConjunctionCertificates.rule (blocks*W) a (check W d) (List.range 4)).applyClosed
    (ClosedConjunction.prove (checkFormula W d a) (List.range 4) p)

def proveFromChecks (W d : Nat) (a : Word)
    (p : ∀k, k∈List.range 4 → Proof [] [checkFormula W d a k]) : Proof [] [consequent W d a] :=
  (rule W d a).applyClosed (assemble W d a p)

theorem rule_symbols (W d K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (rule W d a).symbols≤2^12*(2^(blocks*W))^3*K :=
  ShortSummaryCertificates.rule_symbols _ K a _ _ (valid W d) hK ha

theorem rule_symbols_polynomial (r d K : Nat) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (rule (1+2*r) d a).symbols≤2^36*(2^r)^48*K := by
  have hh : blocks*(1+2*r)=(16)*r+8 := by unfold blocks; omega
  have H := ShortSummaryCertificates.rule_symbols_affine r 16 8 K a
    (pre (1+2*r) d) (post (1+2*r) d) (valid (1+2*r) d) hK ha
  change (ShortSummaryCertificates.rule (blocks*(1+2*r)) a _ _ _).symbols≤_
  rw [hh]
  exact H

def budget (W K M : Nat) := 25*(M+2)+3*(2^28*(2^(blocks*W))^3*K)+3*(2^12*(2^(blocks*W))^3*K)

theorem proveFromChecks_symbols (W d K M : Nat) (a : Word)
    (p : ∀k, k∈List.range 4 → Proof [] [checkFormula W d a k])
    (hK : 1≤K) (ha : Bounded a K) (hp : ∀k hk, (p k hk).symbols≤M) :
    (proveFromChecks W d a p).symbols≤budget W K M := by
  have hc := ClosedConjunction.prove_symbols (checkFormula W d a) (List.range 4) p M hp
  have hr := SummaryConjunctionCertificates.rule_symbols (blocks*W) K a (check W d) (List.range 4) hK ha
  have h1 := SumEqualityWidth.applyClosed_symbols_le
    (SummaryConjunctionCertificates.rule (blocks*W) a (check W d) (List.range 4))
    (ClosedConjunction.prove (checkFormula W d a) (List.range 4) p)
  have h2 := SumEqualityWidth.applyClosed_symbols_le (rule W d a) (assemble W d a p)
  have ht := rule_symbols W d K a hK ha
  change (assemble W d a p).symbols≤_ at h1
  change (proveFromChecks W d a p).symbols≤_ at h2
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

theorem check_eval (W d k : Nat) (p : Nat → Word) (v : Nat → Bool)
    (hp : ∀j, j<blocks → (p j).length≤W) :
    (checkFormula W d (HistogramSummaryPacking.pack W blocks p) k).beval v=
      holds d k (fun j => value v (p j)) := by
  simp only [checkFormula,ShortSummaryCertificates.formula_eval,check,holds]
  simp only [packed_decode W 0 p (by decide) v (hp 0 (by decide)),packed_decode W 1 p (by decide) v (hp 1 (by decide)),packed_decode W 2 p (by decide) v (hp 2 (by decide)),packed_decode W 3 p (by decide) v (hp 3 (by decide)),packed_decode W 4 p (by decide) v (hp 4 (by decide)),packed_decode W 5 p (by decide) v (hp 5 (by decide)),packed_decode W 6 p (by decide) v (hp 6 (by decide)),packed_decode W 7 p (by decide) v (hp 7 (by decide))]

theorem consequent_eval (W d : Nat) (p : Nat → Word) (v : Nat → Bool)
    (hp : ∀k, k<blocks → (p k).length≤W) :
    (consequent W d (HistogramSummaryPacking.pack W blocks p)).beval v=true ↔
      let x := fun k => value v (p k)
      x 6+x 0*d*x 7≤(2*d)^2*x 5 := by
  simp only [consequent,ShortSummaryCertificates.formula_eval,post,decide_eq_true_eq]
  simp only [packed_decode W 0 p (by decide) v (hp 0 (by decide)),packed_decode W 5 p (by decide) v (hp 5 (by decide)),packed_decode W 6 p (by decide) v (hp 6 (by decide)),packed_decode W 7 p (by decide) v (hp 7 (by decide))]

theorem budget_polynomial (r K M : Nat) :
    budget (1+2*r) K M≤25*(M+2)+2^54*(2^r)^48*K := by
  have he : (2^(blocks*(1+2*r)))^3=2^24*(2^r)^48 := by
    rw [←Nat.pow_mul,show blocks*(1+2*r)*3=24+r*48 by unfold blocks; omega,Nat.pow_add,Nat.pow_mul]
  unfold budget
  rw [he]
  have hc : 3*2^28+3*2^12≤(2^30:Nat) := by decide
  have H := Nat.mul_le_mul_right (2^24*(2^r)^48*K) hc
  have hx : 2^54=2^30*2^24 := by decide
  rw [hx]
  simp only [Nat.add_mul,Nat.mul_assoc] at H ⊢
  omega

theorem proveFromChecks_symbols_polynomial (r d K M : Nat) (a : Word)
    (p : ∀k, k∈List.range 4 → Proof [] [checkFormula (1+2*r) d a k])
    (hK : 1≤K) (ha : Bounded a K) (hp : ∀k hk, (p k hk).symbols≤M) :
    (proveFromChecks (1+2*r) d a p).symbols≤25*(M+2)+2^54*(2^r)^48*K :=
  Nat.le_trans (proveFromChecks_symbols (1+2*r) d K M a p hK ha hp) (budget_polynomial r K M)

end MlkPsim.LK.CenteredDissipationCertificates
