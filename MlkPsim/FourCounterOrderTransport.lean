import MlkPsim.SplitOrderTransport
import MlkPsim.HistogramPairProxy
import MlkPsim.LKCertificateBatch

/-! Replace four counters inside a sum inequality, preserving the individual
comparison widths. The rule branches on eight short counter pairs only. -/
namespace MlkPsim.LK.FourCounterOrderTransport
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open SplitOrderTransport

def premise (A : Nat) (e : Nat → Nat) (p : Nat → Pair) : Formula :=
  .conj (pairEq (e 0) (p 0) (p 4)) (.conj (pairEq (e 1) (p 1) (p 5))
    (.conj (pairEq (e 2) (p 2) (p 6)) (.conj (pairEq (e 3) (p 3) (p 7))
      (.conj (sumLe A (p 0) (p 1) (p 2) (p 3)) .top))))
def conclusion (U : Nat) (p : Nat → Pair) := sumLe U (p 4) (p 5) (p 6) (p 7)
def formula (A U : Nat) (e : Nat → Nat) (p : Nat → Pair) := implies (premise A e p) (conclusion U p)
structure Widths (A U : Nat) (e : Nat → Nat) (p : Nat → Pair) : Prop where
  all : ∀k, PairWidth (p k) U
  source : ∀k, k<4 → PairWidth (p k) A
  eqSource : ∀k, k<4 → PairWidth (p k) (e k)
  target : ∀k, k<4 → PairWidth (p (k+4)) (e k)

theorem valid (A U : Nat) (e : Nat → Nat) (p : Nat → Pair) (hp : Widths A U e p) (b : Nat → Bool) :
    (formula A U e p).beval b=true := by
  have hm : (premise A e p).beval b=true → (conclusion U p).beval b=true := by
    intro h
    simp only [premise,Formula.beval,Bool.and_eq_true] at h
    have h0 := (pairEq_eval (e 0) _ _ b (hp.eqSource 0 (by decide)) (hp.target 0 (by decide))).mp h.1
    have h1 := (pairEq_eval (e 1) _ _ b (hp.eqSource 1 (by decide)) (hp.target 1 (by decide))).mp h.2.1
    have h2 := (pairEq_eval (e 2) _ _ b (hp.eqSource 2 (by decide)) (hp.target 2 (by decide))).mp h.2.2.1
    have h3 := (pairEq_eval (e 3) _ _ b (hp.eqSource 3 (by decide)) (hp.target 3 (by decide))).mp h.2.2.2.1
    have hi := (sumLe_eval A _ _ _ _ b (hp.source 0 (by decide)) (hp.source 1 (by decide))
      (hp.source 2 (by decide)) (hp.source 3 (by decide))).mp h.2.2.2.2.1
    apply (sumLe_eval U _ _ _ _ b (hp.all 4) (hp.all 5) (hp.all 6) (hp.all 7)).mpr
    change pairValue b (p 0)=pairValue b (p 4) at h0
    change pairValue b (p 1)=pairValue b (p 5) at h1
    change pairValue b (p 2)=pairValue b (p 6) at h2
    change pairValue b (p 3)=pairValue b (p 7) at h3
    omega
  cases h : (premise A e p).beval b <;> simp_all [formula,implies,Formula.beval]

theorem formula_subst (σ : Nat → Formula) (A U : Nat) (e : Nat → Nat) (p : Nat → Pair) :
    (formula A U e p).subst σ=formula A U e (fun k => substPair σ (p k)) := by
  simp only [formula,premise,conclusion,implies,Formula.subst,pairEq_subst,sumLe_subst]
theorem formula_atoms (P : Nat → Prop) (A U : Nat) (e : Nat → Nat) (p : Nat → Pair)
    (ha : ∀k, k<8 → PairAtoms P (p k)) : (formula A U e p).AllAtoms P := by
  exact ⟨⟨pairEq_atoms _ _ _ _ (ha 0 (by decide)) (ha 4 (by decide)),
    pairEq_atoms _ _ _ _ (ha 1 (by decide)) (ha 5 (by decide)),
    pairEq_atoms _ _ _ _ (ha 2 (by decide)) (ha 6 (by decide)),
    pairEq_atoms _ _ _ _ (ha 3 (by decide)) (ha 7 (by decide)),
    sumLe_atoms _ _ _ _ _ _ (ha 0 (by decide)) (ha 1 (by decide)) (ha 2 (by decide)) (ha 3 (by decide)),trivial⟩,
    sumLe_atoms _ _ _ _ _ _ (ha 4 (by decide)) (ha 5 (by decide)) (ha 6 (by decide)) (ha 7 (by decide))⟩

def proxy (U : Nat) (p : Nat → Pair) := HistogramPairProxy.proxy U p

theorem proxy_widths (A U : Nat) (e : Nat → Nat) (p : Nat → Pair) (hp : Widths A U e p) :
    Widths A U e (proxy U p) :=
  ⟨fun k => HistogramPairProxy.width U U p k (hp.all k),
    fun k hk => HistogramPairProxy.width U A p k (hp.source k hk),
    fun k hk => HistogramPairProxy.width U (e k) p k (hp.eqSource k hk),
    fun k hk => HistogramPairProxy.width U (e k) p (k+4) (hp.target k hk)⟩
def templateProof (A U : Nat) (e : Nat → Nat) (p : Nat → Pair) (hp : Widths A U e p) :
    Proof [] [formula A U e (proxy U p)] :=
  tautology _ (16*U) (formula_atoms _ A U e _ (fun k hk => HistogramPairProxy.atoms U 8 p k hk (hp.all k)))
    (valid A U e _ (proxy_widths A U e p hp))
def closed (A U : Nat) (e : Nat → Nat) (p : Nat → Pair) (hp : Widths A U e p) : Proof [] [formula A U e p] :=
  DAG.castProof rfl (by simp only [List.map_cons,List.map_nil,formula_subst,proxy,HistogramPairProxy.subst_all U p hp.all])
    ((templateProof A U e p hp).subst (blockSubst U (HistogramPairProxy.inputs p)))
def rule (A U : Nat) (e : Nat → Nat) (p : Nat → Pair) (hp : Widths A U e p) :
    Proof [premise A e p] [conclusion U p] := useImp _ _ (closed A U e p hp)

def formulaBudget (U : Nat) := (120*(U+2)+24)*26^(2*U+3)
theorem formula_size (A U : Nat) (e : Nat → Nat) (p : Nat → Pair)
    (hA : A≤U) (he : ∀k, k<4 → e k≤U) (hb : ∀k, PairBounded (p k) 1) :
    (formula A U e p).size≤formulaBudget U := by
  let B := (15*(U+2)+1)*26^(2*U+3)
  have hp : 1≤26^(2*U+3) := Nat.pow_pos (by decide)
  have eq (i : Nat) (hi : i<4) : (pairEq (e i) (p i) (p (i+4))).size≤B := by
    have h := pairEq_size (e i) 1 (p i) (p (i+4)) (by decide) (hb i) (hb (i+4))
    have hh := Nat.mul_le_mul (show 10*(e i+1)+1≤15*(U+2)+1 by have := he i hi; omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (show e i+1≤2*U+3 by have := he i hi; omega))
    exact Nat.le_trans (by simpa only [eqBudget,Nat.mul_one] using h) hh
  have lo := sumLe_size A 1 (p 0) (p 1) (p 2) (p 3) (by decide) (hb 0) (hb 1) (hb 2) (hb 3)
  have hi := sumLe_size U 1 (p 4) (p 5) (p 6) (p 7) (by decide) (hb 4) (hb 5) (hb 6) (hb 7)
  have hb0 := Nat.mul_le_mul (show 15*(A+2)+1≤15*(U+2)+1 by omega)
    (Nat.pow_le_pow_right (by decide : 1≤26) (show 2*A+3≤2*U+3 by omega))
  have hlo : (sumLe A (p 0) (p 1) (p 2) (p 3)).size≤B := Nat.le_trans (by simpa only [Nat.mul_one] using lo) hb0
  have h0 := eq 0 (by decide); have h1 := eq 1 (by decide); have h2 := eq 2 (by decide); have h3 := eq 3 (by decide)
  simp only [Nat.mul_one] at hi
  have hB : 6*B+8≤formulaBudget U := by
    calc
      _ ≤6*B+8*26^(2*U+3) := by omega
      _ =(6*(15*(U+2)+1)+8)*26^(2*U+3) := by simp only [B,Nat.add_mul,Nat.mul_assoc]
      _ ≤_ := Nat.mul_le_mul_right _ (show 6*(15*(U+2)+1)+8≤120*(U+2)+24 by omega)
  change (pairEq (e 0) (p 0) (p 4)).size≤B at h0
  change (pairEq (e 1) (p 1) (p 5)).size≤B at h1
  change (pairEq (e 2) (p 2) (p 6)).size≤B at h2
  change (pairEq (e 3) (p 3) (p 7)).size≤B at h3
  change (sumLe U (p 4) (p 5) (p 6) (p 7)).size≤B at hi
  simp only [formula,premise,conclusion,implies,Formula.size]
  change _≤formulaBudget U
  omega

def proofBudget (U : Nat) := truthBudget (16*U) (formulaBudget U)+12*formulaBudget U

theorem rule_symbols (A U K : Nat) (e : Nat → Nat) (p : Nat → Pair) (hp : Widths A U e p)
    (hA : A≤U) (he : ∀k, k<4 → e k≤U) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule A U e p hp).symbols≤proofBudget U*K := by
  have hs := formula_size A U e (proxy U p) hA he (fun k => HistogramPairProxy.bounded U p k)
  have ht := tautology_symbols _ _ _ (formula_atoms _ A U e _ (fun k hk => HistogramPairProxy.atoms U 8 p k hk (hp.all k)))
    (valid A U e _ (proxy_widths A U e p hp)) hs
  change (templateProof A U e p hp).symbols≤truthBudget (16*U) (formulaBudget U) at ht
  have hc := Proof.subst_symbols_le (blockSubst U (HistogramPairProxy.inputs p)) K hK (HistogramPairProxy.substitution_bounded U K p hK hb) (templateProof A U e p hp)
  have hm := Nat.mul_le_mul_left K ht
  have hcs : (closed A U e p hp).symbols≤truthBudget (16*U) (formulaBudget U)*K := by
    simp only [closed,DAG.castProof_symbols]
    simpa only [Nat.mul_comm] using Nat.le_trans hc hm
  have hf := Formula.subst_size_le (blockSubst U (HistogramPairProxy.inputs p)) K hK (HistogramPairProxy.substitution_bounded U K p hK hb) (formula A U e (proxy U p))
  rw [formula_subst,proxy,HistogramPairProxy.subst_all U p hp.all] at hf
  have hfs := Nat.le_trans hf (Nat.mul_le_mul_left K hs)
  have hu := useImp_symbols (premise A e p) (conclusion U p) (closed A U e p hp)
  change (rule A U e p hp).symbols≤_ at hu
  simp only [formula,implies,Formula.size] at hfs
  have hl : (premise A e p).size+(conclusion U p).size+1≤formulaBudget U*K := by
    have hfs' : (premise A e p).size+1+(conclusion U p).size+1≤formulaBudget U*K := by
      simpa only [Nat.mul_comm] using hfs
    omega
  have hscale := Nat.mul_le_mul_left 12 hl
  unfold proofBudget
  rw [Nat.add_mul]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at hscale ⊢
  omega
theorem formulaBudget_polynomial (R : Nat) : formulaBudget (1+2*R)≤2^35*(2^R)^21 := by
  have hl : 120*((1+2*R)+2)+24≤2^10*(2^R) := by
    have h := GlobalConservationBounds.linear_bound R 240 384
    omega
  have hp : 26^(2*(1+2*R)+3)≤2^25*(2^R)^20 := by
    simpa only [show 2*(1+2*R)+3=4*R+5 by omega] using GlobalConservationBounds.pow26_affine R 4 5
  have he : (2^10*(2^R))*(2^25*(2^R)^20)=2^35*(2^R)^21 := by
    rw [show (35:Nat)=10+25 from rfl,show (21:Nat)=1+20 from rfl,Nat.pow_add,Nat.pow_add,Nat.pow_one]
    ac_rfl
  simpa only [formulaBudget,he] using Nat.mul_le_mul hl hp

theorem proofBudget_polynomial (R : Nat) : proofBudget (1+2*R)≤2^90*(2^R)^74 := by
  have he : 2^(16*(1+2*R))=2^16*(2^R)^32 := by
    rw [←Nat.pow_mul,←Nat.pow_add]; congr 1; omega
  have hl : 16*(1+2*R)+2≤50*(2^R) := by
    have := GlobalConservationBounds.linear_bound R 32 18
    omega
  have hw : 16*(1+2*R)+2≤2^35*(2^R)^21 := Nat.le_trans hl
    (Nat.mul_le_mul (by decide) (Nat.le_pow (by decide)))
  have ht := GlobalConservationBounds.truthCost_polynomial (16*(1+2*R)) (formulaBudget (1+2*R))
    (2^R) 16 32 35 21 (Nat.pow_pos (Nat.two_pow_pos R)) (Nat.le_of_eq he) (formulaBudget_polynomial R) hw
  change GlobalConservationBounds.truthCost (16*(1+2*R)) (formulaBudget (1+2*R))≤2^89*(2^R)^74 at ht
  have hf := Nat.le_trans (formulaBudget_polynomial R)
    (Nat.mul_le_mul_left (2^35) (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 21≤74)))
  have hc := Nat.mul_le_mul_right ((2^R)^74) (by decide : 2^89+12*2^35≤2^90)
  unfold proofBudget truthBudget
  unfold GlobalConservationBounds.truthCost at ht
  omega
end MlkPsim.LK.FourCounterOrderTransport
