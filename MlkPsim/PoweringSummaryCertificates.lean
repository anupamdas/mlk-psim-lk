import MlkPsim.PoweringSummaryNumeric
import MlkPsim.HistogramPoincareCertificates

/-! A direct LK rule for the finite numeric powering argument. The three
initial blocks are n, cut size and powered boundary; next come T+1 variance
blocks and T energy blocks, where T=4*C. -/
namespace MlkPsim.LK.PoweringSummaryCertificates
open CarrySave WordArithmetic
open HistogramPoincareCertificates (decode)

def steps (C : Nat) : Nat := 4*C
def blocks (C : Nat) : Nat := 4+2*steps C
def V (W : Nat) (bs : List Bool) (i : Nat) : Nat := decode W (3+i) bs
def E (W C : Nat) (bs : List Bool) (i : Nat) : Nat := decode W (4+steps C+i) bs

def premise (W d C : Nat) (bs : List Bool) : Bool :=
  let n := decode W 0 bs
  let s := decode W 1 bs
  let B := decode W 2 bs
  decide (2*s≤n) && decide (V W bs 0=s*(n-s)) &&
    decide (n*B+V W bs (steps C)=(2*d)^(2*steps C)*s*(n-s)) &&
      (List.range (steps C)).all (fun i =>
        decide (d*V W bs i≤C*n*E W C bs i) &&
        decide (V W bs (i+1)+n*d*E W C bs i≤(2*d)^2*V W bs i))

def conclusion (W d C : Nat) (bs : List Bool) : Bool :=
  decide ((2*d)^(2*steps C)*decode W 1 bs≤4*decode W 2 bs)

theorem valid (W d C : Nat) (hC : 1≤C) (bs : List Bool)
    (H : premise W d C bs=true) : conclusion W d C bs=true := by
  simp only [premise,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at H
  apply decide_eq_true
  exact Expander.PoweringSummaryNumeric.expansion _ d C _ _ (V W bs) (E W C bs)
    hC H.1.1.1 H.1.1.2 H.1.2 (fun i hi => (H.2 i hi).1) (fun i hi => (H.2 i hi).2)

def antecedent (W d C : Nat) (input : Word) : Formula :=
  ShortSummaryCertificates.formula (blocks C*W) input (premise W d C)
def consequent (W d C : Nat) (input : Word) : Formula :=
  ShortSummaryCertificates.formula (blocks C*W) input (conclusion W d C)

def prove (W d C : Nat) (hC : 1≤C) (input : Word) :
    Proof [antecedent W d C input] [consequent W d C input] :=
  ShortSummaryCertificates.rule (blocks C*W) input (premise W d C)
    (conclusion W d C) (valid W d C hC)

theorem antecedent_eval (W d C : Nat) (input : Word) (v : Nat → Bool) :
    (antecedent W d C input).beval v=
      premise W d C ((pad (blocks C*W) input).map (fun F => F.beval v)) :=
  ShortSummaryCertificates.formula_eval _ _ _ _

theorem consequent_eval (W d C : Nat) (input : Word) (v : Nat → Bool) :
    (consequent W d C input).beval v=true ↔
      let bs := (pad (blocks C*W) input).map (fun F => F.beval v)
      (2*d)^(2*steps C)*decode W 1 bs≤4*decode W 2 bs := by
  simp only [consequent,ShortSummaryCertificates.formula_eval,conclusion,decide_eq_true_eq]

theorem prove_symbols_polynomial (r d C K : Nat) (hC : 1≤C) (input : Word)
    (hK : 1≤K) (hi : Bounded input K) :
    (prove (1+2*r) d C hC input).symbols≤
      2^(12+3*blocks C)*(2^r)^(6*blocks C)*K := by
  have hh : blocks C*(1+2*r)=(2*blocks C)*r+blocks C := by
    rw [Nat.mul_add,Nat.mul_one]
    ac_rfl
  have H := ShortSummaryCertificates.rule_symbols_affine r (2*blocks C) (blocks C) K input
    (premise (1+2*r) d C) (conclusion (1+2*r) d C) (valid (1+2*r) d C hC) hK hi
  have h6 : 3*(2*blocks C)=6*blocks C := by omega
  change (ShortSummaryCertificates.rule (blocks C*(1+2*r)) input _ _ _).symbols≤_
  rw [hh]
  simpa only [h6] using H

end MlkPsim.LK.PoweringSummaryCertificates
