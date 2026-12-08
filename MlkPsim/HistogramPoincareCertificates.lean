import MlkPsim.WeightedHistogramPoincare
import MlkPsim.SeedSubsetCounting
import MlkPsim.ShortSummaryCertificates

/-! A polynomial ordinary-LK numeric Poincare rule on short histogram
words. Its premises explicitly test symmetry, marginals and every label
subset's small-cut inequality. No semantic graph premise is imported. -/
namespace MlkPsim.LK.HistogramPoincareCertificates
open CarrySave WordArithmetic BoundedMultiplication
open Expander Expander.WeightedHistogram Network.Counting

def regularB {m : Nat} (d : Nat) (h : Fin m → Nat) (e : Fin m → Fin m → Nat) : Bool :=
  (List.finRange m).all (fun i =>
    ((List.finRange m).all (fun j => decide (e i j=e j i))) && decide (sum (e i)=d*h i))

theorem regularB_iff {m : Nat} (d : Nat) (h : Fin m → Nat) (e : Fin m → Fin m → Nat) :
    regularB d h e=true ↔ Regular d h e := by
  simp only [regularB,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,Regular]
  constructor
  · intro H; exact ⟨fun i j => (H i (by simp [List.finRange,List.mem_ofFn])).1 j (by simp [List.finRange,List.mem_ofFn]),fun i => (H i (by simp [List.finRange,List.mem_ofFn])).2⟩
  · rintro ⟨H,R⟩ i _; exact ⟨fun j _ => H i j,R i⟩

def expandsB {m : Nat} (d a : Nat) (h : Fin m → Nat) (e : Fin m → Fin m → Nat) : Bool :=
  (SeedSubsetCounting.subsets (fun _ : Fin m => true)).all (fun S =>
    decide (2*mass h S≤sum h → d*mass h S≤a*boundary e S))

theorem expandsB_iff {m : Nat} (d a : Nat) (h : Fin m → Nat) (e : Fin m → Fin m → Nat) :
    expandsB d a h e=true ↔ Expands d a h e := by
  have hall (S : Fin m → Bool) : S∈SeedSubsetCounting.subsets (fun _ => true) :=
    (SeedSubsetCounting.mem_subsets_iff _ _).mpr
      ((SeedSubsetCounting.within_iff _ _).mpr (fun _ _ => rfl))
  simp only [expandsB,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro H S; exact H S (hall S)
  · intro H S _; exact H S

def decode (W k : Nat) (bs : List Bool) : Nat := bitsValue ((bs.drop (k*W)).take W)
def vertices (m W : Nat) (bs : List Bool) : Fin m → Nat := fun i => decode W i.val bs
def bins (m W : Nat) (bs : List Bool) : Fin m → Fin m → Nat :=
  fun i j => decode W (m+i.val*m+j.val) bs
def blocks (m : Nat) : Nat := m+m*m

def premise (m W d a : Nat) (bs : List Bool) : Bool :=
  regularB d (vertices m W bs) (bins m W bs) &&
    expandsB d a (vertices m W bs) (bins m W bs)

def conclusion (m W d a : Nat) (f : Fin m → Nat) (bs : List Bool) : Bool :=
  decide (d*variance (vertices m W bs) f≤
    4*a^2*sum (vertices m W bs)*energy (bins m W bs) f)

theorem valid (m W d a : Nat) (f : Fin m → Nat) (bs : List Bool)
    (H : premise m W d a bs=true) : conclusion m W d a f bs=true := by
  simp only [premise,Bool.and_eq_true,regularB_iff,expandsB_iff] at H
  exact decide_eq_true (poincare H.1 H.2 f)

def antecedent (m W d a : Nat) (input : Word) : Formula :=
  ShortSummaryCertificates.formula (blocks m*W) input (premise m W d a)
def consequent (m W d a : Nat) (f : Fin m → Nat) (input : Word) : Formula :=
  ShortSummaryCertificates.formula (blocks m*W) input (conclusion m W d a f)

def prove (m W d a : Nat) (f : Fin m → Nat) (input : Word) :
    Proof [antecedent m W d a input] [consequent m W d a f input] :=
  ShortSummaryCertificates.rule (blocks m*W) input (premise m W d a)
    (conclusion m W d a f) (valid m W d a f)

theorem antecedent_eval (m W d a : Nat) (input : Word) (v : Nat → Bool) :
    (antecedent m W d a input).beval v=true ↔
      let bs := (pad (blocks m*W) input).map (fun F => F.beval v)
      Regular d (vertices m W bs) (bins m W bs) ∧
        Expands d a (vertices m W bs) (bins m W bs) := by
  simp only [antecedent,ShortSummaryCertificates.formula_eval,premise,
    Bool.and_eq_true,regularB_iff,expandsB_iff]

theorem consequent_eval (m W d a : Nat) (f : Fin m → Nat) (input : Word) (v : Nat → Bool) :
    (consequent m W d a f input).beval v=true ↔
      let bs := (pad (blocks m*W) input).map (fun F => F.beval v)
      d*variance (vertices m W bs) f≤4*a^2*sum (vertices m W bs)*energy (bins m W bs) f := by
  simp only [consequent,ShortSummaryCertificates.formula_eval,conclusion,decide_eq_true_eq]

theorem prove_symbols (m W d a K : Nat) (f : Fin m → Nat) (input : Word)
    (hK : 1≤K) (hi : Bounded input K) :
    (prove m W d a f input).symbols≤2^12*(2^(blocks m*W))^3*K :=
  ShortSummaryCertificates.rule_symbols _ _ _ _ _ _ hK hi

/-- Fixed label count and logarithmic counter width give a polynomial
bound in 2^r. The degree depends on label count, not on substituted atoms. -/
theorem prove_symbols_polynomial (m r d a K : Nat) (f : Fin m → Nat) (input : Word)
    (hK : 1≤K) (hi : Bounded input K) :
    (prove m (1+2*r) d a f input).symbols≤
      2^(12+3*blocks m)*(2^r)^(6*blocks m)*K := by
  have hh : blocks m*(1+2*r)=(2*blocks m)*r+blocks m := by
    rw [Nat.mul_add,Nat.mul_one]
    ac_rfl
  have H := ShortSummaryCertificates.rule_symbols_affine r (2*blocks m) (blocks m) K input
    (premise m (1+2*r) d a) (conclusion m (1+2*r) d a f) (valid m (1+2*r) d a f) hK hi
  have h6 : 3*(2*blocks m)=6*blocks m := by omega
  change (ShortSummaryCertificates.rule (blocks m*(1+2*r)) input _ _ _).symbols≤_
  rw [hh]
  simpa only [h6] using H

end MlkPsim.LK.HistogramPoincareCertificates
