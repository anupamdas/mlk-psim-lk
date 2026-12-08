import MlkPsim.WalkTerminalBounds
import MlkPsim.InitialVarianceBounds
import MlkPsim.FixedMassMomentCertificates
import MlkPsim.PoweringSummaryCertificates

/-! Shared exact source syntax for powering. Five words are retained at each
time (mass, first moment, second moment, variance, energy), alongside the
original cut and power-boundary pairs and the two terminal replication pairs. -/
namespace MlkPsim.LK.PoweringAssemblySyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramSummaryPacking

def steps (a : Nat) := 4*(4*a^2)
def count (a : Nat) := 4+5*(steps a+1)
def checks (a : Nat) := 2+2*steps a
def slot (t k : Nat) := 4+5*t+k
def word (p : Nat → Pair) (t k : Nat) : Word := (p (slot t k)).1

def terminalIndex (T : Nat) : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => slot T 1 | 3 => slot T 2 | 4 => slot T 3 | 5 => 2 | _ => 3
def terminalPairs (T : Nat) (p : Nat → Pair) (k : Nat) : Pair :=
  if k<7 then p (terminalIndex T k) else ([],[])
def centerWords (r H t : Nat) (p : Nat → Pair) : Nat → Word
  | 0 => constantWord H (2^r)
  | 1 => word p t 1 | 2 => word p (t+1) 1
  | 3 => word p t 2 | 4 => word p (t+1) 2
  | 5 => word p t 3 | 6 => word p (t+1) 3
  | 7 => word p t 4 | _ => []
def initialWords (r : Nat) (p : Nat → Pair) (k : Nat) : Word :=
  if k=0 then word p 0 3 else add (1+2*r) (p 0).1 (p 0).2

def initial (r H : Nat) (p : Nat → Pair) :=
  ShortSummaryCertificates.formula (2*H) (pack H 2 (initialWords r p)) (InitialVarianceSyntax.post H (2^r))
def poincare (r s a H t : Nat) (p : Nat → Pair) :=
  ShortSummaryCertificates.formula (3*H) (pack H 3 (fun k => word p t (if k=0 then 0 else if k=1 then 3 else 4)))
    (FixedMassMomentCertificates.inequality H (2^r) (2^s) a)
def centered (r s H W t : Nat) (p : Nat → Pair) :=
  CenteredDissipationCertificates.consequent W (2^s) (pack W 8 (centerWords r H t p))
def terminal (r s a A : Nat) (p : Nat → Pair) :=
  TerminalPairAssembly.target r ((s+1)*steps a) A (terminalPairs (steps a) p)

def source (r s a H A : Nat) (D : Nat → Nat) (p : Nat → Pair) (k : Nat) :=
  if k=0 then initial r H p else if k=1 then terminal r s a A p
  else if k<2+steps a then poincare r s a H (k-2) p
  else centered r s H (D (k-(2+steps a))) (k-(2+steps a)) p
def antecedent (r s a H A : Nat) (D : Nat → Nat) (p : Nat → Pair) :=
  HistogramAllSubsetsCertificates.conjunction (source r s a H A D p) (List.range (checks a))
def target (r s a : Nat) (p : Nat → Pair) :=
  EdgeExpansionEncoding.pairComparison (1+2*r) (1+2*(r+(s+1)*(steps a+steps a)))
    (2^r) (2^((s+1)*(steps a+steps a))) 4 (p 0) (p 1)

structure Widths (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) : Prop where
  all : ∀k, PairWidth (p k) U
  cut : PairWidth (p 0) (1+2*r)
  boundary : PairWidth (p 1) (1+2*(r+(s+1)*(steps a+steps a)))
  short : ∀t, t≤steps a → ∀k, k<5 → (word p t k).length≤H
  initialCut : 2+2*r≤H
  vertex : r<H
  terminal : ∀k, PairWidth (terminalPairs (steps a) p k) A
  center : ∀t, t<steps a → H≤D t

theorem initial_eval (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair)
    (hp : Widths r s a H A U D p) (v : Nat → Bool) :
    (initial r H p).beval v=true ↔ value v (word p 0 3)=pairValue v (p 0)*(2^r-pairValue v (p 0)) := by
  have h0 : (initialWords r p 0).length≤H := hp.short 0 (Nat.zero_le _) 3 (by decide)
  have h1 : (initialWords r p 1).length≤H := by simpa only [initialWords,show ¬(1:Nat)=0 by decide,↓reduceIte,add,ripple_length] using (show 1+2*r+1≤H by have := hp.initialCut; omega)
  rw [initial,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [InitialVarianceSyntax.post,decode_pack H 2 0 _ (by decide) v h0,decode_pack H 2 1 _ (by decide) v h1,
    initialWords,show ¬(1:Nat)=0 by decide,↓reduceIte,decide_eq_true_eq]
  rw [add_value _ _ _ v hp.cut.1 hp.cut.2]
  rfl

theorem poincare_eval (r s a H t : Nat) (p : Nat → Pair) (v : Nat → Bool)
    (hp : ∀k, k<5 → (word p t k).length≤H) :
    (poincare r s a H t p).beval v=true ↔ 2^s*value v (word p t 3)≤4*a^2*2^r*value v (word p t 4) := by
  rw [poincare,ShortSummaryCertificates.formula_eval,pack_pad]
  simp only [FixedMassMomentCertificates.inequality,
    decode_pack H 3 1 (fun k => word p t (if k=0 then 0 else if k=1 then 3 else 4)) (by decide) v (hp 3 (by decide)),decode_pack H 3 2 (fun k => word p t (if k=0 then 0 else if k=1 then 3 else 4)) (by decide) v (hp 4 (by decide)),
    show ¬(1:Nat)=0 by decide,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,↓reduceIte,decide_eq_true_eq]

theorem center_length (r s a H A U t : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p)
    (ht : t<steps a) (k : Nat) : (centerWords r H t p k).length≤D t := by
  have h (u k : Nat) (hu : u≤steps a) (hk : k<5) := Nat.le_trans (hp.short u hu k hk) (hp.center t ht)
  cases k with
  | zero => exact Nat.le_trans (Nat.le_of_eq (constantWord_length _ _)) (hp.center t ht)
  | succ k => cases k with
    | zero => exact h t 1 (by omega) (by decide)
    | succ k => cases k with
      | zero => exact h (t+1) 1 (by omega) (by decide)
      | succ k => cases k with
        | zero => exact h t 2 (by omega) (by decide)
        | succ k => cases k with
          | zero => exact h (t+1) 2 (by omega) (by decide)
          | succ k => cases k with
            | zero => exact h t 3 (by omega) (by decide)
            | succ k => cases k with
              | zero => exact h (t+1) 3 (by omega) (by decide)
              | succ k => cases k with
                | zero => exact h t 4 (by omega) (by decide)
                | succ k => exact Nat.zero_le _

theorem centered_eval (r s a H A U t : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p)
    (ht : t<steps a) (v : Nat → Bool) :
    (centered r s H (D t) t p).beval v=true ↔
      value v (word p (t+1) 3)+2^r*2^s*value v (word p t 4)≤(2*2^s)^2*value v (word p t 3) := by
  have hc := CenteredDissipationCertificates.consequent_eval (D t) (2^s) (centerWords r H t p) v (fun k _ => center_length r s a H A U t D p hp ht k)
  simp only [CenteredDissipationCertificates.blocks] at hc
  rw [centered,hc]
  simp only [centerWords]
  rw [constantWord_value_of_lt _ _ v (Nat.pow_lt_pow_of_lt (by decide) hp.vertex)]

theorem terminal_eval (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) (v : Nat → Bool) :
    (terminal r s a A p).beval v=true ↔
      2^r*pairValue v (p 1)+value v (word p (steps a) 3)=
        (2*2^s)^(2*steps a)*pairValue v (p 0)*(2^r-pairValue v (p 0)) := by
  rw [terminal,TerminalPairAssembly.target_eval _ _ _ _ hp.terminal v]
  have he : (2^((s+1)*steps a))^2=(2*2^s)^(2*steps a) := by
    rw [LazyDyadicGraph.degree_eq,←Nat.pow_mul,←Nat.pow_mul]; congr 1; ac_rfl
  simp only [terminalPairs,terminalIndex,show (0:Nat)<7 by decide,show (1:Nat)<7 by decide,show (4:Nat)<7 by decide,↓reduceIte,he,word]

theorem valid (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) (ha : 1≤a)
    (v : Nat → Bool) (h : (antecedent r s a H A D p).beval v=true) : (target r s a p).beval v=true := by
  have hh : ∀k, k<checks a → (source r s a H A D p k).beval v=true := by
    simpa only [antecedent,HistogramAllSubsetsCertificates.conjunction_eval,List.mem_range] using h
  have h0 : (initial r H p).beval v=true := hh 0 (by unfold checks; omega)
  have ht : (terminal r s a A p).beval v=true := hh 1 (by unfold checks; omega)
  have hpoi (i : Nat) (hi : i<steps a) : (poincare r s a H i p).beval v=true := by
    have h := hh (2+i) (by unfold checks; omega)
    simpa only [source,show ¬2+i=0 by omega,show ¬2+i=1 by omega,show 2+i<2+steps a by omega,↓reduceIte,Nat.add_sub_cancel_left] using h
  have hdiss (i : Nat) (hi : i<steps a) : (centered r s H (D i) i p).beval v=true := by
    have h := hh (2+steps a+i) (by unfold checks; omega)
    simpa only [source,show ¬2+steps a+i=0 by omega,show ¬2+steps a+i=1 by omega,
      show ¬2+steps a+i<2+steps a by omega,↓reduceIte,Nat.add_sub_cancel_left] using h
  have hC : 1≤4*a^2 := Nat.mul_pos (by decide) (Nat.pow_pos ha)
  rw [target,EdgeExpansionEncoding.pairComparison_eval _ _ _ _ _ _ _ v hp.cut hp.boundary]
  intro hc
  have hp := Expander.PoweringSummaryNumeric.expansion (2^r) (2^s) (4*a^2) (pairValue v (p 0)) (pairValue v (p 1))
    (fun i => value v (word p i 3)) (fun i => value v (word p i 4)) hC hc
    ((initial_eval r s a H A U D p hp v).mp h0) ((terminal_eval r s a H A U D p hp v).mp ht)
    (fun i hi => (poincare_eval r s a H i p v (hp.short i (by exact Nat.le_of_lt hi))).mp (hpoi i hi))
    (fun i hi => (centered_eval r s a H A U i D p hp hi v).mp (hdiss i hi))
  have he : 2^((s+1)*(steps a+steps a))=(2*2^s)^(2*steps a) := by
    rw [LazyDyadicGraph.degree_eq,←Nat.pow_mul]; congr 1; rw [Nat.two_mul]
  rw [he]
  exact hp

end MlkPsim.LK.PoweringAssemblySyntax
