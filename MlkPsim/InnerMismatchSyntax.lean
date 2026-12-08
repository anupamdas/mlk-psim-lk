import MlkPsim.ConditionalMismatch

/-! Five original counter pairs suffice for a row: the set, its complement,
the disagreement, and the two complementary boundary counters. -/
namespace MlkPsim.LK.InnerMismatchSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates

def height (u t k : Nat) := if k=3 ∨ k=4 then u+t else u
def Widths (u t : Nat) (p : Nat → Pair) := ∀k, PairWidth (p k) (1+2*height u t k)
def V (u t : Nat) := 1+2*(u+t)
def w (u t q : Nat) := 2*(u+t+q+2)
def W (u t q : Nat) := 1+2*w u t q

theorem height_le (u t k : Nat) : height u t k≤u+t := by unfold height; split <;> omega
theorem widths_V (u t : Nat) (p : Nat → Pair) (hp : Widths u t p) (k) : PairWidth (p k) (V u t) :=
  CounterPaddingStructure.width_mono _ (by have := height_le u t k; unfold V; omega) (hp k)
theorem V_le_W (u t q : Nat) : V u t≤W u t q := by unfold V W w; omega
theorem widths_W (u t q : Nat) (p : Nat → Pair) (hp : Widths u t p) (k) : PairWidth (p k) (W u t q) :=
  CounterPaddingStructure.width_mono _ (V_le_W u t q) (widths_V u t p hp k)

def majority (u : Nat) (p : Pair) := BalancedThresholds.pairThreshold (1+2*u) (2^u/2+1) p

def source (u t b : Nat) (p : Nat → Pair) (k : Nat) :=
  if k=0 then EdgeExpansionEncoding.pairComparison (1+2*u) (V u t) (2^u) (2^t) b (p 0) (p 3)
  else if k=1 then EdgeExpansionEncoding.pairComparison (1+2*u) (V u t) (2^u) (2^t) b (p 1) (p 4)
  else if k=2 then pairEq (V u t) (p 3) (p 4)
  else if k=3 then TensorMassSyntax.partition u (p 0) (p 1)
  else if k=4 then implies (.neg (majority u (p 0))) (pairLe (1+2*u) (p 2) (p 0))
  else implies (majority u (p 0)) (pairLe (1+2*u) (p 2) (p 1))

def scale (u t q c : Nat) (p : Pair) : Pair :=
  (BoundedMultiplication.unary (W u t q) (fun x => c*x) (add (V u t) p.1 p.2),[])

theorem scale_width (u t q c : Nat) (p : Pair) : PairWidth (scale u t q c p) (W u t q) := by
  simp [scale,BoundedMultiplication.unary,BoundedMultiplication.encode_length,PairWidth]

theorem scale_value (u t q c : Nat) (p : Pair) (hp : PairWidth p (V u t))
    (hc : c<2^(t+q+1)) (v : Nat → Bool) : pairValue v (scale u t q c p)=c*pairValue v p := by
  have hx : pairValue v p<2^(V u t+1) := by
    unfold pairValue
    rw [←add_value (V u t) p.1 p.2 v hp.1 hp.2]
    exact value_lt_pow _ _ _ (by simp [add,ripple_length])
  have hm := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_of_lt hx))
    (Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos (V u t+1)))
  have he : t+q+1+(V u t+1)≤W u t q := by unfold V W w; omega
  rw [←Nat.pow_add] at hm
  have hlt : c*pairValue v p<2^W u t q := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) he)
  simp only [scale,pairValue,value,List.foldr_nil,Nat.add_zero,BoundedMultiplication.unary_value,
    add_value (V u t) p.1 p.2 v hp.1 hp.2]
  exact Nat.mod_eq_of_lt hlt

def target (u t q b : Nat) (p : Nat → Pair) :=
  pairLe (W u t q) (scale u t q (2^t) (p 2)) (scale u t q b (p 3))
def antecedent (u t b : Nat) (p : Nat → Pair) :=
  HistogramAllSubsetsCertificates.conjunction (source u t b p) (List.range 6)

theorem target_eval (u t q b : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q) (v) :
    (target u t q b p).beval v=true ↔ 2^t*pairValue v (p 2)≤b*pairValue v (p 3) := by
  have he : 2^t<2^(t+q+1) := Nat.pow_lt_pow_of_lt (by decide) (by omega)
  have hb' : b<2^(t+q+1) := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
  rw [target,pairLe_eval _ _ _ v (scale_width _ _ _ _ _) (scale_width _ _ _ _ _),
    scale_value _ _ _ _ _ (widths_V u t p hp 2) he,
    scale_value _ _ _ _ _ (widths_V u t p hp 3) hb']

theorem valid (u t q b : Nat) (p : Nat → Pair) (hp : Widths u t p) (hb : b<2^q) (v)
    (hs : (antecedent u t b p).beval v=true) : (target u t q b p).beval v=true := by
  rw [antecedent,HistogramAllSubsetsCertificates.conjunction_eval] at hs
  have h0 := hs 0 (by simp)
  have h1 := hs 1 (by simp)
  have h2 := hs 2 (by simp)
  have h3 := hs 3 (by simp)
  have h4 := hs 4 (by simp)
  have h5 := hs 5 (by simp)
  simp [source] at h0 h1 h2 h3 h4 h5
  rw [EdgeExpansionEncoding.pairComparison_eval (1+2*u) (V u t) _ _ _ _ _ v (hp 0) (hp 3)] at h0
  rw [EdgeExpansionEncoding.pairComparison_eval (1+2*u) (V u t) _ _ _ _ _ v (hp 1) (hp 4)] at h1
  rw [pairEq_eval (V u t) _ _ v (hp 3) (hp 4)] at h2
  rw [TensorMassSyntax.partition_eval u _ _ (hp 0) (hp 1) v] at h3
  have ht := BalancedThresholds.pairThreshold_eval (1+2*u) (2^u/2+1) (p 0) v (hp 0)
  change (majority u (p 0)).beval v=true ↔ _ at ht
  rw [target_eval _ _ _ _ _ hp hb v]
  cases hm : (majority u (p 0)).beval v with
  | false =>
    have hn : ¬2^u/2+1≤pairValue v (p 0) := by intro hn; have := ht.mpr hn; simp_all
    have hh : 2*pairValue v (p 0)≤2^u := by omega
    simp only [implies,Formula.beval,hm,Bool.not_false,Bool.not_true,Bool.false_or] at h4
    have hd := (pairLe_eval (1+2*u) _ _ v (hp 2) (hp 0)).mp h4
    exact Nat.le_trans (Nat.mul_le_mul_left (2^t) hd) (h0 hh)
  | true =>
    have hn := ht.mp hm
    have hh : 2*pairValue v (p 1)≤2^u := by omega
    simp only [implies,Formula.beval,hm,Bool.not_true,Bool.false_or] at h5
    have hd := (pairLe_eval (1+2*u) _ _ v (hp 2) (hp 1)).mp h5
    have he := h1 hh
    rw [←h2] at he
    exact Nat.le_trans (Nat.mul_le_mul_left (2^t) hd) he

end MlkPsim.LK.InnerMismatchSyntax
