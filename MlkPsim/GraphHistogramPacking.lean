import MlkPsim.PoincarePremiseAssembly
import MlkPsim.EdgeHistogramRowCertificates

/-! Exact assembly of original graph-bin counter pairs into the Poincare
word layout. The rule and its bound use the actual unfolded formulas. -/
namespace MlkPsim.LK.GraphHistogramPacking
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting
open HistogramPoincareCertificates Expander Network

def pairs (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (k : Nat) : Pair :=
  if k<2^w then counter r (fun i => HistogramPartition.label w k (f i))
  else counter (r+s) (EdgeHistogramCertificates.bin r s w g f ((k-2^w)/2^w) ((k-2^w)%2^w))

theorem vertex_pair (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i : Fin (2^w)) :
    pairs r s w g f i.val=counter r (fun j => HistogramPartition.label w i.val (f j)) := by
  simp only [pairs,if_pos i.isLt]

theorem edge_pair (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i j : Fin (2^w)) :
    pairs r s w g f (2^w+i.val*2^w+j.val)=counter (r+s) (EdgeHistogramCertificates.bin r s w g f i.val j.val) := by
  have hi : ¬2^w+i.val*2^w+j.val<2^w := by omega
  have hsub : 2^w+i.val*2^w+j.val-2^w=i.val*2^w+j.val := by omega
  have hd : (i.val*2^w+j.val)/2^w=i.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have hm : (i.val*2^w+j.val)%2^w=j.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [pairs,if_neg hi,hsub,hd,hm]

theorem widths (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (k : Nat) :
    PairWidth (pairs r s w g f k) (1+2*(r+s)) := by
  unfold pairs
  split
  · exact CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _)
  · exact counter_width _ _

def vertices (r w : Nat) (f : Fin (2^r) → Word) (v : Nat → Bool) : Fin (2^w) → Nat :=
  fun k => Counting.count (fun i => (HistogramPartition.label w k.val (f i)).beval v)
def edges (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    Fin (2^w) → Fin (2^w) → Nat :=
  fun i j => Counting.count (fun k => (EdgeHistogramCertificates.bin r s w g f i.val j.val k).beval v)

def input (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Word :=
  HistogramPairPacking.input (2^w) (1+2*(r+s)) (pairs r s w g f)
def premise (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) : Formula :=
  HistogramPairPacking.premise (2^w) (1+2*(r+s)) (2^s) a (pairs r s w g f)
def conclusion (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (values : Fin (2^w) → Nat) : Formula :=
  HistogramPairPacking.conclusion (2^w) (1+2*(r+s)) (2^s) a values (pairs r s w g f)

theorem premise_eval (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (v : Nat → Bool) :
    (premise r s w a g f).beval v=true ↔
      WeightedHistogram.Regular (2^s) (GraphHistogramPacking.vertices r w f v) (GraphHistogramPacking.edges r s w g f v) ∧
      WeightedHistogram.Expands (2^s) a (GraphHistogramPacking.vertices r w f v) (GraphHistogramPacking.edges r s w g f v) := by
  rw [premise,HistogramPairPacking.premise_eval _ _ _ _ _ v (fun k _ => widths r s w g f k)]
  simp only [vertex_pair,edge_pair,FiniteCounting.counter_value,GraphHistogramPacking.vertices,GraphHistogramPacking.edges]
  rfl

theorem conclusion_eval (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (values : Fin (2^w) → Nat) (v : Nat → Bool) :
    (conclusion r s w a g f values).beval v=true ↔
      2^s*WeightedHistogram.variance (GraphHistogramPacking.vertices r w f v) values≤
        4*a^2*Counting.sum (GraphHistogramPacking.vertices r w f v)*WeightedHistogram.energy (GraphHistogramPacking.edges r s w g f v) values := by
  rw [conclusion,HistogramPairPacking.conclusion_eval _ _ _ _ _ _ v (fun k _ => widths r s w g f k)]
  simp only [vertex_pair,edge_pair,FiniteCounting.counter_value,GraphHistogramPacking.vertices,GraphHistogramPacking.edges]
  rfl

def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (values : Fin (2^w) → Nat) :
    Proof [premise r s w a g f] [conclusion r s w a g f values] :=
  HistogramPairPacking.prove (2^w) (1+2*(r+s)) (2^s) a values (pairs r s w g f)

theorem pairs_bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀i, Bounded (f i) K) (k : Nat) :
    PairBounded (pairs r s w g f k) ((2^(r+s))^10*((20*w+3)*K)) := by
  have hL : 1≤(20*w+3)*K := Nat.mul_pos (by omega) hK
  unfold pairs
  split
  · have h := FiniteCounting.counter_bounded_polynomial r _ ((20*w+3)*K) hL
      (fun i => Nat.le_trans (HistogramPartition.label_size w k K (f i) hK (hf i)) (Nat.mul_le_mul_right K (by omega)))
    have hraise := Nat.mul_le_mul_right ((20*w+3)*K)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r≤r+s)) 10)
    exact ⟨bounded_mono _ hraise h.1,bounded_mono _ hraise h.2⟩
  · exact FiniteCounting.counter_bounded_polynomial _ _ _ hL
      (fun i => EdgeHistogramRowCertificates.bin_size r s w _ _ K g f hK hf i)

theorem prove_symbols (r s w a K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (values : Fin (2^w) → Nat) (hK : 1≤K) (hf : ∀i, Bounded (f i) K) :
    (prove r s w a g f values).symbols≤
      (2^(22+6*blocks (2^w))*(20*w+3))*(2^(r+s))^(6*blocks (2^w)+20)*K := by
  have H := HistogramPairPacking.prove_symbols_polynomial (2^w) (r+s) (2^s) a
    ((2^(r+s))^10*((20*w+3)*K)) values (pairs r s w g f)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK))
    (fun k _ => pairs_bounded r s w K g f hK hf k)
  have he : 6*blocks (2^w)+20=(6*blocks (2^w)+10)+10 := by omega
  simpa only [prove,he,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

def assemble (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (values : Fin (2^w) → Nat)
    (p : ∀c, Proof [] [PoincarePremiseAssembly.checkFormula (2^w) ((1+2*(r+s))+1) (2^s) a (input r s w g f) c]) :
    Proof [] [conclusion r s w a g f values] :=
  (prove r s w a g f values).applyClosed
    (PoincarePremiseAssembly.prove (2^w) ((1+2*(r+s))+1) (2^s) a (input r s w g f) p)

def inputBound (r s w K : Nat) : Nat := 2^10*(20*w+3)*(2^(r+s))^20*K

theorem inputBound_pos (r s w K : Nat) (hK : 1≤K) : 1≤inputBound r s w K :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (Nat.two_pow_pos _))) hK

theorem input_bounded (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hf : ∀i, Bounded (f i) K) : Bounded (input r s w g f) (inputBound r s w K) := by
  have H := HistogramPairPacking.input_bounded (2^w) (1+2*(r+s)) ((2^(r+s))^10*((20*w+3)*K))
    (pairs r s w g f) (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) hK))
    (fun k _ => pairs_bounded r s w K g f hK hf k)
  have h26 : 26^((1+2*(r+s))+1)≤2^10*(2^(r+s))^10 := by
    simpa only [show (1+2*(r+s))+1=2*(r+s)+2 by omega] using GlobalConservationBounds.pow26_affine (r+s) 2 2
  have h := Nat.mul_le_mul_right ((2^(r+s))^10*((20*w+3)*K)) h26
  have hb : 26^((1+2*(r+s))+1)*((2^(r+s))^10*((20*w+3)*K))≤inputBound r s w K := by
    simpa only [inputBound,show (20:Nat)=10+10 from rfl,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  exact bounded_mono _ hb H

theorem assemble_symbols (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (values : Fin (2^w) → Nat)
    (p : ∀c, Proof [] [PoincarePremiseAssembly.checkFormula (2^w) ((1+2*(r+s))+1) (2^s) a (input r s w g f) c])
    (hK : 1≤K) (hf : ∀i, Bounded (f i) K) (hp : ∀c, (p c).symbols≤E) :
    let N := (PoincarePremiseAssembly.checks (2^w)).length
    (assemble r s w a g f values p).symbols≤N*E+(N+1)*(N*E+N+2)+
      6*(2^(2*N+20)*(2^(blocks (2^w)*((1+2*(r+s))+1)))^3*inputBound r s w K) := by
  let N := (PoincarePremiseAssembly.checks (2^w)).length
  let A := 2^(2*N+20)*(2^(blocks (2^w)*((1+2*(r+s))+1)))^3*inputBound r s w K
  have hi := input_bounded r s w K g f hK hf
  have hpos := inputBound_pos r s w K hK
  have ha := PoincarePremiseAssembly.prove_symbols (2^w) ((1+2*(r+s))+1) (2^s) a (inputBound r s w K) E
    (input r s w g f) p hpos hi hp
  have ht := HistogramPoincareCertificates.prove_symbols (2^w) ((1+2*(r+s))+1) (2^s) a (inputBound r s w K)
    values (input r s w g f) hpos hi
  have ht' : (prove r s w a g f values).symbols≤A := Nat.le_trans ht
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 12≤2*N+20))))
  have he := (prove r s w a g f values).endSize_le_symbols
  have hc := Proof.applyClosed_symbols (prove r s w a g f values)
    (PoincarePremiseAssembly.prove (2^w) ((1+2*(r+s))+1) (2^s) a (input r s w g f) p)
  change (assemble r s w a g f values p).symbols=_ at hc
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at he
  change _≤N*E+(N+1)*(N*E+N+2)+6*A
  change _≤N*E+(N+1)*(N*E+N+2)+3*A at ha
  omega

theorem summary_budget_polynomial (Q N t L K : Nat) :
    2^(2*N+20)*(2^(Q*((1+2*t)+1)))^3*(2^10*L*(2^t)^20*K)=
      2^(2*N+30+6*Q)*L*(2^t)^(6*Q+20)*K := by
  have he : Q*((1+2*t)+1)*3=6*Q+t*(6*Q) := by
    rw [Nat.mul_assoc,show ((1+2*t)+1)*3=6+6*t by omega,Nat.mul_add]
    ac_rfl
  rw [←Nat.pow_mul,he]
  simp only [Nat.pow_add,Nat.pow_mul]
  rw [show (2^30 : Nat)=2^10*2^20 by decide]
  ac_rfl

theorem assemble_symbols_polynomial (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (values : Fin (2^w) → Nat)
    (p : ∀c, Proof [] [PoincarePremiseAssembly.checkFormula (2^w) ((1+2*(r+s))+1) (2^s) a (input r s w g f) c])
    (hK : 1≤K) (hf : ∀i, Bounded (f i) K) (hp : ∀c, (p c).symbols≤E) :
    let N := (PoincarePremiseAssembly.checks (2^w)).length
    let Q := blocks (2^w)
    (assemble r s w a g f values p).symbols≤N*E+(N+1)*(N*E+N+2)+
      6*(2^(2*N+30+6*Q)*(20*w+3)*(2^(r+s))^(6*Q+20)*K) := by
  have H := assemble_symbols r s w a K E g f values p hK hf hp
  dsimp only at H ⊢
  simpa only [inputBound,summary_budget_polynomial] using H

end MlkPsim.LK.GraphHistogramPacking
