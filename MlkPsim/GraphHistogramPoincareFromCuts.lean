import MlkPsim.GraphHistogramShannonRow
import MlkPsim.GraphHistogramShannonSymmetry

/-! Symmetry and row premises are discharged internally. Only actual LK
proofs of the encoded subset cuts remain inputs to the graph Poincare rule. -/
namespace MlkPsim.LK.GraphHistogramPoincareFromCuts
open CarrySave WordArithmetic HistogramPoincareCertificates Expander

def cut (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (S : Fin (2^w) → Bool) : Formula :=
  PoincarePremiseAssembly.checkFormula (2^w) ((1+2*(r+s))+1) (2^s) a (GraphHistogramPacking.input r s w g f) (.cut S)

def checkProof (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (p : ∀S, Proof [] [cut r s w a g f S])
    (c : PoincarePremiseAssembly.Check (2^w)) :
    Proof [] [PoincarePremiseAssembly.checkFormula (2^w) ((1+2*(r+s))+1) (2^s) a (GraphHistogramPacking.input r s w g f) c] :=
  match c with
  | .symmetry i j => GraphHistogramShannonSymmetry.prove r s w a g f i j
  | .row i => GraphHistogramShannonRow.prove r s w a g f hf i
  | .cut S => p S

def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (values : Fin (2^w) → Nat) (p : ∀S, Proof [] [cut r s w a g f S]) :
    Proof [] [GraphHistogramPacking.conclusion r s w a g f values] :=
  GraphHistogramPacking.assemble r s w a g f values (checkProof r s w a g f hf p)

def checkBudget (r s w K E : Nat) := E+
  (GraphHistogramShannonSymmetry.coefficient w+GraphHistogramShannonRow.coefficient w)*
    (2^(r+s+w))^(188+8*blocks (2^w))*K

theorem checkProof_symbols (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (p : ∀S, Proof [] [cut r s w a g f S])
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (hp : ∀S, (p S).symbols≤E) (c : PoincarePremiseAssembly.Check (2^w)) :
    (checkProof r s w a g f hf p c).symbols≤checkBudget r s w K E := by
  cases c with
  | symmetry i j =>
    have H := GraphHistogramShannonSymmetry.prove_symbols r s w a K g f i j hK hb
    have hraise := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (GraphHistogramShannonSymmetry.coefficient w)
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r+s≤r+s+w)) _)
        (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega : 106+6*blocks (2^w)≤188+8*blocks (2^w)))))
    have H' := Nat.le_trans H hraise
    simp only [checkProof,checkBudget,Nat.add_mul]
    omega
  | row i =>
    have H := GraphHistogramShannonRow.prove_symbols r s w a K g f hf i hK hb
    simp only [checkProof,checkBudget,Nat.add_mul]
    omega
  | cut S =>
    have H := hp S
    simp only [checkProof,checkBudget]
    omega

theorem prove_symbols (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (values : Fin (2^w) → Nat) (p : ∀S, Proof [] [cut r s w a g f S])
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (hp : ∀S, (p S).symbols≤E) :
    let N := (PoincarePremiseAssembly.checks (2^w)).length
    let Q := blocks (2^w)
    let B := checkBudget r s w K E
    (prove r s w a g f hf values p).symbols≤N*B+(N+1)*(N*B+N+2)+
      6*(2^(2*N+30+6*Q)*(20*w+3)*(2^(r+s))^(6*Q+20)*K) :=
  GraphHistogramPacking.assemble_symbols_polynomial r s w a K (checkBudget r s w K E) g f values
    (checkProof r s w a g f hf p) hK hb (checkProof_symbols r s w a K E g f hf p hK hb hp)

end MlkPsim.LK.GraphHistogramPoincareFromCuts
