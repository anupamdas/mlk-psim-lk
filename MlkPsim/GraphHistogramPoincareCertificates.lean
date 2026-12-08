import MlkPsim.GraphHistogramShannonCut

/-! Complete direct LK Poincare transformer on actual graph histograms.
All encoded premises are constructed from original expansion certificates. -/
namespace MlkPsim.LK.GraphHistogramPoincareCertificates
open CarrySave WordArithmetic HistogramPoincareCertificates Expander

abbrev SourceProofs (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  (S : Fin (2^w) → Bool) → Proof [] [GraphHistogramShannonCut.source r s w a g f S]

def checkProof (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (e : SourceProofs r s w a g f) (c : PoincarePremiseAssembly.Check (2^w)) :
    Proof [] [PoincarePremiseAssembly.checkFormula (2^w) ((1+2*(r+s))+1) (2^s) a (GraphHistogramPacking.input r s w g f) c] :=
  GraphHistogramPoincareFromCuts.checkProof r s w a g f hf (fun S => GraphHistogramShannonCut.prove r s w a g f hf S (e S)) c

def prove (r s w a : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (values : Fin (2^w) → Nat) (e : SourceProofs r s w a g f) :
    Proof [] [GraphHistogramPacking.conclusion r s w a g f values] :=
  GraphHistogramPacking.assemble r s w a g f values (checkProof r s w a g f hf e)

def exponent (w : Nat) := 188+8*(blocks (2^w)+1)
def structuralCoefficient (w : Nat) := GraphHistogramShannonSymmetry.coefficient w+
  GraphHistogramShannonRow.coefficient w+GraphHistogramShannonCut.coefficient w

theorem checkProof_symbols (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (e : SourceProofs r s w a g f)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (he : ∀S, (e S).symbols≤E) (c : PoincarePremiseAssembly.Check (2^w)) :
    (checkProof r s w a g f hf e c).symbols≤E+structuralCoefficient w*(2^(r+s+2*w))^(exponent w)*K := by
  have raise (u d C : Nat) (hu : u≤r+s+2*w) (hd : d≤exponent w) :
      C*(2^u)^d*K≤C*(2^(r+s+2*w))^(exponent w)*K :=
    Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hu) d)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) hd)))
  cases c with
  | symmetry i j =>
    have H := Nat.le_trans (GraphHistogramShannonSymmetry.prove_symbols r s w a K g f i j hK hb)
      (raise _ _ _ (by omega) (by unfold exponent; omega))
    simp only [checkProof,GraphHistogramPoincareFromCuts.checkProof,structuralCoefficient,Nat.add_mul]
    omega
  | row i =>
    have H := Nat.le_trans (GraphHistogramShannonRow.prove_symbols r s w a K g f hf i hK hb)
      (raise _ _ _ (by omega) (by unfold exponent; omega))
    simp only [checkProof,GraphHistogramPoincareFromCuts.checkProof,structuralCoefficient,Nat.add_mul]
    omega
  | cut S =>
    have H := GraphHistogramShannonCut.prove_symbols r s w a K g f hf S (e S) hK hb
    have h := he S
    simp only [checkProof,GraphHistogramPoincareFromCuts.checkProof,structuralCoefficient,Nat.add_mul,exponent]
    omega

def checksCount (w : Nat) := (PoincarePremiseAssembly.checks (2^w)).length

def coefficient (w : Nat) := checksCount w*(checksCount w+2)*structuralCoefficient w+
  (checksCount w+1)*(checksCount w+2)+6*(2^(2*checksCount w+30+6*blocks (2^w))*(20*w+3))

theorem assembly_algebra (N E C T A : Nat) :
    N*(E+C*T)+(N+1)*(N*(E+C*T)+N+2)+6*(A*T)=
      N*(N+2)*E+N*(N+2)*C*T+(N+1)*(N+2)+6*A*T := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_two,Nat.mul_one,Nat.one_mul]
  ac_rfl

set_option maxHeartbeats 2000000 in
theorem prove_symbols (r s w a K E : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (values : Fin (2^w) → Nat) (e : SourceProofs r s w a g f)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (he : ∀S, (e S).symbols≤E) :
    (prove r s w a g f hf values e).symbols≤checksCount w*(checksCount w+2)*E+
      coefficient w*(2^(r+s+2*w))^(exponent w)*K := by
  let N := checksCount w
  let T := (2^(r+s+2*w))^(exponent w)*K
  let C := structuralCoefficient w
  let A := 2^(2*N+30+6*blocks (2^w))*(20*w+3)
  have hT : 1≤T := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  have H := GraphHistogramPacking.assemble_symbols_polynomial r s w a K (E+C*T) g f values
    (checkProof r s w a g f hf e) hK hb (by
      intro c
      simpa only [C,T,Nat.mul_assoc] using checkProof_symbols r s w a K E g f hf e hK hb he c)
  have hp : (2^(r+s))^(6*blocks (2^w)+20)≤(2^(r+s+2*w))^(exponent w) :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r+s≤r+s+2*w)) _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by unfold exponent; omega))
  have ha := Nat.mul_le_mul_right K (Nat.mul_le_mul_left A hp)
  have hc := Nat.mul_le_mul_left ((N+1)*(N+2)) hT
  rw [Nat.mul_assoc (coefficient w)]
  change (prove r s w a g f hf values e).symbols≤N*(N+2)*E+coefficient w*T
  change (prove r s w a g f hf values e).symbols≤N*(E+C*T)+(N+1)*(N*(E+C*T)+N+2)+
    6*(A*(2^(r+s))^(6*blocks (2^w)+20)*K) at H
  have H' := Nat.le_trans H (Nat.add_le_add_left (Nat.mul_le_mul_left 6 ha) _)
  rw [Nat.mul_assoc A] at H'
  change _≤N*(E+C*T)+(N+1)*(N*(E+C*T)+N+2)+6*(A*T) at H'
  rw [assembly_algebra] at H'
  change _≤N*(N+2)*E+(N*(N+2)*C+(N+1)*(N+2)+6*A)*T
  rw [Nat.add_mul (N*(N+2)*C+(N+1)*(N+2)),Nat.add_mul (N*(N+2)*C)]
  omega

end MlkPsim.LK.GraphHistogramPoincareCertificates
