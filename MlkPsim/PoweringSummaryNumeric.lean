import MlkPsim.PoweringDecay

/-! Numeric implications for arbitrary walk summaries. These statements
do not assume that the numbers arise from a graph or a walk. -/
namespace MlkPsim.Expander.PoweringSummaryNumeric

theorem one_step (n d C V V' E : Nat) (hC : 1≤C)
    (hp : d*V≤C*n*E) (hd : V'+n*d*E≤(2*d)^2*V) :
    (4*C)*V'≤(4*C-1)*(2*d)^2*V := by
  have he := Nat.mul_le_mul_left C hd
  have hh := Nat.mul_le_mul_left d hp
  have hp' : d^2*V≤C*(n*d*E) := by
    simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  rw [Nat.mul_add] at he
  have hsum : C*V'+d^2*V≤C*((2*d)^2*V) := by omega
  have hfour := Nat.mul_le_mul_left 4 hsum
  have heq : 4*(d^2*V)=(2*d)^2*V := by
    simp only [Nat.mul_pow,show (2:Nat)^2=4 from rfl]
    ac_rfl
  rw [Nat.mul_add,heq] at hfour
  have hleft : 4*(C*V')=(4*C)*V' := by ac_rfl
  rw [hleft] at hfour
  have hright : 4*(C*((2*d)^2*V))=(4*C-1)*(2*d)^2*V+(2*d)^2*V := by
    have hx : 4*C=(4*C-1)+1 := by omega
    calc
      _=(4*C)*((2*d)^2*V) := by ac_rfl
      _=((4*C-1)+1)*((2*d)^2*V) := congrArg (fun z => z*((2*d)^2*V)) hx
      _=_ := by rw [Nat.add_mul,Nat.one_mul]; ac_rfl
  rw [hright] at hfour
  omega

theorem variance_half (n d C : Nat) (V E : Nat → Nat) (hC : 1≤C)
    (hp : ∀i, i<4*C → d*V i≤C*n*E i)
    (hd : ∀i, i<4*C → V (i+1)+n*d*E i≤(2*d)^2*V i) :
    2*V (4*C)≤(2*d)^(2*(4*C))*V 0 := by
  have h := PoweringDecay.half_contraction (4*C) ((2*d)^2) V (by omega)
    (fun i hi => one_step n d C (V i) (V (i+1)) (E i) hC (hp i hi) (hd i hi))
  simpa only [Nat.pow_mul] using h

/-- The complete numeric powering implication, with all structural walk
identities left as explicit arithmetic premises. -/
theorem expansion (n d C s B : Nat) (V E : Nat → Nat) (hC : 1≤C)
    (hs : 2*s≤n) (h0 : V 0=s*(n-s))
    (hend : n*B+V (4*C)=(2*d)^(2*(4*C))*s*(n-s))
    (hp : ∀i, i<4*C → d*V i≤C*n*E i)
    (hd : ∀i, i<4*C → V (i+1)+n*d*E i≤(2*d)^2*V i) :
    (2*d)^(2*(4*C))*s≤4*B := by
  apply PoweringDecay.cut_of_half_variance n s ((2*d)^(2*(4*C))) B (V (4*C)) hs hend
  have h := variance_half n d C V E hC hp hd
  simpa only [h0,Nat.mul_assoc] using h

end MlkPsim.Expander.PoweringSummaryNumeric
