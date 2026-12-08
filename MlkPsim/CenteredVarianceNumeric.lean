import MlkPsim.PoweringSummaryNumeric

/-! Arithmetic needed to turn uncentered moment certificates into the
centered premises of the powering rule. All hypotheses are explicit. -/
namespace MlkPsim.Expander.CenteredVarianceNumeric

theorem dissipation (n d m m' a b V V' E : Nat)
    (hV : V+m^2=n*a) (hV' : V'+m'^2=n*b)
    (hm : m'=2*d*m) (hd : b+d*E≤(2*d)^2*a) :
    V'+n*d*E≤(2*d)^2*V := by
  have H := Nat.mul_le_mul_left n hd
  have hs : m'^2=(2*d)^2*m^2 := by rw [hm,Nat.mul_pow]
  have hr : n*((2*d)^2*a)=(2*d)^2*(n*a) := by ac_rfl
  rw [Nat.mul_add,hr,←hV,←hV',hs,Nat.mul_add] at H
  simp only [Nat.mul_assoc] at H ⊢
  omega

theorem terminal (n c B m a V q : Nat) (hc : c≤n)
    (hB : B+a=q^2*c) (hm : m=q*c) (hV : V+m^2=n*a) :
    n*B+V=q^2*c*(n-c) := by
  have H := congrArg (fun x => n*x) hB
  dsimp only at H
  have hs : m^2=q^2*c^2 := by rw [hm,Nat.mul_pow]
  have he : n*(q^2*c)=q^2*c*(n-c)+q^2*c^2 := by
    calc
      _ = q^2*c*n := by ac_rfl
      _ = q^2*c*((n-c)+c) := by rw [Nat.sub_add_cancel hc]
      _ = _ := by rw [Nat.mul_add,Nat.pow_two c]; ac_rfl
  rw [Nat.mul_add,←hV,hs,he] at H
  omega

end MlkPsim.Expander.CenteredVarianceNumeric
