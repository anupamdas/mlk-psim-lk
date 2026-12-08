import MlkPsim.CenteredVarianceNumeric

/-! The terminal identity does not need a separate cut-cardinality bound:
truncated subtraction distributes over the common nonnegative factor. -/
namespace MlkPsim.Expander.TerminalAssemblyNumeric

theorem terminal (n c B m a V q : Nat)
    (hB : B+a=q^2*c) (hm : m=q*c) (hV : V+m^2=n*a) :
    n*B+V=q^2*c*(n-c) := by
  have H := congrArg (fun x => n*x) hB
  dsimp only at H
  rw [Nat.mul_add,←hV] at H
  have hs : m^2=q^2*c*c := by rw [hm,Nat.mul_pow,Nat.pow_two c,Nat.mul_assoc]
  rw [hs] at H
  have he : n*(q^2*c)=q^2*c*n := by ac_rfl
  rw [he] at H
  rw [Nat.mul_sub_left_distrib]
  omega

end MlkPsim.Expander.TerminalAssemblyNumeric
