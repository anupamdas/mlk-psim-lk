import MlkPsim.ContextImplicationEnds
import MlkPsim.ContextUnaryClosure

namespace MlkPsim.LK.ClosedBoundaryCase
open BalancedCountingCertificates
variable {I J L R Z : Formula}

def fromLower (lower : Proof [] [L]) (nest : Proof [L] [R]) (projection : Proof [R,Z] [J]) :
    Proof [Z] [implies I J] :=
  ContextImplicationEnds.fromPositive I (ContextUnaryClosure.cutClosedHead (nest.applyUnder lower) projection)

def fromUpper (upper : Proof [] [.neg L]) (nest : Proof [R] [L]) (projection : Proof [I,Z] [R]) :
    Proof [Z] [implies I J] :=
  ContextImplicationEnds.fromNegative J (ContextUnaryClosure.negateClosedTail
    (ContextUnaryClosure.negateClosedTail upper nest) projection)

theorem fromLower_symbols (lower : Proof [] [L]) (nest : Proof [L] [R]) (projection : Proof [R,Z] [J]) :
    (fromLower (I:=I) lower nest projection).symbols≤200000*(lower.symbols+nest.symbols+projection.symbols+I.size+J.size+1) := by
  have hRank := GlobalCounting.applyUnder_symbols_le nest lower
  have hCase := ContextUnaryClosure.cutClosedHead_symbols (nest.applyUnder lower) projection
  have hEnd := ContextImplicationEnds.fromPositive_symbols I (ContextUnaryClosure.cutClosedHead (nest.applyUnder lower) projection)
  simp only [show ctxSize []=0 from rfl,Nat.mul_zero,Nat.add_zero] at hRank
  change (fromLower (I:=I) lower nest projection).symbols≤_ at hEnd
  omega

theorem fromUpper_symbols (upper : Proof [] [.neg L]) (nest : Proof [R] [L]) (projection : Proof [I,Z] [R]) :
    (fromUpper (J:=J) upper nest projection).symbols≤200000*(upper.symbols+nest.symbols+projection.symbols+I.size+J.size+1) := by
  have hRank := ContextUnaryClosure.negateClosedTail_symbols upper nest
  have hCase := ContextUnaryClosure.negateClosedTail_symbols (ContextUnaryClosure.negateClosedTail upper nest) projection
  have hEnd := ContextImplicationEnds.fromNegative_symbols J
    (ContextUnaryClosure.negateClosedTail (ContextUnaryClosure.negateClosedTail upper nest) projection)
  change (fromUpper (J:=J) upper nest projection).symbols≤_ at hEnd
  omega

theorem factor_cost (C B N P Q S K : Nat) :
    C*(B*K+N*K+(P+Q)*K+S*K+S*K+K)=(C*(B+N+P+Q+2*S+1))*K := by
  have hInner : B*K+N*K+(P+Q)*K+S*K+S*K+K=(B+N+P+Q+2*S+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  exact (congrArg (fun X => C*X) hInner).trans (Nat.mul_assoc C _ K).symm
theorem with_one_budget (X K : Nat) (hK : 1≤K) : K+X*K+1≤(X+2)*K := by
  simp only [Nat.add_mul]
  omega
end MlkPsim.LK.ClosedBoundaryCase
