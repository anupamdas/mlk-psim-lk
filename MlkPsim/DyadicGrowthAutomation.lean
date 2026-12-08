import Lean
import MlkPsim.DyadicGrowth
import MlkPsim.InnerScaleForest

/-! A proof-producing closure tactic. It unfolds only expressions depending on
the two width variables. Closed seed constants are never evaluated. -/
namespace MlkPsim.DyadicGrowth
open Lean Meta Elab Tactic

private def depends (i j e : Expr) : Bool :=
  e.hasAnyFVar (fun id => id==i.fvarId! || id==j.fvarId!)
private def binary? (e : Expr) (names : List Name) : Option (Expr × Expr) :=
  match e.getAppFn with
  | .const name _ =>
    if names.contains name && e.getAppNumArgs≥2 then
      let a := e.getAppArgs
      some (a[a.size-2]!,a[a.size-1]!)
    else none
  | _ => none

private partial def linearProof (i j e : Expr) (fuel : Nat) : MetaM Expr := do
  if fuel==0 then throwError "linear_growth: unfolding limit at {e}"
  let e := (←instantiateMVars e).headBeta
  if !(depends i j e) then return ←mkAppM ``linear_const #[e]
  if e==i then return mkConst ``linear_left
  if e==j then return mkConst ``linear_right
  if let some (a,b) := binary? e [``Nat.add,``HAdd.hAdd] then
    return ←mkAppM ``linear_add #[←linearProof i j a (fuel-1),←linearProof i j b (fuel-1)]
  if let some (a,b) := binary? e [``Nat.mul,``HMul.hMul] then
    if !(depends i j a) then return ←mkAppM ``linear_mul_left #[a,←linearProof i j b (fuel-1)]
    if !(depends i j b) then return ←mkAppM ``linear_mul_right #[b,←linearProof i j a (fuel-1)]
    throwError "linear_growth: product of varying terms {e}"
  if e.isAppOfArity ``Nat.succ 1 then
    return ←mkAppM ``linear_add #[←linearProof i j e.appArg! (fuel-1),←mkAppM ``linear_const #[mkNatLit 1]]
  if let some e' ←unfoldDefinition? e (ignoreTransparency := true) then
    if e' != e then return ←linearProof i j e' (fuel-1)
  throwError "linear_growth: unsupported expression {e}"

private partial def boundProof (i j e : Expr) (fuel : Nat) : MetaM Expr := do
  if fuel==0 then throwError "dyadic_growth: unfolding limit at {e}"
  let e := (←instantiateMVars e).headBeta
  if !(depends i j e) then return ←mkAppM ``constant #[e]
  if e==i || e==j then return ←mkAppM ``of_linear #[←linearProof i j e fuel]
  if let some (a,b) := binary? e [``Nat.add,``HAdd.hAdd] then
    return ←mkAppM ``add #[←boundProof i j a (fuel-1),←boundProof i j b (fuel-1)]
  if let some (a,b) := binary? e [``Nat.mul,``HMul.hMul] then
    return ←mkAppM ``mul #[←boundProof i j a (fuel-1),←boundProof i j b (fuel-1)]
  if let some (a,b) := binary? e [``Nat.pow,``HPow.hPow] then
    if !(depends i j b) then return ←mkAppM ``power #[←boundProof i j a (fuel-1),b]
    if !(depends i j a) then return ←mkAppM ``constant_power #[a,←linearProof i j b (fuel-1)]
    throwError "dyadic_growth: varying base and exponent {e}"
  if e.isAppOfArity ``Nat.succ 1 then
    return ←mkAppM ``add #[←boundProof i j e.appArg! (fuel-1),←mkAppM ``constant #[mkNatLit 1]]
  if e.isAppOfArity ``Network.Counting.sum 2 then
    let args := e.getAppArgs
    if depends i j args[0]! then throwError "dyadic_growth: varying sum length {e}"
    return ←withLocalDeclD `t (mkApp (mkConst ``Fin) args[0]!) fun t => do
      let term := (mkApp args[1]! t).headBeta
      let f ←mkLambdaFVars #[t,i,j] term
      let h ←mkLambdaFVars #[t] (←boundProof i j term (fuel-1))
      mkAppM ``sum #[f,h]
  if e.isAppOfArity ``LK.InnerScaleForest.budget 6 then
    let h ←mkAppM ``LK.InnerScaleForest.budget_polynomial e.getAppArgs
    let rhs := (←inferType h).getAppArgs.back!
    let hp ←boundProof i j rhs (fuel-1)
    return ←mkAppM ``mono #[←mkLambdaFVars #[i,j] h,hp]
  if let some e' ←unfoldDefinition? e (ignoreTransparency := true) then
    if e' != e then return ←boundProof i j e' (fuel-1)
  throwError "dyadic_growth: unsupported expression {e}"

private def closeGrowth (linear : Bool) : TacticM Unit := withMainContext do
  let goal ←getMainGoal
  let target ←instantiateMVars (←goal.getType)
  let name := if linear then ``Linear else ``Bound
  unless target.isAppOfArity name 1 do throwError "expected {name} applied to a function"
  lambdaTelescope target.appArg! fun vars body => do
    unless vars.size==2 do throwError "expected two width variables"
    let p ←if linear then linearProof vars[0]! vars[1]! body 256 else boundProof vars[0]! vars[1]! body 256
    unless ←isDefEq (←inferType p) target do throwError "growth closure returned a different type"
    goal.assign p
    replaceMainGoal []

elab "linear_growth" : tactic => closeGrowth true
elab "dyadic_growth" : tactic => closeGrowth false

end MlkPsim.DyadicGrowth
