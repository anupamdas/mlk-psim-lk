import MlkPsim.ContextFormulaMonotonicity

namespace MlkPsim.LK.NetworkFormulaMonotonicity
open Network
variable {n : Nat} {Γ : Context}

def layer (l : Layer n) (F G : FormulaWires n) (p : ∀i,Proof (F i::Γ) [G i]) (i : Fin n) :
    Proof (l.runFormula F i::Γ) [l.runFormula G i] :=
  if h : l.partner i=i then DAG.castProof (by simp only [Layer.runFormula,if_pos h])
    (by simp only [Layer.runFormula,if_pos h]) (p i)
  else if hh : l.high i=true then DAG.castProof (by simp only [Layer.runFormula,if_neg h,if_pos hh])
    (by simp only [Layer.runFormula,if_neg h,if_pos hh]) (ContextFormulaMonotonicity.disjunction (p i) (p (l.partner i)))
  else DAG.castProof (by simp only [Layer.runFormula,if_neg h,if_neg hh])
    (by simp only [Layer.runFormula,if_neg h,if_neg hh]) (ContextFormulaMonotonicity.conjunction (p (l.partner i)) (p i))

theorem layer_symbols (l : Layer n) (F G : FormulaWires n) (p : ∀i,Proof (F i::Γ) [G i]) (P : Nat)
    (hp : ∀i,(p i).symbols≤P) (i : Fin n) : (layer l F G p i).symbols≤20*P := by
  unfold layer
  split
  · simp only [DAG.castProof_symbols]
    exact Nat.le_trans (hp i) (by omega)
  · split
    · simp only [DAG.castProof_symbols]
      have h := ContextFormulaMonotonicity.disjunction_symbols (p i) (p (l.partner i))
      have h0 := hp i
      have h1 := hp (l.partner i)
      omega
    · simp only [DAG.castProof_symbols]
      have h := ContextFormulaMonotonicity.conjunction_symbols (p (l.partner i)) (p i)
      have h0 := hp i
      have h1 := hp (l.partner i)
      omega

def prove : (H : Net n) → (F G : FormulaWires n) → (∀i,Proof (F i::Γ) [G i]) →
    (i : Fin n) → Proof (H.runFormula F i::Γ) [H.runFormula G i]
  | .nil,_,_,p,i => p i
  | .layer l H,F,G,p,i => prove H (l.runFormula F) (l.runFormula G) (fun j => layer l F G p j) i
  | .perm s H,F,G,p,i => prove H (fun j => F (s.toFun j)) (fun j => G (s.toFun j)) (fun j => p (s.toFun j)) i

theorem prove_symbols (H : Net n) (F G : FormulaWires n) (p : ∀i,Proof (F i::Γ) [G i]) (P : Nat)
    (hp : ∀i,(p i).symbols≤P) (i : Fin n) : (prove H F G p i).symbols≤20^H.depth*P := by
  induction H generalizing F G p P with
  | nil => simpa only [prove,Net.depth,Nat.pow_zero,Nat.one_mul] using hp i
  | layer l H ih =>
    have h := ih (l.runFormula F) (l.runFormula G) (fun j => layer l F G p j) (20*P) (layer_symbols l F G p P hp)
    simpa only [prove,Net.depth,Nat.pow_succ,Nat.mul_assoc] using h
  | perm s H ih =>
    have h := ih (fun j => F (s.toFun j)) (fun j => G (s.toFun j)) (fun j => p (s.toFun j)) P (fun j => hp (s.toFun j))
    exact Nat.le_trans h (Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by decide : 1≤20) (Nat.le_succ H.depth)))
end MlkPsim.LK.NetworkFormulaMonotonicity
