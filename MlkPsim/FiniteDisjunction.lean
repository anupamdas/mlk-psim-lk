import MlkPsim.ConjunctionExtraction

namespace MlkPsim.LK.FiniteDisjunction

def formula {α : Type} (F : α → Formula) : List α → Formula
  | [] => .bot
  | x::xs => .disj (F x) (formula F xs)

theorem size {α : Type} (F : α → Formula) (xs : List α) (K : Nat) (h : ∀x,x∈xs → (F x).size≤K) :
    (formula F xs).size≤(xs.length+1)*(K+1) := by
  induction xs with
  | nil => simp only [formula,Formula.size,List.length_nil,Nat.zero_add,Nat.one_mul]; omega
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [formula,Formula.size,List.length_cons,Nat.add_mul,Nat.one_mul] at ht ⊢
    omega

def inject {α : Type} [DecidableEq α] (F : α → Formula) : (xs : List α) → (x : α) → x∈xs → Proof [F x] [formula F xs]
  | [],_,h => False.elim (by simp at h)
  | y::ys,x,h => if hxy : x=y then .orR _ _ (.ax (F x) (by simp) (by simp [hxy]))
    else .orR _ _ (.weak (inject F ys x (List.mem_cons.mp h |>.resolve_left hxy))
      (fun _ ha => ha) (by intro a ha; simp only [List.mem_cons] at ha ⊢; exact Or.inr ha))

theorem inject_symbols {α : Type} [DecidableEq α] (F : α → Formula) (xs : List α) (x : α) (hx : x∈xs) (K : Nat)
    (hF : ∀y,y∈xs → (F y).size≤K) : (inject F xs x hx).symbols≤(xs.length+1)^2*(6*(K+1)) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hs := size F ys K (fun z hz => hF z (by simp [hz]))
    have hy := hF y (by simp)
    have hxf := hF x hx
    simp only [inject]
    split
    · simp only [Proof.symbols,formula,Formula.size,ctxSize_cons,show ctxSize []=0 from rfl,List.length_cons]
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm ys.length 6] at hs ⊢
      omega
    · rename_i hxy
      have ht := ih (List.mem_cons.mp hx |>.resolve_left hxy) (fun z hz => hF z (by simp [hz]))
      simp only [Proof.symbols,formula,Formula.size,ctxSize_cons,show ctxSize []=0 from rfl,List.length_cons]
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm ys.length 6] at hs ht ⊢
      omega
end MlkPsim.LK.FiniteDisjunction
