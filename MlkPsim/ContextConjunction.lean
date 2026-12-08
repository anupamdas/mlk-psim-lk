import MlkPsim.ClosedConjunction

namespace MlkPsim.LK.ContextConjunction
open HistogramAllSubsetsCertificates (conjunction)

def prove {α : Type} {Γ : Context} (F : α → Formula) : (xs : List α) →
    (∀x,x∈xs → Proof Γ [F x]) → Proof Γ [conjunction F xs]
  | [],_ => .topR (by simp [conjunction])
  | x::xs,p => .andR _ _ (p x (by simp)) (prove F xs (fun y hy => p y (by simp [hy])))

theorem prove_symbols {α : Type} {Γ : Context} (F : α → Formula) (xs : List α)
    (p : ∀x,x∈xs → Proof Γ [F x]) (M : Nat) (hp : ∀x hx,(p x hx).symbols≤M) :
    (prove F xs p).symbols≤(xs.length+1)^2*(M+ctxSize Γ+2) := by
  induction xs with
  | nil => simp [prove,Proof.symbols,ctxSize,Formula.size,conjunction]
  | cons x xs ih =>
    have hx := hp x (by simp)
    have ht := ih (fun y hy => p y (by simp [hy])) (fun y hy => hp y (by simp [hy]))
    have hf (y : α) (hy : y∈x::xs) : (F y).size≤M := by
      have h := (p y hy).endSize_le_symbols
      simp only [ctxSize_cons,show ctxSize []=0 from rfl] at h
      exact Nat.le_trans (by omega) (hp y hy)
    have hfx := hf x (by simp)
    have hfs := SummaryConjunctionCertificates.conjunction_size F xs M (fun y hy => hf y (by simp [hy]))
    simp only [prove,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,List.length_cons,Formula.size]
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at ht hfs ⊢
    omega

def project {α : Type} [DecidableEq α] {Γ : Context} (F : α → Formula) :
    (xs : List α) → (x : α) → x∈xs → Proof (conjunction F xs::Γ) [F x]
  | [],_,h => False.elim (by simp at h)
  | y::ys,x,h => if hxy : x=y then
      .andL _ _ (.ax (F x) (by simp [hxy]) (by simp))
    else .andL _ _ (.weak (project F ys x (List.mem_cons.mp h |>.resolve_left hxy))
      (by intro a ha; simp only [List.mem_cons] at ha ⊢; exact Or.inr ha)
      (fun _ ha => ha))

theorem project_symbols {α : Type} [DecidableEq α] {Γ : Context} (F : α → Formula)
    (xs : List α) (x : α) (hx : x∈xs) (B : Nat) (hF : ∀y,y∈xs → (F y).size≤B) :
    (project (Γ:=Γ) F xs x hx).symbols≤(xs.length+1)^2*(6*(B+ctxSize Γ+1)) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hs := SummaryConjunctionCertificates.conjunction_size F ys B (fun z hz => hF z (by simp [hz]))
    have hy := hF y (by simp)
    have hxF := hF x hx
    simp only [project]
    split
    · simp only [Proof.symbols,conjunction,Formula.size,ctxSize_cons,show ctxSize []=0 from rfl,List.length_cons]
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm ys.length 6] at hs ⊢
      omega
    · rename_i hxy
      have ht := ih (List.mem_cons.mp hx |>.resolve_left hxy) (fun z hz => hF z (by simp [hz]))
      simp only [Proof.symbols,conjunction,Formula.size,ctxSize_cons,show ctxSize []=0 from rfl,List.length_cons]
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm ys.length 6] at hs ht ⊢
      omega

end MlkPsim.LK.ContextConjunction
