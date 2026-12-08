import MlkPsim.SummaryConjunctionCertificates

namespace MlkPsim.LK.ClosedConjunction
open HistogramAllSubsetsCertificates (conjunction)

def prove {α : Type} (F : α → Formula) : (xs : List α) → (∀x, x∈xs → Proof [] [F x]) → Proof [] [conjunction F xs]
  | [], _ => .topR (by simp [conjunction])
  | x::xs, p => .andR _ _ (p x (by simp)) (prove F xs (fun y hy => p y (by simp [hy])))

theorem prove_symbols {α : Type} (F : α → Formula) (xs : List α) (p : ∀x, x∈xs → Proof [] [F x])
    (M : Nat) (hp : ∀x hx, (p x hx).symbols≤M) :
    (prove F xs p).symbols≤(xs.length+1)^2*(M+2) := by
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

end MlkPsim.LK.ClosedConjunction
