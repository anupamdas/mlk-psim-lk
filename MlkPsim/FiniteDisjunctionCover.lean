import MlkPsim.FiniteDisjunction

namespace MlkPsim.LK.FiniteDisjunction

noncomputable def coverProof {α : Type} [DecidableEq α] (A : Formula) (F : α → Formula) (xs : List α)
    (h : A=.bot ∨ ∃x,x∈xs ∧ F x=A) : Proof [A] [formula F xs] := by
  classical
  by_cases hBot : A=.bot
  · exact DAG.castProof (by rw [hBot]) rfl (.botL (by simp))
  · have he : ∃x,x∈xs ∧ F x=A := h.resolve_left hBot
    let x := Classical.choose he
    have hp := Classical.choose_spec he
    exact DAG.castProof (by rw [hp.2]) rfl (inject F xs x hp.1)

theorem coverProof_symbols {α : Type} [DecidableEq α] (A : Formula) (F : α → Formula) (xs : List α)
    (h : A=.bot ∨ ∃x,x∈xs ∧ F x=A) (B : Nat) (hF : ∀x,x∈xs → (F x).size≤B) :
    (coverProof A F xs h).symbols≤((xs.length+1)^2*6+(xs.length+1)+3)*(B+1) := by
  unfold coverProof
  split
  · simp only [DAG.castProof_symbols,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
    have hs := size F xs B hF
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at hs ⊢
    omega
  · simp only [DAG.castProof_symbols]
    apply Nat.le_trans (m:=(xs.length+1)^2*(6*(B+1)))
    · apply inject_symbols F xs _ _ B hF
    · have hs := Nat.mul_le_mul_right (B+1) (Nat.le_add_right ((xs.length+1)^2*6) ((xs.length+1)+3))
      simpa only [Nat.add_assoc,Nat.mul_assoc] using hs

theorem covered_size {α : Type} (A : Formula) (F : α → Formula) (xs : List α)
    (h : A=.bot ∨ ∃x,x∈xs ∧ F x=A) (B : Nat) (hB : 1≤B) (hF : ∀x,x∈xs → (F x).size≤B) : A.size≤B := by
  rcases h with h | ⟨x,hx,he⟩
  · rw [h,Formula.size]
    exact hB
  · rw [←he]
    exact hF x hx
end MlkPsim.LK.FiniteDisjunction
