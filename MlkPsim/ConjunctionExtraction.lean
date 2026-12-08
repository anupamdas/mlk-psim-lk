import MlkPsim.ConjunctionContext

namespace MlkPsim.LK.ConjunctionContext
open HistogramAllSubsetsCertificates (conjunction)

theorem member_size {α : Type} (F : α → Formula) (xs : List α) (x : α) (hx : x∈xs) :
    (F x).size≤(conjunction F xs).size := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x
      simp only [conjunction,Formula.size]
      omega
    · have hs := ih h
      simp only [conjunction,Formula.size]
      omega

def projectLeft {α : Type} [DecidableEq α] (F : α → Formula) (xs : List α) (B : Formula) (x : α) (hx : x∈xs) :
    Proof [Formula.conj (conjunction F xs) B] [F x] :=
  left B (ContextConjunction.project (Γ:=[]) F xs x hx)
def projectRight {α : Type} [DecidableEq α] (A : Formula) (F : α → Formula) (xs : List α) (x : α) (hx : x∈xs) :
    Proof [Formula.conj A (conjunction F xs)] [F x] :=
  right A (ContextConjunction.project (Γ:=[]) F xs x hx)

theorem projectLeft_symbols {α : Type} [DecidableEq α] (F : α → Formula) (xs : List α) (B : Formula) (x : α) (hx : x∈xs) :
    (projectLeft F xs B x hx).symbols≤((xs.length+1)^2*6+4)*((Formula.conj (conjunction F xs) B).size+1) := by
  let S := (Formula.conj (conjunction F xs) B).size
  have hf (y : α) (hy : y∈xs) : (F y).size≤S := by
    have h := member_size F xs y hy
    dsimp only [S,Formula.size]
    omega
  have hp := ContextConjunction.project_symbols (Γ:=[]) F xs x hx S hf
  have hs := left_symbols B (ContextConjunction.project (Γ:=[]) F xs x hx)
  change (projectLeft F xs B x hx).symbols≤_ at hs
  have hxF := hf x hx
  change (projectLeft F xs B x hx).symbols≤((xs.length+1)^2*6+4)*(S+1)
  simp only [show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hp hs ⊢
  change (projectLeft F xs B x hx).symbols≤_ at hs
  change (ContextConjunction.project (Γ:=[]) F xs x hx).symbols≤_ at hp
  omega

theorem projectRight_symbols {α : Type} [DecidableEq α] (A : Formula) (F : α → Formula) (xs : List α) (x : α) (hx : x∈xs) :
    (projectRight A F xs x hx).symbols≤((xs.length+1)^2*6+4)*((Formula.conj A (conjunction F xs)).size+1) := by
  let S := (Formula.conj A (conjunction F xs)).size
  have hf (y : α) (hy : y∈xs) : (F y).size≤S := by
    have h := member_size F xs y hy
    dsimp only [S,Formula.size]
    omega
  have hp := ContextConjunction.project_symbols (Γ:=[]) F xs x hx S hf
  have hs := right_symbols A (ContextConjunction.project (Γ:=[]) F xs x hx)
  change (projectRight A F xs x hx).symbols≤_ at hs
  have hxF := hf x hx
  change (projectRight A F xs x hx).symbols≤((xs.length+1)^2*6+4)*(S+1)
  simp only [show ctxSize []=0 from rfl,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hp hs ⊢
  omega
end MlkPsim.LK.ConjunctionContext
