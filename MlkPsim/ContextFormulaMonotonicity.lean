import MlkPsim.NetworkFormulaRun

namespace MlkPsim.LK.ContextFormulaMonotonicity

def conjunction {Γ : Context} {A B C D : Formula} (p : Proof (A::Γ) [C]) (q : Proof (B::Γ) [D]) :
    Proof ((Formula.conj A B)::Γ) [.conj C D] :=
  .andL A B (.andR C D
    (.weak p (by intro F hF; simp only [List.mem_cons] at hF ⊢; rcases hF with h | h; exact Or.inl h; exact Or.inr (Or.inr h)) (fun _ h => h))
    (.weak q (by intro F hF; simp only [List.mem_cons] at hF ⊢; rcases hF with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)) (fun _ h => h)))

def disjunction {Γ : Context} {A B C D : Formula} (p : Proof (A::Γ) [C]) (q : Proof (B::Γ) [D]) :
    Proof ((Formula.disj A B)::Γ) [.disj C D] :=
  .orL A B (.orR C D (.weak p (fun _ h => h) (by intro F hF; simp only [List.mem_cons,List.not_mem_nil,or_false] at hF ⊢; exact Or.inl hF)))
    (.orR C D (.weak q (fun _ h => h) (by intro F hF; simp only [List.mem_cons,List.not_mem_nil,or_false] at hF ⊢; exact Or.inr hF)))

theorem conjunction_symbols {Γ : Context} {A B C D : Formula} (p : Proof (A::Γ) [C]) (q : Proof (B::Γ) [D]) :
    (conjunction p q).symbols≤10*(p.symbols+q.symbols) := by
  have hp := p.endSize_le_symbols
  have hq := q.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp hq
  simp only [conjunction,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
  omega

theorem disjunction_symbols {Γ : Context} {A B C D : Formula} (p : Proof (A::Γ) [C]) (q : Proof (B::Γ) [D]) :
    (disjunction p q).symbols≤10*(p.symbols+q.symbols) := by
  have hp := p.endSize_le_symbols
  have hq := q.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp hq
  simp only [disjunction,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero,Formula.size]
  omega
end MlkPsim.LK.ContextFormulaMonotonicity
