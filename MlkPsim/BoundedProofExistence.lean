import MlkPsim.GlobalCounting

namespace MlkPsim.LK.BoundedProofExistence

theorem compose_uniform {A B : Formula} (p : Proof [] [A]) (rule : Proof [A] [B]) (P Q : Nat) (S : Nat → Prop)
    (hp : ∀K,S K → p.symbols≤P*K) (hq : ∀K,S K → rule.symbols≤Q*K) :
    ∃s : Proof [] [B],∀K,S K → s.symbols≤(P+4*Q)*K := by
  refine ⟨rule.applyUnder p,?_⟩
  intro K hS
  have hs : (rule.applyUnder p).symbols≤p.symbols+4*rule.symbols := GlobalCounting.applyUnder_symbols_le rule p
  have hb := Nat.le_trans hs (Nat.add_le_add (hp K hS) (Nat.mul_le_mul_left 4 (hq K hS)))
  have he : P*K+4*(Q*K)=(P+4*Q)*K := by simp only [Nat.add_mul,Nat.mul_assoc]
  exact Nat.le_trans hb (Nat.le_of_eq he)
end MlkPsim.LK.BoundedProofExistence
