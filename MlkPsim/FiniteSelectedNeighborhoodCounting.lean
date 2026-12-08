import MlkPsim.FinitePaddedDisjointCounting
import MlkPsim.SelectedNeighborhoodCounting

namespace MlkPsim.LK.FiniteSelectedNeighborhoodCounting
open CarrySave BalancedCarrySave PermutationCounting Network.Bipartite.Halver NeighborhoodCounting
open SelectedNeighborhoodCounting (sizeBudget localBudget)
def formula (r : Nat) {m : Nat} (side : Fin m → Bool) (E : Edge m) (c : Bool) (B : Fin m → Formula) :=
  FinitePaddedDisjointCounting.formula r (selected side c B) (neighborhood E (selected side c B)) B
def selectedSum (r : Nat) {m : Nat} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E) (c : Bool) (B : Fin m → Formula)
    (p : ∀i j,E i j=true → side i=c → Proof [B i] [B j]) : Proof [] [formula r side E c B] :=
  FinitePaddedDisjointCounting.ofProofs r _ _ _ (selectedIncluded side c B) (neighborIncluded side E c B p) (disjoint side E c B hc)
theorem selectedSum_symbols (r K P : Nat) {m : Nat} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E) (c : Bool) (B : Fin m → Formula)
    (p : ∀i j,E i j=true → side i=c → Proof [B i] [B j]) (hK : 1≤K) (hB : ∀i,(B i).size≤K)
    (hp : ∀i j he hi,(p i j he hi).symbols≤P) : (selectedSum r side E hc c B p).symbols≤
      2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77*(sizeBudget m K+localBudget m K P+4) := by
  have hk := SelectedNeighborhoodCounting.sizeBudget_large m K
  apply FinitePaddedDisjointCounting.ofProofs_symbols r (sizeBudget m K) (localBudget m K P) _ _ _ _ _ _ (by omega)
  · exact fun i => Nat.le_trans (selected_size side c B K hK hB i) hk.1
  · exact fun i => Nat.le_trans (neighborhood_size E _ K hK (selected_size side c B K hK hB) i) hk.2
  · exact fun i => Nat.le_trans (hB i) hk.1
  · intro i; have h := selectedIncluded_symbols side c B K hK hB i
    unfold localBudget; omega
  · intro i; have h := neighborIncluded_symbols side E c B p K P hK hB hp i
    unfold localBudget; omega
  · intro i; have h := disjoint_symbols side E c B hc K hK hB i
    unfold localBudget; omega
theorem sizeBudget_mono (m N K : Nat) (hm : m≤N) : sizeBudget m K≤sizeBudget N K :=
  Nat.mul_le_mul_right (K+1) (Nat.add_le_add_right hm 1)
theorem localBudget_mono (m N K P : Nat) (hm : m≤N) : localBudget m K P≤localBudget N K P := by
  have h0 := Nat.mul_le_mul_right (P+K+2) (Nat.add_le_add_right hm 1)
  have h1 := Nat.mul_le_mul_right (2*K+3) (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  have h2 := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hm 1)
  have h3 := Nat.mul_le_mul_right (K+1) hm
  unfold localBudget; omega
theorem budget_polynomial (r K P : Nat) {m : Nat} (hm : m≤2^r) :
    sizeBudget m K+localBudget m K P+4≤256*(2^r)^2*(K+P+1) := by
  have h0 := sizeBudget_mono m (2^r) K hm
  have h1 := localBudget_mono m (2^r) K P hm
  have h2 := SelectedNeighborhoodCounting.budget_polynomial r K P
  have h3 : 1≤(2^r)^2*(K+P+1) := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos r)) (by omega)
  simp only [Nat.mul_assoc] at h2 ⊢
  omega
theorem selectedSum_symbols_polynomial (r K P : Nat) {m : Nat} (hm : m≤2^r) (side : Fin m → Bool) (E : Edge m)
    (hc : Crosses side E) (c : Bool) (B : Fin m → Formula) (p : ∀i j,E i j=true → side i=c → Proof [B i] [B j])
    (hK : 1≤K) (hB : ∀i,(B i).size≤K) (hp : ∀i j he hi,(p i j he hi).symbols≤P) :
    (selectedSum r side E hc c B p).symbols≤2^164*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(K+P+1) := by
  have h0 := selectedSum_symbols r K P side E hc c B p hK hB hp
  have h1 := Nat.mul_le_mul_left (2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77) (budget_polynomial r K P hm)
  have he (A L n H : Nat) : A*L*n^77*(256*n^2*H)=(A*256)*L*n^79*H := by
    rw [show (79:Nat)=77+2 from rfl,Nat.pow_add]
    ac_rfl
  rw [he,show (2^156:Nat)*256=2^164 by decide] at h1
  exact Nat.le_trans h0 h1
end MlkPsim.LK.FiniteSelectedNeighborhoodCounting
