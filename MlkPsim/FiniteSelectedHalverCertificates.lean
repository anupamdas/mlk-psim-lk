import MlkPsim.FiniteSelectedNeighborhoodCounting
import MlkPsim.FiniteHalverCountingCertificates

namespace MlkPsim.LK.FiniteSelectedHalverCertificates
open CarrySave BalancedCarrySave PermutationCounting Network.Bipartite.Halver NeighborhoodCounting
open FiniteHalverCountingCertificates
def expansion (r q k : Nat) {m : Nat} (side : Fin m → Bool) (E : Edge m) (c : Bool) (B : Fin m → Formula) :=
  FiniteHalverCountingCertificates.expansion r q k (selected side c B) (neighborhood E (selected side c B))
def prove (r q k : Nat) {m : Nat} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E) (c : Bool) (B : Fin m → Formula)
    (edge : ∀i j,E i j=true → side i=c → Proof [B i] [B j]) (e : Proof [] [expansion r q k side E c B]) :
    Proof [upper r k B] [upper r (k/q) (selected side c B)] :=
  fromExpansion r q k (selected side c B) (neighborhood E (selected side c B)) B
    (FiniteSelectedNeighborhoodCounting.selectedSum r side E hc c B edge) e
private theorem arithmetic_cost (r K P : Nat) {m : Nat} (hm : m≤2^r) :
    12*(2^78*(2^r)^64*SelectedNeighborhoodCounting.sizeBudget m K)≤
      2^83*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(K+P+1) := by
  have hn : 1≤2^r := Nat.two_pow_pos r
  have hs : SelectedNeighborhoodCounting.sizeBudget m K≤2*(2^r)*(K+P+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h0 := Nat.mul_le_mul_left (12*(2^78*(2^r)^64)) hs
  have he : 12*(2^78*(2^r)^64)*(2*(2^r)*(K+P+1))=(24*2^78)*(2^r)^65*(K+P+1) := by
    rw [Nat.pow_succ (2^r) 64,show (24:Nat)=12*2 from rfl]
    ac_rfl
  rw [he] at h0
  have hc : 24*2^78≤2^83*(DisjointCountingRules.leafBudget+1) :=
    Nat.le_trans (by decide : 24*2^78≤2^83) (by
      have h := Nat.mul_le_mul_left (2^83) (show 1≤DisjointCountingRules.leafBudget+1 by omega)
      simpa only [Nat.mul_one] using h)
  have hp : (2^r)^65≤(2^r)^79 := Nat.pow_le_pow_right hn (by decide)
  exact Nat.le_trans (by simpa only [Nat.mul_assoc] using h0) (Nat.mul_le_mul_right (K+P+1) (Nat.mul_le_mul hc hp))
theorem prove_symbols (r q k K P : Nat) {m : Nat} (hm : m≤2^r) (side : Fin m → Bool) (E : Edge m)
    (hc : Crosses side E) (c : Bool) (B : Fin m → Formula) (edge : ∀i j,E i j=true → side i=c → Proof [B i] [B j])
    (e : Proof [] [expansion r q k side E c B]) (hK : 1≤K) (hB : ∀i,(B i).size≤K)
    (hp : ∀i j he hi,(edge i j he hi).symbols≤P) : (prove r q k side E hc c B edge e).symbols≤
      e.symbols+2^167*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(K+P+1) := by
  have hsize := SelectedNeighborhoodCounting.sizeBudget_large m K
  have h := fromExpansion_symbols r q k (selected side c B) (neighborhood E (selected side c B)) B
    (FiniteSelectedNeighborhoodCounting.selectedSum r side E hc c B edge) e (SelectedNeighborhoodCounting.sizeBudget m K) (by omega)
    (fun i => Nat.le_trans (selected_size side c B K hK hB i) hsize.1)
    (fun i => Nat.le_trans (neighborhood_size E _ K hK (selected_size side c B K hK hB) i) hsize.2)
    (fun i => Nat.le_trans (hB i) hsize.1)
  have h0 := Nat.mul_le_mul_left 4 (FiniteSelectedNeighborhoodCounting.selectedSum_symbols_polynomial r K P hm side E hc c B edge hK hB hp)
  have h1 := arithmetic_cost r K P hm
  have h2 := Nat.mul_le_mul_right ((DisjointCountingRules.leafBudget+1)*(2^r)^79*(K+P+1))
    (by decide : 4*2^164+2^83≤2^167)
  change (prove r q k side E hc c B edge e).symbols≤_ at h
  simp only [Nat.mul_assoc,Nat.add_mul] at h h0 h1 h2 ⊢
  omega
end MlkPsim.LK.FiniteSelectedHalverCertificates
