import MlkPsim.SelectedNeighborhoodCounting
import MlkPsim.HalverCountingCertificates

/-! The LK counting part of the expander-to-halver implication. Actual graph
edge derivations and bipartiteness discharge the inclusion/disjointness work;
an actual expansion derivation then yields the reciprocal error bound. -/
namespace MlkPsim.LK.SelectedHalverCertificates
open Network.Bipartite.Halver NeighborhoodCounting PermutationCounting
open HalverCountingCertificates

/-- The expansion formula for the actual selected set and its actual finite
neighborhood. It remains a separate proof obligation. -/
def expansion (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (c : Bool) (B : Family r) : Formula :=
  HalverCountingCertificates.expansion r q k (selected side c B)
    (neighborhood E (selected side c B))

def conditional (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (c : Bool) (B : Family r)
    (edge : ∀ i j, E i j=true → side i=c → Proof [B i] [B j]) :
    Proof [upper r k B,expansion r q k side E c B]
      [upper r (k/q) (selected side c B)] :=
  fromSum r q k (selected side c B) (neighborhood E (selected side c B)) B
    (SelectedNeighborhoodCounting.selectedSum r side E hc c B edge)

/-- Once the exact expansion formula has a derivation, only the input upper
count bound remains as an antecedent. -/
def prove (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (c : Bool) (B : Family r)
    (edge : ∀ i j, E i j=true → side i=c → Proof [B i] [B j])
    (e : Proof [] [expansion r q k side E c B]) :
    Proof [upper r k B] [upper r (k/q) (selected side c B)] :=
  fromExpansion r q k (selected side c B) (neighborhood E (selected side c B)) B
    (SelectedNeighborhoodCounting.selectedSum r side E hc c B edge) e

private theorem sizeBudget_bound (r K P : Nat) :
    SelectedNeighborhoodCounting.sizeBudget (2^r) K≤2*(2^r)*(K+P+1) := by
  have hn : 1≤2^r := Nat.two_pow_pos r
  apply Nat.mul_le_mul (by omega) (by omega)

private theorem arithmetic_cost (r K P : Nat) :
    12*(2^78*(2^r)^64*SelectedNeighborhoodCounting.sizeBudget (2^r) K)≤
      2^83*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(K+P+1) := by
  have h := Nat.mul_le_mul_left (12*(2^78*(2^r)^64)) (sizeBudget_bound r K P)
  have he : 12*(2^78*(2^r)^64)*(2*(2^r)*(K+P+1))=
      (24*2^78)*(2^r)^65*(K+P+1) := by
    rw [Nat.pow_succ (2^r) 64,show (24:Nat)=12*2 from rfl]
    ac_rfl
  rw [he] at h
  have hc : 24*2^78≤2^83*(DisjointCountingRules.leafBudget+1) :=
    Nat.le_trans (by decide : 24*2^78≤2^83)
      (by
        have hl := Nat.mul_le_mul_left (2^83) (show 1≤DisjointCountingRules.leafBudget+1 by omega)
        simpa only [Nat.mul_one] using hl)
  have hp : (2^r)^65≤(2^r)^79 := Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide)
  exact Nat.le_trans (by simpa only [Nat.mul_assoc] using h)
    (Nat.mul_le_mul_right (K+P+1) (Nat.mul_le_mul hc hp))

theorem prove_symbols_polynomial (r q k : Nat) (side : Fin (2^r) → Bool)
    (E : Edge (2^r)) (hc : Crosses side E) (c : Bool) (B : Family r)
    (edge : ∀ i j, E i j=true → side i=c → Proof [B i] [B j])
    (e : Proof [] [expansion r q k side E c B])
    (K P : Nat) (hK : 1≤K) (hB : ∀ i, (B i).size≤K)
    (hp : ∀ i j he hi, (edge i j he hi).symbols≤P) :
    (prove r q k side E hc c B edge e).symbols≤e.symbols+
      2^166*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(K+P+1) := by
  have hsize := SelectedNeighborhoodCounting.sizeBudget_large (2^r) K
  have h := fromExpansion_symbols r q k (selected side c B)
    (neighborhood E (selected side c B)) B
    (SelectedNeighborhoodCounting.selectedSum r side E hc c B edge) e
    (SelectedNeighborhoodCounting.sizeBudget (2^r) K) (by omega)
    (fun i => Nat.le_trans (selected_size side c B K hK hB i) hsize.1)
    (fun i => Nat.le_trans
      (neighborhood_size E _ K hK (selected_size side c B K hK hB) i) hsize.2)
    (fun i => Nat.le_trans (hB i) hsize.1)
  have hs := SelectedNeighborhoodCounting.selectedSum_symbols_polynomial r side E hc c B edge K P hK hB hp
  have ha := arithmetic_cost r K P
  have hcoef := Nat.mul_le_mul_right
    ((DisjointCountingRules.leafBudget+1)*(2^r)^79*(K+P+1))
    (by decide : 4*2^163+2^83≤2^166)
  change (prove r q k side E hc c B edge e).symbols≤_ at h
  simp only [Nat.add_mul,Nat.mul_assoc] at hcoef hs ha h ⊢
  omega

theorem conclusion_eval (r q k : Nat) (side : Fin (2^r) → Bool) (c : Bool)
    (B : Family r) (v : Nat → Bool) (hq : 1≤q) :
    (upper r (k/q) (selected side c B)).beval v=true ↔
      q*Network.Counting.count (fun i => (selected side c B i).beval v)≤k :=
  reciprocal_upper_eval r q k (selected side c B) v hq

end MlkPsim.LK.SelectedHalverCertificates
