import MlkPsim.NeighborhoodCounting
import MlkPsim.FiniteDisjointCounting

/-!
Global selected-set plus neighborhood counting, assembled from actual LK
edge proofs and bipartiteness. The final count inequality has no inclusion
or disjointness premise left. Only expansion remains for the halver step.
-/
namespace MlkPsim.LK.SelectedNeighborhoodCounting
open Network.Bipartite.Halver NeighborhoodCounting PermutationCounting

def formula (r : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (c : Bool) (B : Family r) : Formula :=
  FiniteDisjointCounting.formula r (selected side c B)
    (neighborhood E (selected side c B)) B

def selectedSum (r : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (c : Bool) (B : Family r)
    (p : ∀ i j, E i j=true → side i=c → Proof [B i] [B j]) :
    Proof [] [formula r side E c B] :=
  FiniteDisjointCounting.ofProofs r (selected side c B)
    (neighborhood E (selected side c B)) B
    (selectedIncluded side c B) (neighborIncluded side E c B p) (disjoint side E c B hc)

def sizeBudget (m K : Nat) : Nat := (m+1)*(K+1)

def localBudget (m K P : Nat) : Nat :=
  (2*K+1)+((m+1)*(P+K+2)+(m+1)^2*(2*K+3))+
    (2*(m+1)+(m+1)^2*(2*K+3)+K+m*(K+1)+2)

theorem sizeBudget_large (m K : Nat) : K≤sizeBudget m K ∧
    m*(K+1)+1≤sizeBudget m K := by
  simp only [sizeBudget,Nat.add_mul,Nat.one_mul]
  omega

theorem selectedSum_symbols (r : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (c : Bool) (B : Family r)
    (p : ∀ i j, E i j=true → side i=c → Proof [B i] [B j])
    (K P : Nat) (hK : 1≤K) (hB : ∀ i, (B i).size≤K)
    (hp : ∀ i j he hi, (p i j he hi).symbols≤P) :
    (selectedSum r side E hc c B p).symbols≤
      2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77*
        (sizeBudget (2^r) K+localBudget (2^r) K P+1) := by
  have hk := sizeBudget_large (2^r) K
  apply FiniteDisjointCounting.ofProofs_symbols_polynomial r (selected side c B)
    (neighborhood E (selected side c B)) B
    (selectedIncluded side c B) (neighborIncluded side E c B p) (disjoint side E c B hc)
    (sizeBudget (2^r) K) (localBudget (2^r) K P) (by omega)
  · intro i
    exact Nat.le_trans (selected_size side c B K hK hB i) hk.1
  · intro i
    exact Nat.le_trans (neighborhood_size E _ K hK (selected_size side c B K hK hB) i) hk.2
  · intro i
    exact Nat.le_trans (hB i) hk.1
  · intro i
    have h := selectedIncluded_symbols side c B K hK hB i
    unfold localBudget
    omega
  · intro i
    have h := neighborIncluded_symbols side E c B p K P hK hB hp i
    unfold localBudget
    omega
  · intro i
    have h := disjoint_symbols side E c B hc K hK hB i
    unfold localBudget
    omega

private theorem scaled (a b t H c : Nat) (ha : a≤t) (hb : b≤c*H) :
    a*b≤c*(t*H) := by
  calc
    a*b≤t*(c*H) := Nat.mul_le_mul ha hb
    _=c*(t*H) := by ac_rfl

private theorem budget_square (m K P : Nat) :
    sizeBudget m K+localBudget m K P+1≤32*((m+1)^2*(K+P+1)) := by
  let H := K+P+1
  let t := (m+1)^2
  let X := t*H
  have ht1 : 1≤t := by dsimp [t]; exact Nat.pow_pos (by omega)
  have htm : m+1≤t := by
    dsimp [t]
    have h := Nat.mul_le_mul_left (m+1) (show 1≤m+1 by omega)
    simpa only [Nat.mul_one,Nat.pow_two] using h
  have hH : 1≤H := by dsimp [H]; omega
  have hX : 1≤X := Nat.mul_le_mul ht1 hH
  have hsize : sizeBudget m K≤X := by
    exact Nat.mul_le_mul htm (show K+1≤H by dsimp [H]; omega)
  have hKX : K≤X := by
    have h := scaled 1 K t H 1 ht1 (by dsimp [H]; omega)
    simpa only [Nat.one_mul] using h
  have ha := scaled (m+1) (P+K+2) t H 2 htm (by dsimp [H]; omega)
  have hb := scaled t (2*K+3) t H 3 (Nat.le_refl _) (by dsimp [H]; omega)
  have hc := scaled (m+1) 2 t H 2 htm (by omega)
  have hd := scaled m (K+1) t H 1 (by omega) (by dsimp [H]; omega)
  change sizeBudget m K+localBudget m K P+1≤32*X
  change (m+1)*(P+K+2)≤2*X at ha
  change (m+1)^2*(2*K+3)≤3*X at hb
  change (m+1)*2≤2*X at hc
  change m*(K+1)≤1*X at hd
  unfold localBudget
  rw [Nat.mul_comm (m+1) 2] at hc
  omega

/-- All neighborhood overhead is polynomial in the number of original wires;
no truth table is taken over those wires. -/
theorem budget_polynomial (r K P : Nat) :
    sizeBudget (2^r) K+localBudget (2^r) K P+1≤128*(2^r)^2*(K+P+1) := by
  have hn : 1≤2^r := Nat.pow_pos (by decide)
  have hs : (2^r+1)^2≤4*(2^r)^2 := by
    have h := Nat.mul_le_mul (show 2^r+1≤2*(2^r) by omega)
      (show 2^r+1≤2*(2^r) by omega)
    have he (n : Nat) : (2*n)*(2*n)=4*n^2 := by
      calc
        (2*n)*(2*n)=(2*2)*(n*n) := by ac_rfl
        _=4*n^2 := by rw [Nat.pow_two]
    rw [he] at h
    simpa only [Nat.pow_two] using h
  have h := Nat.mul_le_mul_right (K+P+1) hs
  have hm := Nat.mul_le_mul_left 32 h
  exact Nat.le_trans (budget_square (2^r) K P) (by
    simpa only [←Nat.mul_assoc] using hm)

theorem selectedSum_symbols_polynomial (r : Nat) (side : Fin (2^r) → Bool)
    (E : Edge (2^r)) (hc : Crosses side E) (c : Bool) (B : Family r)
    (p : ∀ i j, E i j=true → side i=c → Proof [B i] [B j])
    (K P : Nat) (hK : 1≤K) (hB : ∀ i, (B i).size≤K)
    (hp : ∀ i j he hi, (p i j he hi).symbols≤P) :
    (selectedSum r side E hc c B p).symbols≤
      2^163*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(K+P+1) := by
  have h := Nat.mul_le_mul_left
    (2^156*(DisjointCountingRules.leafBudget+1)*(2^r)^77) (budget_polynomial r K P)
  have he (A L n H : Nat) : A*L*n^77*(128*n^2*H)=(A*128)*L*n^79*H := by
    rw [show 79=77+2 by decide,Nat.pow_add]
    ac_rfl
  rw [he,show (2^156:Nat)*128=2^163 by decide] at h
  exact Nat.le_trans (selectedSum_symbols r side E hc c B p K P hK hB hp) h

end MlkPsim.LK.SelectedNeighborhoodCounting
