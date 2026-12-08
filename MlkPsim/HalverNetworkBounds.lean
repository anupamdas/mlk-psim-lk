import MlkPsim.HalverNetworkCertificates

/-! Polynomial symbol accounting for the actual one- and zero-error LK
certificates. The supplied expansion derivation is charged explicitly and
linearly. Every other term is polynomial for logarithmic schedule depth. -/
namespace MlkPsim.LK.HalverNetworkBounds
open Network Network.Bipartite Network.Bipartite.Halver
open HalverNetworkCertificates HalverSelections

def constantBase : Nat := CountingSplit.splitLeafBudget+ComplementCounting.leafBudget+
  DisjointCountingRules.leafBudget

def budgetConstant : Nat := constantBase+1

private theorem edge_data_bound (d K : Nat) (hK : 1≤K) :
    2^d*K+edgeBudget d K+1≤2^7*(d+1)*(2^d*K) := by
  have hM : 1≤2^d*K := Nat.mul_pos (Nat.two_pow_pos d) hK
  have hMT : 2^d*K≤(d+1)*(2^d*K) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^d*K) (show 1≤d+1 by omega)
  have hfirst := Nat.mul_le_mul_left (40*(d+1)) (show 2^d*K+1≤2*(2^d*K) by omega)
  have he : 40*(d+1)*(2*(2^d*K))=80*((d+1)*(2^d*K)) := by
    rw [show (80:Nat)=40*2 from rfl]
    ac_rfl
  rw [he] at hfirst
  unfold edgeBudget
  simp only [show (2^7:Nat)=128 from rfl,Nat.mul_assoc] at hfirst ⊢
  omega

private theorem selected_budget (r d K : Nat) (hK : 1≤K) :
    2^166*(DisjointCountingRules.leafBudget+1)*(2^r)^79*
      (2^d*K+edgeBudget d K+1)≤
    2^173*budgetConstant*(2^r)^86*(d+1)*2^d*K := by
  have h := Nat.mul_le_mul_left
    (2^166*(DisjointCountingRules.leafBudget+1)*(2^r)^79) (edge_data_bound d K hK)
  have he : 2^166*(DisjointCountingRules.leafBudget+1)*(2^r)^79*
      (2^7*(d+1)*(2^d*K))=
      2^173*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(d+1)*2^d*K := by
    rw [show (2^173:Nat)=2^166*2^7 by decide]
    ac_rfl
  rw [he] at h
  have hC : DisjointCountingRules.leafBudget+1≤budgetConstant := by
    unfold budgetConstant constantBase
    omega
  have hn : (2^r)^79≤(2^r)^86 := Nat.pow_le_pow_right (Nat.two_pow_pos r) (by decide)
  have h' := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (2^d)
    (Nat.mul_le_mul_right (d+1) (Nat.mul_le_mul (Nat.mul_le_mul_left (2^173) hC) hn)))
  exact Nat.le_trans h h'

theorem onesTotal_symbols (r k : Nat) (side : Fin (2^r) → Bool)
    (ss : List (Stage side)) (U : Wires (2^r)) (K : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) :
    (onesTotal r k side ss U).symbols≤
      2^177*budgetConstant*(2^r)^86*(ss.length+1)*2^ss.length*K := by
  have h := NetworkUpperCertificates.forward_symbols r k (network ss) U K hK hU
  simp only [network_depth] at h
  have hC : CountingSplit.splitLeafBudget+1≤budgetConstant := by
    unfold budgetConstant constantBase
    omega
  have hc := Nat.mul_le_mul (by decide : 2^175≤2^177) hC
  have hb := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (2^ss.length)
    (Nat.mul_le_mul_right (ss.length+1) (Nat.mul_le_mul_right ((2^r)^86) hc)))
  simpa only [onesTotal,DAG.castProof_symbols] using Nat.le_trans h hb

theorem zerosTotal_symbols (r k : Nat) (side : Fin (2^r) → Bool)
    (ss : List (Stage side)) (U : Wires (2^r)) (K : Nat) (hK : 1≤K)
    (hU : ∀ i, (U i).size+1≤K) :
    (zerosTotal r k side ss U).symbols≤
      2^177*budgetConstant*(2^r)^86*(ss.length+1)*2^ss.length*K := by
  have h := NetworkZeroUpperCertificates.forward_symbols r k (network ss) U K hK hU
  simp only [network_depth] at h
  have hC : NetworkComplementCounting.budgetConstant≤budgetConstant := by
    unfold NetworkComplementCounting.budgetConstant budgetConstant constantBase
    omega
  have hb := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (2^ss.length)
    (Nat.mul_le_mul_right (ss.length+1) (Nat.mul_le_mul_right ((2^r)^86)
      (Nat.mul_le_mul_left (2^177) hC))))
  simpa only [zerosTotal,DAG.castProof_symbols] using Nat.le_trans h hb

private theorem chain_budget (p t e C n d K : Nat)
    (hp : p≤2^177*C*n^86*(d+1)*2^d*K)
    (ht : t≤e+2^173*C*n^86*(d+1)*2^d*K) :
    4*p+4*t≤4*e+2^185*C*n^86*(d+1)*2^d*K := by
  have hc := Nat.mul_le_mul_right (C*n^86*(d+1)*2^d*K)
    (by decide : 4*2^177+4*2^173≤2^185)
  simp only [Nat.add_mul,Nat.mul_assoc] at hp ht hc ⊢
  omega

theorem ones_symbols (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires (2^r)) (e : Proof [] [onesExpansion r q k side E ss U])
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (ones r q k side E hc ss cover U e).symbols≤4*e.symbols+
      2^185*budgetConstant*(2^r)^86*(ss.length+1)*2^ss.length*K := by
  have hM : 1≤2^ss.length*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hB : ∀ i, (output ss U i).size≤2^ss.length*K := by
    intro i
    have h := output_size side ss U K hU i
    omega
  have hedge : ∀ i j he hi, (lowEdge side E hc ss cover U i j he hi).symbols≤
      edgeBudget ss.length K := by
    intro i j he hi
    have h := lowEdge_symbols side E hc ss cover U K hU i j he hi
    unfold edgeBudget
    omega
  have hs := SelectedHalverCertificates.prove_symbols_polynomial r q k side E hc false
    (output ss U) (lowEdge side E hc ss cover U) e (2^ss.length*K)
    (edgeBudget ss.length K) hM hB hedge
  have hs' := Nat.le_trans hs (Nat.add_le_add_left (selected_budget r ss.length K hK) e.symbols)
  exact Nat.le_trans (Proof.chain_symbols _ _) (chain_budget _ _ e.symbols budgetConstant
    (2^r) ss.length K (onesTotal_symbols r k side ss U K hK hU) hs')

theorem zeros_symbols (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (hsym : Symmetric E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires (2^r)) (e : Proof [] [zerosExpansion r q k side E ss U])
    (K : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) :
    (zeros r q k side E hc hsym ss cover U e).symbols≤4*e.symbols+
      2^185*budgetConstant*(2^r)^86*(ss.length+1)*2^ss.length*K := by
  have hM : 1≤2^ss.length*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hs := SelectedHalverCertificates.prove_symbols_polynomial r q k side E hc true
    (zeroOutput ss U) (highZeroEdge side E hc hsym ss cover U) e (2^ss.length*K)
    (edgeBudget ss.length K) hM (zeroOutput_size side ss U K hU)
    (highZeroEdge_symbols side E hc hsym ss cover U K hU)
  have hs' := Nat.le_trans hs (Nat.add_le_add_left (selected_budget r ss.length K hK) e.symbols)
  exact Nat.le_trans (Proof.chain_symbols _ _) (chain_budget _ _ e.symbols budgetConstant
    (2^r) ss.length K (zerosTotal_symbols r k side ss U K hK hU) hs')

theorem ones_symbols_polynomial (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires (2^r)) (e : Proof [] [onesExpansion r q k side E ss U])
    (K D : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) (hd : ss.length≤D*(r+1)) :
    (ones r q k side E hc ss cover U e).symbols≤4*e.symbols+
      2^(D+185)*budgetConstant*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (ones_symbols r q k side E hc ss cover U e K hK hU)
    (Nat.add_le_add_left
      (NetworkCountingBounds.network_budget_polynomial 185 constantBase r D ss.length K hd)
      (4*e.symbols))

theorem zeros_symbols_polynomial (r q k : Nat) (side : Fin (2^r) → Bool) (E : Edge (2^r))
    (hc : Crosses side E) (hsym : Symmetric E) (ss : List (Stage side))
    (cover : ∀ i j, E i j=true → side i=false → EdgeAt i j ss)
    (U : Wires (2^r)) (e : Proof [] [zerosExpansion r q k side E ss U])
    (K D : Nat) (hK : 1≤K) (hU : ∀ i, (U i).size+1≤K) (hd : ss.length≤D*(r+1)) :
    (zeros r q k side E hc hsym ss cover U e).symbols≤4*e.symbols+
      2^(D+185)*budgetConstant*(D+1)*(2^r)^(D+87)*K :=
  Nat.le_trans (zeros_symbols r q k side E hc hsym ss cover U e K hK hU)
    (Nat.add_le_add_left
      (NetworkCountingBounds.network_budget_polynomial 185 constantBase r D ss.length K hd)
      (4*e.symbols))

end MlkPsim.LK.HalverNetworkBounds
