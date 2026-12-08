import MlkPsim.FiniteHalverNetworkCertificates

namespace MlkPsim.LK.FiniteHalverNetworkCertificates
open CarrySave BalancedCarrySave PermutationCounting Network Network.Bipartite Network.Bipartite.Halver
theorem output_size (zero : Bool) {m : Nat} (side : Fin m → Bool) (ss : List (Stage side)) (U : Wires m)
    (K : Nat) (hU : ∀i,(U i).size+1≤K) (i) : (output zero ss U i).size≤2^ss.length*K := by
  cases zero
  · have h := HalverSelections.output_size side ss U K hU i
    change (HalverSelections.output ss U i).size≤_
    omega
  · exact HalverSelections.zeroOutput_size side ss U K hU i
theorem edgeProof_symbols (zero : Bool) {m : Nat} (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E) (hsym : Symmetric E)
    (ss : List (Stage side)) (cover : ∀i j,E i j=true → side i=false → EdgeAt i j ss) (U : Wires m)
    (K : Nat) (hU : ∀i,(U i).size+1≤K) (i j he hi) :
    (edgeProof zero side E hc hsym ss cover U i j he hi).symbols≤HalverSelections.edgeBudget ss.length K := by
  cases zero
  · have h := HalverSelections.lowEdge_symbols side E hc ss cover U K hU i j he hi
    change (HalverSelections.lowEdge side E hc ss cover U i j he hi).symbols≤_
    unfold HalverSelections.edgeBudget; omega
  · exact HalverSelections.highZeroEdge_symbols side E hc hsym ss cover U K hU i j he hi
theorem edgeBudget_mono (d D K : Nat) (hd : d≤D) : HalverSelections.edgeBudget d K≤HalverSelections.edgeBudget D K := by
  have hp := Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd)
  have h0 := Nat.mul_le_mul (Nat.mul_le_mul_left 40 (Nat.add_le_add_right hd 1)) (Nat.add_le_add_right hp 1)
  have h1 := Nat.mul_le_mul_left 6 hp
  unfold HalverSelections.edgeBudget; omega
theorem edgeBudget_scale (d K : Nat) (hK : 1≤K) : HalverSelections.edgeBudget d K≤K*HalverSelections.edgeBudget d 1 := by
  have hp : 2^d*K+1≤(2^d+1)*K := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h0 := Nat.mul_le_mul_left (40*(d+1)) hp
  have h1 := Nat.mul_le_mul_left 7 hK
  have he (A B K : Nat) : K*(A*(B+1)+6*B+7)=A*((B+1)*K)+6*(B*K)+7*K := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]; ac_rfl
  unfold HalverSelections.edgeBudget
  simp only [Nat.mul_one]
  rw [he]
  omega
theorem polynomial (D : Nat) : ∃C d : Nat, 1≤C ∧
    ∀zero r m (hm : m≤2^r) q k K (side : Fin m → Bool) (E : Edge m) (hc : Crosses side E) (hsym : Symmetric E)
      (ss : List (Stage side)) (cover : ∀i j,E i j=true → side i=false → EdgeAt i j ss) (U : Wires m)
      (e : Proof [] [expansion zero r q k side E ss U]), 1≤K → (∀i,(U i).size+1≤K) → ss.length≤D*(r+1) →
      (prove zero r q k hm side E hc hsym ss cover U e).symbols≤4*e.symbols+C*(2^r)^d*K := by
  obtain ⟨A,a,_hA,h⟩ := FiniteNetworkUpper.polynomial D
  let B := fun r => 4*(A*(2^r)^a+2^167*(DisjointCountingRules.leafBudget+1)*(2^r)^79*
    (2^(D*(r+1))+HalverSelections.edgeBudget (D*(r+1)) 1+1))
  have hp : DyadicGrowth.Bound (fun r _ => B r) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro zero r m hm q k K side E hc hsym ss cover U e hK hU hd
  let L := D*(r+1)
  let M := 2^L*K
  have hM : 1≤M := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut := fun i => Nat.le_trans (output_size zero side ss U K hU i)
    (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd))
  have hEdge (i j he hi) : (edgeProof zero side E hc hsym ss cover U i j he hi).symbols≤K*HalverSelections.edgeBudget L 1 :=
    Nat.le_trans (edgeProof_symbols zero side E hc hsym ss cover U K hU i j he hi)
      (Nat.le_trans (edgeBudget_mono ss.length L K hd) (edgeBudget_scale L K hK))
  have hSel := FiniteSelectedHalverCertificates.prove_symbols r q k M (K*HalverSelections.edgeBudget L 1) hm side E hc zero
    (output zero ss U) (edgeProof zero side E hc hsym ss cover U) e hM hOut hEdge
  have hTotal := h r m hm zero k K (network ss) U hK hU (by simpa only [network_depth] using hd)
  have hTotal' : (total zero r k hm side ss U).symbols≤A*(2^r)^a*K := by
    simpa only [total,DAG.castProof_symbols] using hTotal
  have hInside : M+K*HalverSelections.edgeBudget L 1+1≤K*(2^L+HalverSelections.edgeBudget L 1+1) := by
    dsimp only [M]
    have he (A B K : Nat) : K*(A+B+1)=A*K+K*B+K := by simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
    rw [he]
    omega
  let Y := 2^167*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(2^L+HalverSelections.edgeBudget L 1+1)
  have hScaled : 2^167*(DisjointCountingRules.leafBudget+1)*(2^r)^79*(M+K*HalverSelections.edgeBudget L 1+1)≤K*Y := by
    have hh := Nat.mul_le_mul_left (2^167*(DisjointCountingRules.leafBudget+1)*(2^r)^79) hInside
    have he (A B K : Nat) : A*(K*B)=K*(A*B) := by ac_rfl
    exact Nat.le_trans hh (Nat.le_of_eq (he _ _ _))
  have hSel' := Nat.le_trans hSel (Nat.add_le_add_left hScaled e.symbols)
  have ht := Proof.chain_symbols (total zero r k hm side ss U)
    (FiniteSelectedHalverCertificates.prove r q k side E hc zero (output zero ss U) (edgeProof zero side E hc hsym ss cover U) e)
  change (prove zero r q k hm side E hc hsym ss cover U e).symbols≤_ at ht
  have comb (p t E X Y K : Nat) (h0 : p≤X*K) (h1 : t≤E+K*Y) : 4*p+4*t≤4*E+K*(4*(X+Y)) := by
    have he (X Y K : Nat) : K*(4*(X+Y))=4*(X*K)+4*(K*Y) := by simp only [Nat.mul_add]; ac_rfl
    rw [he]
    omega
  have hBudget := comb _ _ e.symbols (A*(2^r)^a) Y K hTotal' hSel'
  change 4*(total zero r k hm side ss U).symbols+4*(FiniteSelectedHalverCertificates.prove r q k side E hc zero (output zero ss U) (edgeProof zero side E hc hsym ss cover U) e).symbols≤4*e.symbols+K*B r at hBudget
  exact Nat.le_trans ht (Nat.le_trans hBudget (Nat.add_le_add_left
    (by simpa only [Nat.add_zero,Nat.mul_comm K] using Nat.mul_le_mul_left K (hp r 0)) _))
end MlkPsim.LK.FiniteHalverNetworkCertificates
