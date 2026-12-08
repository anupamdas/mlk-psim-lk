import MlkPsim.ClosedFiniteHalverExpansion
import MlkPsim.FinitePortHalverCertificates
import MlkPsim.ClosedPortHalver

namespace MlkPsim.LK.ClosedFinitePortHalver
open Network Network.Bipartite Expander Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff

def degree (q : Nat) := (2*2^(degreeExponent+2))^(FiniteVertexIterationSyntax.time 192 q)
def ports (r n : Nat) (hN : 2^r≤2*n) (q : Nat) : Ports (RotationGraph.side (n:=n)) (degree q) :=
  ((ClosedFiniteExpansion.graph r n hN).lazyGraph.power (FiniteVertexIterationSyntax.time 192 q)).doubleCoverPorts
def net (r n : Nat) (hN : 2^r≤2*n) (q : Nat) := (ports r n hN q).net
theorem net_depth (r n : Nat) (hN : 2^r≤2*n) (q : Nat) : (net r n hN q).depth=degree q*degree q := (ports r n hN q).net_depth
theorem capacity (r n : Nat) (hn : n≤2^r) : 2*n≤2^(r+1) := by have hp := Nat.pow_succ 2 r; omega

theorem formula_identity (r n : Nat) (hN : 2^r≤2*n) (q k : Nat) (c : Bool) (U : Fin (2*n) → Formula) :
    FiniteSelectedHalverCertificates.expansion (r+1) q k (RotationGraph.side (n:=n)) (ports r n hN q).adjacent c U=
      FiniteHalverExpansionCertificates.formula r (degreeExponent+2) 192 q k (ClosedFiniteExpansion.graph r n hN) c U := by
  simp only [FiniteSelectedHalverCertificates.expansion,FiniteHalverCountingCertificates.expansion,
    FiniteHalverExpansionCertificates.formula,HalverCountingCertificates.expansion,
    FiniteHalverExpansionCertificates.selected,FinitePowerCoverTransport.after,FiniteRotationPadding.counter_identity]
  rfl
def expansionProof (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤n)
    (c : Bool) (U : Fin (2*n) → Formula) :
    Proof [] [FiniteSelectedHalverCertificates.expansion (r+1) q k (RotationGraph.side (n:=n)) (ports r n hN q).adjacent c U] :=
  DAG.castProof rfl (by rw [formula_identity]) (ClosedFiniteExpansion.halverExpansionProofs r n hn hN q hq k hk c U)
def outputExpansion (zero : Bool) (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤n)
    (U : Wires (2*n)) : Proof [] [FinitePortHalverCertificates.expansion zero (r+1) (ports r n hN q) q k U] :=
  expansionProof r n hn hN q hq k hk zero (FiniteHalverNetworkCertificates.output zero (ports r n hN q).schedule U)
def bound (zero : Bool) (r n : Nat) (hN : 2^r≤2*n) (q k : Nat) (U : Wires (2*n)) :=
  FinitePortHalverCertificates.bound zero (r+1) (ports r n hN q) q k U
def error (zero : Bool) (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤n)
    (U : Wires (2*n)) : Proof [FiniteNetworkUpper.upper zero (r+1) k U] [bound zero r n hN q k U] :=
  FinitePortHalverCertificates.prove zero (r+1) (capacity r n hn) (ports r n hN q) q k U (outputExpansion zero r n hn hN q hq k hk U)

theorem expansionProof_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r n (hn : n≤2^r) (hN : 2^r≤2*n) k (hk : k≤n) c K (U : Fin (2*n) → Formula), 1≤K → (∀i,(U i).size≤K) →
      (expansionProof r n hn hN q hq k hk c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := ClosedFiniteExpansion.halverExpansionProofs_polynomial q hq
  refine ⟨C,d,hC,?_⟩; intro r n hn hN k hk c K U hK hU
  simp only [expansionProof,DAG.castProof_symbols]
  exact h r n hn hN k hk c K U hK hU

theorem errors_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀zero r n (hn : n≤2^r) (hN : 2^r≤2*n) k (hk : k≤n) K (U : Wires (2*n)),
      1≤K → (∀i,(U i).size+1≤K) → (error zero r n hn hN q hq k hk U).symbols≤C*(2^r)^d*K := by
  obtain ⟨A,a,_hA,hA⟩ := expansionProof_polynomial q hq
  obtain ⟨B,b,_hB,hB⟩ := FinitePortHalverCertificates.polynomial (degree q)
  let D := degree q*degree q
  let F := fun r => 4*(A*(2^r)^a*2^D)+B*(2^(r+1))^b
  have hF : DyadicGrowth.Bound (fun r _ => F r) := by dsimp only [F]; dyadic_growth
  obtain ⟨C,d,hC,hF⟩ := DyadicGrowth.polynomial hF
  refine ⟨C,d,hC,?_⟩; intro zero r n hn hN k hk K U hK hU
  have hM : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos D) hK
  have ho (i) : (FiniteHalverNetworkCertificates.output zero (ports r n hN q).schedule U i).size≤2^D*K := by
    simpa only [Ports.schedule_length] using FiniteHalverNetworkCertificates.output_size zero _ (ports r n hN q).schedule U K hU i
  have he := hA r n hn hN k hk zero (2^D*K) _ hM ho
  change (outputExpansion zero r n hn hN q hq k hk U).symbols≤_ at he
  have hb := hB zero (r+1) (2*n) (capacity r n hn) _ (ports r n hN q) q k K U
    (outputExpansion zero r n hn hN q hq k hk U) hK hU
  change (error zero r n hn hN q hq k hk U).symbols≤_ at hb
  have halg (A B X K : Nat) : 4*(A*(X*K))+B*K=(4*(A*X)+B)*K := by simp only [Nat.add_mul]; ac_rfl
  have heq : 4*(A*(2^r)^a*(2^D*K))+B*(2^(r+1))^b*K=F r*K := halg _ _ _ _
  have hf := Nat.mul_le_mul_right K (hF r 0)
  simp only [Nat.add_zero] at hf
  exact Nat.le_trans hb (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 he) _) (heq ▸ hf))

theorem isHalver (r n : Nat) (hn : n≤2^r) (hN : 2^r≤2*n) (q : Nat) (hq : 2≤q) :
    Halver.IsHalver (RotationGraph.side (n:=n)) (net r n hN q) q n := by
  refine ⟨hq,rfl,RotationGraph.count_cover_side n,?_⟩
  intro U v
  constructor
  · intro hk
    have h := ClosedPortHalver.implication_beval (error false r n hn hN q (by omega) _ hk U) v
      ((FiniteNetworkUpper.upper_eval false (r+1) _ (capacity r n hn) U v).mpr (by simp))
    exact (FinitePortHalverCertificates.bound_eval false (r+1) (capacity r n hn) (ports r n hN q) q _ U v (by omega)).mp h
  · intro hk
    have h := ClosedPortHalver.implication_beval (error true r n hn hN q (by omega) _ hk U) v
      ((FiniteNetworkUpper.upper_eval true (r+1) _ (capacity r n hn) U v).mpr (by simp))
    exact (FinitePortHalverCertificates.bound_eval true (r+1) (capacity r n hn) (ports r n hN q) q _ U v (by omega)).mp h
end MlkPsim.LK.ClosedFinitePortHalver
