import MlkPsim.PortCarrierCast
import MlkPsim.ClosedHalverExpansion

/-! Closed constant-depth comparator halvers, with actual ordinary-LK one-
and zero-error certificates and uniform polynomial proof-symbol bounds. -/
namespace MlkPsim.LK.ClosedPortHalver
open Network Network.Bipartite Expander Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff
def side (r : Nat) (i : Fin (2^(r+1))) := RotationGraph.side (PowerCoverCounterEquality.index r i)
def degree (q : Nat) := (2*(2^(degreeExponent+1)))^(VertexIterationSyntax.time 96 q)
def ports (r q : Nat) : Ports (side r) (degree q) :=
  ((ClosedRecursiveExpansion.graph r).lazyGraph.power (VertexIterationSyntax.time 96 q)).doubleCoverPorts.recast
    (PowerCoverCounterEquality.cover_width r)
def rawInput (r : Nat) (U : Fin (2^(r+1)) → Formula) (i : Fin (2*(2^r))) :=
  U (Fin.cast (PowerCoverCounterEquality.cover_width r).symm i)
theorem selected_identity (r : Nat) (c : Bool) (U : Fin (2^(r+1)) → Formula) :
    NeighborhoodCounting.selected (side r) c U=HalverExpansionCertificates.selected r c (rawInput r U) := by
  funext i
  exact NeighborhoodCounting.recast_selected (PowerCoverCounterEquality.cover_width r) c U i
theorem neighborhood_identity (r q : Nat) (c : Bool) (U : Fin (2^(r+1)) → Formula) :
    NeighborhoodCounting.neighborhood (ports r q).adjacent (NeighborhoodCounting.selected (side r) c U)=
      PowerCoverTransport.after r (degreeExponent+1) (VertexIterationSyntax.time 96 q) (ClosedRecursiveExpansion.graph r) c (rawInput r U) := by
  funext i
  rw [ports,NeighborhoodCounting.recast_neighborhood]
  change NeighborhoodCounting.neighborhood _ (fun j => NeighborhoodCounting.selected (side r) c U (Fin.cast (PowerCoverCounterEquality.cover_width r).symm j)) _=_
  have hs : (fun j => NeighborhoodCounting.selected (side r) c U (Fin.cast (PowerCoverCounterEquality.cover_width r).symm j))=
      NeighborhoodCounting.selected (RotationGraph.side (n:=2^r)) c (rawInput r U) := by
    funext j
    simp only [NeighborhoodCounting.selected,side,PowerCoverCounterEquality.index,Fin.cast_trans,rawInput]
    rfl
  rw [hs]
  rfl
theorem formula_identity (r q k : Nat) (c : Bool) (U : Fin (2^(r+1)) → Formula) :
    HalverExpansionSemantics.formula (r+1) q k (side r) (ports r q).adjacent c U=
      HalverExpansionCertificates.formula r (degreeExponent+1) 96 q k (ClosedRecursiveExpansion.graph r) c (rawInput r U) := by
  unfold HalverExpansionSemantics.formula HalverExpansionCertificates.formula
  rw [neighborhood_identity,selected_identity]
def expansionProof (r q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤2^r) (c : Bool) (U : Fin (2^(r+1)) → Formula) :
    Proof [] [HalverExpansionSemantics.formula (r+1) q k (side r) (ports r q).adjacent c U] :=
  DAG.castProof rfl (by rw [formula_identity])
    (ClosedRecursiveExpansion.halverExpansionProofs r q hq k hk c (rawInput r U))

def net (r q : Nat) := (ports r q).net
theorem net_depth (r q : Nat) : (net r q).depth=degree q*degree q := (ports r q).net_depth
def onesExpansion (r q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤2^r) (U : Wires (2^(r+1))) :
    Proof [] [PortHalverCertificates.onesExpansion (ports r q) q k U] :=
  expansionProof r q hq k hk false (HalverSelections.output (ports r q).schedule U)
def zerosExpansion (r q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤2^r) (U : Wires (2^(r+1))) :
    Proof [] [PortHalverCertificates.zerosExpansion (ports r q) q k U] :=
  expansionProof r q hq k hk true (HalverSelections.zeroOutput (ports r q).schedule U)
def ones (r q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤2^r) (U : Wires (2^(r+1))) :
    Proof [NetworkUpperCertificates.upper (r+1) k U] [PortHalverCertificates.lowBound (ports r q) q k U] :=
  PortHalverCertificates.ones (ports r q) q k U (onesExpansion r q hq k hk U)
def zeros (r q : Nat) (hq : 1≤q) (k : Nat) (hk : k≤2^r) (U : Wires (2^(r+1))) :
    Proof [NetworkZeroUpperCertificates.upper (r+1) k U] [PortHalverCertificates.highZeroBound (ports r q) q k U] :=
  PortHalverCertificates.zeros (ports r q) q k U (zerosExpansion r q hq k hk U)

theorem expansionProof_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r k (hk : k≤2^r) c K (U : Fin (2^(r+1)) → Formula), 1≤K → (∀i, (U i).size≤K) →
      (expansionProof r q hq k hk c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := ClosedRecursiveExpansion.halverExpansionProofs_polynomial q hq
  refine ⟨C,d,hC,?_⟩; intro r k hk c K U hK hU
  simp only [expansionProof,DAG.castProof_symbols]
  exact h r k hk c K (rawInput r U) hK (fun i => hU _)

theorem errors_polynomial (q : Nat) (hq : 1≤q) : ∃C d : Nat, 1≤C ∧
    ∀r k (hk : k≤2^r) K (U : Wires (2^(r+1))), 1≤K → (∀i, (U i).size+1≤K) →
      (ones r q hq k hk U).symbols≤C*(2^r)^d*K ∧
      (zeros r q hq k hk U).symbols≤C*(2^r)^d*K := by
  obtain ⟨A,d,_hA,h⟩ := expansionProof_polynomial q hq
  let D := degree q*degree q
  let B := fun r => 4*(A*(2^r)^d*2^D)+2^185*HalverNetworkBounds.budgetConstant*(2^(r+1))^86*(D+1)*2^D
  have hB : DyadicGrowth.Bound (fun r _ => B r) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,e,hC,hB⟩ := DyadicGrowth.polynomial hB
  refine ⟨C,e,hC,?_⟩; intro r k hk K U hK hU
  have hM : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos D) hK
  have ho (i) : (HalverSelections.output (ports r q).schedule U i).size≤2^D*K := by
    have ht := HalverSelections.output_size (side r) (ports r q).schedule U K hU i
    rw [Ports.schedule_length] at ht
    change (HalverSelections.output (ports r q).schedule U i).size+1≤2^D*K at ht
    omega
  have hz (i) : (HalverSelections.zeroOutput (ports r q).schedule U i).size≤2^D*K := by
    simpa only [Ports.schedule_length] using HalverSelections.zeroOutput_size (side r) (ports r q).schedule U K hU i
  have heo := h r k hk false (2^D*K) _ hM ho
  have hez := h r k hk true (2^D*K) _ hM hz
  have h0 := PortHalverCertificates.ones_symbols (ports r q) q k U (onesExpansion r q hq k hk U) K hK hU
  have h1 := PortHalverCertificates.zeros_symbols (ports r q) q k U (zerosExpansion r q hq k hk U) K hK hU
  change (onesExpansion r q hq k hk U).symbols≤_ at heo
  change (zerosExpansion r q hq k hk U).symbols≤_ at hez
  change (ones r q hq k hk U).symbols≤_ at h0
  change (zeros r q hq k hk U).symbols≤_ at h1
  have he (a b c K : Nat) : 4*(a*(b*K))+c*K=(4*(a*b)+c)*K := by simp only [Nat.add_mul]; ac_rfl
  have bound : 4*(A*(2^r)^d*(2^D*K))+2^185*HalverNetworkBounds.budgetConstant*(2^(r+1))^86*(D+1)*2^D*K=B r*K := he _ _ _ _
  have hb := Nat.mul_le_mul_right K (hB r 0)
  simp only [Nat.add_zero] at hb
  constructor
  · exact Nat.le_trans h0 (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 heo) _) (bound ▸ hb))
  · exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hez) _) (bound ▸ hb))

theorem side_eq (r : Nat) (i : Fin (2^(r+1))) : side r i=decide (2^r≤i.val) := rfl
theorem count_cast {m n : Nat} (h : n=m) (b : Fin m → Bool) :
    Counting.count (fun i => b (Fin.cast h i))=Counting.count b := by subst n; rfl
theorem side_balanced (r : Nat) : Counting.count (side r)=2^r := by
  rw [show side r=(fun i => RotationGraph.side (Fin.cast (PowerCoverCounterEquality.cover_width r) i)) from rfl,
    count_cast,RotationGraph.count_cover_side]
theorem implication_beval {A B : Formula} (p : Proof [A] [B]) (v : Nat → Bool) (h : A.beval v=true) : B.beval v=true := by
  obtain ⟨F,hF,hv⟩ := p.sound (fun i => v i=true) (by
    intro F hF; have he : F=A := List.mem_singleton.mp hF; subst F
    exact (ExpansionDimensionCast.boolean_eval A v).mp h)
  have he : F=B := List.mem_singleton.mp hF; subst F
  exact (ExpansionDimensionCast.boolean_eval B v).mpr hv
theorem isHalver (r q : Nat) (hq : 2≤q) : Halver.IsHalver (side r) (net r q) q (2^r) := by
  refine ⟨hq,PowerCoverCounterEquality.cover_width r,side_balanced r,?_⟩
  intro U v
  constructor
  · intro hk
    have h := implication_beval (ones r q (by omega) _ hk U) v
      ((HalverNetworkCertificates.input_ones_eval (r+1) _ U v).mpr (Nat.le_refl _))
    exact (PortHalverCertificates.lowBound_eval (ports r q) q _ U v (by omega)).mp h
  · intro hk
    have h := implication_beval (zeros r q (by omega) _ hk U) v
      ((HalverNetworkCertificates.input_zeros_eval (r+1) _ U v).mpr (Nat.le_refl _))
    exact (PortHalverCertificates.highZeroBound_eval (ports r q) q _ U v (by omega)).mp h
end MlkPsim.LK.ClosedPortHalver
