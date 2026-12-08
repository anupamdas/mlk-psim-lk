import MlkPsim.PatersonGlobalOrder

/-! Ordinary LK certificates for the unfolded outputs of a logarithmic-depth
comparator network. The interface permits padding and pinning the inputs. -/
namespace MlkPsim.Sorter

open Network

structure Family where
  depthConstant : Nat
  proofConstant : Nat
  proofDegree : Nat
  net : (r : Nat) → Net (2 ^ r)
  depth_bound : ∀ r, (net r).depth ≤ depthConstant * (r + 1)
  order : ∀ r (U : Wires (2 ^ r)) (i j : Fin (2 ^ r)), i.val ≤ j.val →
    LK.Proof [((net r).run U j).toLK] [((net r).run U i).toLK]
  order_symbols : ∀ r K (U : Wires (2 ^ r)), 1 ≤ K → (∀ i, (U i).size ≤ K) →
    ∀ i j h, (order r U i j h).symbols ≤ proofConstant * (2 ^ r) ^ proofDegree * K

open LK.PatersonRankInvariant in
private noncomputable def proofConstant : Nat := Classical.choose candidateOrder_polynomial

open LK.PatersonRankInvariant in
private noncomputable def proofDegree : Nat :=
  Classical.choose (Classical.choose_spec candidateOrder_polynomial)

open Network.Paterson LK.PatersonRankInvariant in
noncomputable def aksInput : Family where
  depthConstant := candidateDepthConstant 600
  proofConstant := proofConstant
  proofDegree := proofDegree
  net := candidateNetwork
  depth_bound := candidateNetwork_depth
  order := candidateOrder
  order_symbols :=
    (Classical.choose_spec (Classical.choose_spec candidateOrder_polynomial)).2

end MlkPsim.Sorter
