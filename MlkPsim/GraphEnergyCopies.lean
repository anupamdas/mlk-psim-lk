import MlkPsim.LocalEdgeEnergy
import MlkPsim.EnergyHistogramCertificates
import MlkPsim.CounterTripleTranspose
import MlkPsim.NeighborSquareCopies

/-! Local energy copies summed over vertices, then permuted into the actual
edge-histogram bins. Port and copy indices are retained exactly. -/
namespace MlkPsim.LK.GraphEnergyCopies
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open Expander BoundaryCountingCertificates Network HistogramRowSyntax
open LocalEdgeEnergy (height shift)

def cell (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (v : Fin (2^r)) (j : Fin (2^s)) := EnergyWeightCopies.family w (f v) (f (g.rotate (v,j)).1)
def row (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (v : Fin (2^r)) : Family (height s w) :=
  fun i => let z := decode s (EnergyWeightCopies.height w) i; cell r s w g f v z.1 z.2
def family (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  CounterTransposeCertificates.rows r (height s w) (row r s w g f)
def total (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  counter (r+height s w) (family r s w g f)
def leaf (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) (i : Nat) : WeightedPairSum.Leaf (height s w) :=
  ⟨LocalEdgeEnergy.copies s w (GraphLazyDissipation.input s w g f (GraphLazyDissipation.vertex r i)),counter_width _ _⟩

theorem local_family (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (v : Fin (2^r)) :
    LocalEdgeEnergy.family s w (GraphLazyDissipation.input s w g f v)=row r s w g f v := by
  funext i
  dsimp only [LocalEdgeEnergy.family,row,cell]
  have h0 : LocalEdgeEnergy.block w 0 (GraphLazyDissipation.input s w g f v)=f v := by
    simpa only [LocalEdgeEnergy.block,Nat.zero_mul,List.drop_zero] using LocalCenterSquare.input_take s w g f hf v
  have hj := NeighborSquareCopies.block_exact false r s w g f hf v (decode s (EnergyWeightCopies.height w) i).1
  change LocalEdgeEnergy.block w ((decode s (EnergyWeightCopies.height w) i).1.val+1)
    (GraphLazyDissipation.input s w g f v)=f (g.rotate (v,(decode s (EnergyWeightCopies.height w) i).1)).1 at hj
  rw [h0,hj]

theorem flatten (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : WeightedPairSum.build (height s w) r (leaf r s w g f)=total r s w g f := by
  rw [total,family,←CounterMatrixStructure.rows_flatten]
  apply CounterMatrixStructure.sum_congr
  intro i hi
  apply Subtype.eq
  rw [CounterMatrixStructure.rowLeaf_below _ _ _ i hi]
  simp only [leaf,LocalEdgeEnergy.copies,GraphLazyDissipation.vertex_below r ⟨i,hi⟩,local_family r s w g f hf]

def bins (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  EnergyHistogramSyntax.counter r s w (GraphHistogramPacking.pairs r s w g f) (graph_widths r s w g f)

theorem bins_flatten (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    bins r s w g f=counter (EnergyWeightCopies.height w+(r+s))
      (CounterTripleTranspose.cols r s (EnergyWeightCopies.height w) (cell r s w g f)) := by
  rw [bins,EnergyHistogramSyntax.counter,HistogramCopiesTranspose.weighted]
  have hflat := CounterMatrixStructure.rows_flatten (EnergyWeightCopies.height w) (r+s)
    (fun i j => cell r s w g f (decode r s j).1 (decode r s j).2 i)
  change _=counter (EnergyWeightCopies.height w+(r+s))
    (CounterTripleTranspose.cols r s (EnergyWeightCopies.height w) (cell r s w g f)) at hflat
  rw [←hflat]
  apply CounterMatrixStructure.sum_congr
  intro i hi
  apply Subtype.eq
  rw [CounterMatrixStructure.rowLeaf_below (EnergyWeightCopies.height w) (r+s) _ i hi]
  dsimp only [HistogramCopiesTranspose.weightedLeaf]
  rw [dif_pos hi]
  dsimp only [CounterTripleTranspose.cols,cell,EnergyWeightCopies.family]
  split
  · dsimp only [EnergyHistogramSyntax.leaves]
    rw [dif_pos (decode (EnergyWeightCopies.bins w) (EnergyWeightCopies.copies w) ⟨i,hi⟩).1.isLt]
    dsimp only
    rw [GraphHistogramPacking.edge_pair]
    rfl
  · change build (r+s) (fun _ => Formula.bot)=counter (r+s) (fun _ => Formula.bot)
    apply CounterBlockStructure.build_congr
    intro j hj
    exact (extend_below (fun _ : Fin (2^(r+s)) => Formula.bot) j hj).symm

def transposeProof (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :
    Proof [] [pairEq (1+2*(r+height s w)) (total r s w g f) (bins r s w g f)] :=
  DAG.castProof rfl (by rw [bins_flatten]; rfl)
    (CounterTripleTranspose.prove r s (EnergyWeightCopies.height w) (cell r s w g f))

def source (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) := GraphDissipationSplit.part true false r s w g f
def A (r s w : Nat) := 1+2*(LocalLazyDissipation.height s w+r)
def B (r s w : Nat) := 1+2*(height s w+r)
def W (r s w : Nat) := A r s w+B r s w+shift s+2
def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word) :=
  pairEq (W r s w) (source r s w g f) (DyadicScale.pair (shift s) (total r s w g f))
def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) : Proof [] [formula r s w g f] :=
  DAG.castProof rfl (by
    change [pairEq (W r s w) (source r s w g f)
      (DyadicScale.pair (shift s) (WeightedPairSum.build (height s w) r (leaf r s w g f)))]=_
    rw [flatten r s w g f hf]; rfl)
    (WeightedDyadicScale.prove (LocalLazyDissipation.height s w) (height s w) (shift s) r
      (GraphDissipationSplit.partLeaf true false r s w g f) (leaf r s w g f)
      (fun i _ => LocalEdgeEnergy.prove s w (GraphLazyDissipation.input s w g f (GraphLazyDissipation.vertex r i))
        (GraphLazyDissipation.input_length _ _ _ _ _)))

theorem cell_size (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) (i j k) : (cell r s w g f i j k).size≤(20*w+3)*K :=
  EnergyWeightCopies.family_size w K _ _ hK (hb _) (hb _) _
theorem transposeProof_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (transposeProof r s w g f).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+height s w))^86*((20*w+3)*K) := by
  simp only [transposeProof,DAG.castProof_symbols]
  exact CounterTripleTranspose.prove_symbols _ _ _ _ _ (Nat.mul_pos (by omega) hK) (cell_size r s w K g f hK hb)

def coefficient (s w : Nat) :=
  2^(152+85*WeightedDyadicScale.offset (LocalLazyDissipation.height s w) (height s w) (shift s))*
    (LocalEdgeEnergy.leafCoefficient s w+LocalEdgeEnergy.proofBudget s w+1)
theorem prove_symbols (r s w K : Nat) (g : RotationGraph (2^r) (2^s)) (f : Fin (2^r) → Word)
    (hf : ∀v, (f v).length=w) (hK : 1≤K) (hb : ∀v, Bounded (f v) K) :
    (prove r s w g f hf).symbols≤coefficient s w*(2^r)^340*K := by
  have H (i : Nat) := LocalEdgeEnergy.bounds s w K _ hK
    (GraphLazyDissipation.input_bounded s w K g f hK hb (GraphLazyDissipation.vertex r i))
  have h := WeightedDyadicScale.prove_symbols (LocalLazyDissipation.height s w) (height s w) (shift s) r
    (GraphDissipationSplit.partLeaf true false r s w g f) (leaf r s w g f)
    (fun i _ => LocalEdgeEnergy.prove s w _ (GraphLazyDissipation.input_length s w g f (GraphLazyDissipation.vertex r i)))
    (LocalEdgeEnergy.leafCoefficient s w*K) (LocalEdgeEnergy.proofBudget s w*K)
    (Nat.mul_pos (LocalEdgeEnergy.leafCoefficient_pos s w) hK) (fun i _ => (H i).1) (fun i _ => (H i).2)
    (fun i _ => LocalEdgeEnergy.prove_symbols s w K _ (GraphLazyDissipation.input_length _ _ _ _ _) hK
      (GraphLazyDissipation.input_bounded s w K g f hK hb _))
  have hp := Nat.le_trans h (WeightedDyadicScale.budget_polynomial _ _ _ _ _ _)
  have hm : LocalEdgeEnergy.leafCoefficient s w*K+LocalEdgeEnergy.proofBudget s w*K+1≤
      (LocalEdgeEnergy.leafCoefficient s w+LocalEdgeEnergy.proofBudget s w+1)*K := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  simp only [prove,DAG.castProof_symbols]
  have factor (m n C K : Nat) : m*n*(C*K)=(m*C)*n*K := by ac_rfl
  exact Nat.le_trans hp (Nat.le_trans (Nat.mul_le_mul_left _ hm) (Nat.le_of_eq (factor _ _ _ _)))
end MlkPsim.LK.GraphEnergyCopies
