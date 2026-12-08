import MlkPsim.EdgeHistogramMarginals
import MlkPsim.CounterTransposeCertificates

/-! The actual matrix layout connecting individual edge-bin counters to
port-major gated partitions. Equalities below identify counter syntax, not
only its numerical meaning. The layout change has an ordinary LK proof. -/
namespace MlkPsim.LK.EdgeHistogramLayout
open CarrySave BalancedCarrySave PermutationCounting
open Expander Network

def matrix (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) : Fin (2^w) → Fin (2^(r+s)) → Formula :=
  fun b i => EdgeHistogramCertificates.bin r s w g f a b.val i

def byBin (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) : Family (w+(r+s)) :=
  CounterTransposeCertificates.rows w (r+s) (matrix r s w g f a)

def byPort (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) : Family (w+(r+s)) :=
  CounterTransposeCertificates.columns w (r+s) (matrix r s w g f a)

def binLeaves (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a b : Nat) : WeightedPairSum.Leaf (r+s) :=
  ⟨counter (r+s) (EdgeHistogramCertificates.bin r s w g f a b),counter_width _ _⟩

theorem byBin_counter (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) :
    counter (w+(r+s)) (byBin r s w g f a)=
      WeightedPairSum.build (r+s) w (binLeaves r s w g f a) := by
  change build (w+(r+s)) _=WeightedPairSum.build (r+s) w
    (CounterBlockStructure.row (r+s) (fun b => extend (EdgeHistogramCertificates.bin r s w g f a b)))
  rw [CounterBlockStructure.flatten_rows,Nat.add_comm (r+s) w]
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hp : i%2^(r+s)<2^(r+s) := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [byBin,CounterTransposeCertificates.rows,matrix,BoundaryCountingCertificates.decode,
    Grid.row,Grid.col,Fin.coe_cast,CounterBlockStructure.flat]
  rw [extend_below _ _ hp]

theorem byPort_counter (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) :
    counter (w+(r+s)) (byPort r s w g f a)=
      build (w+(r+s)) (GatedHistogramPartition.histogram w
        (extend (EdgeHistogramMarginals.source r s w f a))
        (EdgeHistogramMarginals.neighborWords r s w g f)) := by
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hi' : i<2^w*2^(r+s) := by simpa only [Nat.pow_add] using hi
  have hp : i/2^w<2^(r+s) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by
    simpa only [Nat.mul_comm] using hi')
  simp only [byPort,CounterTransposeCertificates.columns,matrix,BoundaryCountingCertificates.decode,
    Grid.row,Grid.col,Fin.coe_cast,GatedHistogramPartition.histogram,CounterBlockStructure.flat,
    GatedHistogramPartition.gated,EdgeHistogramCertificates.bin,PortPairCounting.cut]
  rw [extend_below _ _ hp]
  simp only [EdgeHistogramMarginals.source,EdgeHistogramMarginals.neighborWords,dif_pos hp,
    BoundaryCountingCertificates.decode,Grid.row,Grid.col,Fin.coe_cast]

def formula (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) : Formula :=
  PermutationCounting.formula (w+(r+s)) (byBin r s w g f a) (byPort r s w g f a)

def prove (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) : Proof [] [formula r s w g f a] :=
  CounterTransposeCertificates.prove w (r+s) (matrix r s w g f a)

theorem formula_eval (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a : Nat) (v : Nat → Bool) :
    (formula r s w g f a).beval v=true ↔
      sumRange (2^w) (fun b => pairValue v (counter (r+s)
        (EdgeHistogramCertificates.bin r s w g f a b)))=
      pairValue v (build (w+(r+s)) (GatedHistogramPartition.histogram w
        (extend (EdgeHistogramMarginals.source r s w f a))
        (EdgeHistogramMarginals.neighborWords r s w g f))) := by
  rw [formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
    (counter_width _ _) (counter_width _ _),byBin_counter,byPort_counter,WeightedPairSum.conservation]
  rfl

theorem prove_symbols (r s w : Nat) (g : RotationGraph (2^r) (2^s))
    (f : Fin (2^r) → Word) (a K : Nat) (hK : 1≤K) (hf : ∀i, Bounded (f i) K) :
    (prove r s w g f a).symbols≤
      (2^162*(CountingSplit.splitLeafBudget+1)*(20*w+3))*(2^(w+(r+s)))^86*K := by
  have hm : 1≤(20*w+3)*K := Nat.mul_pos (by omega) hK
  have h := CounterTransposeCertificates.prove_symbols w (r+s) ((20*w+3)*K)
    (matrix r s w g f a) hm (by
      intro b i
      have h1 := HistogramPartition.label_size w a K
        (f (BoundaryCountingCertificates.decode r s i).1) hK (hf _)
      have h2 := HistogramPartition.label_size w b.val K
        (f (g.rotate (BoundaryCountingCertificates.decode r s i)).1) hK (hf _)
      change (HistogramPartition.label w a _).size+(HistogramPartition.label w b.val _).size+1≤_
      have he : (20*w+3)*K=2*((10*w+1)*K)+K := by
        rw [show 20*w+3=2*(10*w+1)+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      rw [he]
      omega)
  simpa only [prove,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

end MlkPsim.LK.EdgeHistogramLayout
