import MlkPsim.InclusionUpper
import MlkPsim.FormulaNetworkCounting
import MlkPsim.FormulaProjectionUpper

namespace MlkPsim.LK.RoutedSourceUpper
open Network NetworkFormulaUpper
variable {m n : Nat}

def source (e : WireInclusion m n) (c : Bool) (mask : Fin m → Bool) (U : FormulaWires n) : FormulaWires n :=
  InclusionCounterEquality.filled e (FiniteMaskPartition.selected mask (labels c (FormulaProjectionUpper.project e U)))
def routed (P : Perm n) (e : WireInclusion m n) (c : Bool) (mask : Fin m → Bool) (U : FormulaWires n) : FormulaWires n :=
  fun i => source e c mask U (P.toFun i)

theorem source_forward (e : WireInclusion m n) (c : Bool) (mask : Fin m → Bool) (U : FormulaWires n) (i : Fin m) (hi : mask i=true) :
    source e c mask U (e.forward i)=labels c U (e.forward i) := by
  unfold source InclusionCounterEquality.filled
  rw [e.locate_forward]
  simp only [FiniteMaskPartition.selected,hi,↓reduceIte,labels,FormulaProjectionUpper.project]

def place (R : Nat) (hn : n≤2^R) (k : Nat) (e : WireInclusion m n) (c : Bool) (mask : Fin m → Bool) (U : FormulaWires n) :
    Proof [maskedUpper c R k mask (FormulaProjectionUpper.project e U)] [upper false R k (source e c mask U)] :=
  InclusionUpper.prove R hn k e (FiniteMaskPartition.selected mask (labels c (FormulaProjectionUpper.project e U)))

def route (R : Nat) (hn : n≤2^R) (k : Nat) (P : Perm n) (F : FormulaWires n) :
    Proof [upper false R k F] [upper false R k (fun i => F (P.toFun i))] :=
  FormulaNetworkCounting.forward false R k hn (.perm P .nil) F

def prove (R : Nat) (hn : n≤2^R) (k : Nat) (P : Perm n) (e : WireInclusion m n) (c : Bool) (mask : Fin m → Bool) (U : FormulaWires n) :
    Proof [maskedUpper c R k mask (FormulaProjectionUpper.project e U)] [upper false R k (routed P e c mask U)] :=
  (place R hn k e c mask U).chain (route R hn k P (source e c mask U))

theorem source_size (K : Nat) (e : WireInclusion m n) (c : Bool) (mask : Fin m → Bool) (U : FormulaWires n)
    (hK : 1≤K) (hU : ∀i,(U i).size≤K) (i : Fin n) : (source e c mask U i).size≤2*K := by
  apply InclusionCounterEquality.filled_size e _ (2*K) (by omega) _ i
  intro j
  have hj := hU (e.forward j)
  unfold FiniteMaskPartition.selected
  split
  · cases c <;> simp only [labels,FormulaProjectionUpper.project,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
  · simp only [Formula.size]; omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀R m n (hn : n≤2^R) k K (P : Perm n) (e : WireInclusion m n) c mask (U : FormulaWires n),
    1≤K → (∀i,(U i).size≤K) → (prove R hn k P e c mask U).symbols≤C*(2^R)^d*K := by
  obtain ⟨CP,dP,_hCP,hPlace⟩ := InclusionUpper.polynomial
  obtain ⟨CR,dR,_hCR,hRoute⟩ := FormulaNetworkCounting.polynomial 1
  have hg : DyadicGrowth.Bound (fun r _ => 8*(CP*(2^r)^dP+CR*(2^r)^dR)) := by dyadic_growth
  obtain ⟨C,d,hC,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hC,?_⟩
  intro R m n hn k K P e c mask U hK hU
  have h2 : 1≤2*K := by omega
  have hSelected (i : Fin m) : (FiniteMaskPartition.selected mask (labels c (FormulaProjectionUpper.project e U)) i).size≤2*K := by
    have hi := hU (e.forward i)
    unfold FiniteMaskPartition.selected
    split
    · cases c <;> simp only [labels,FormulaProjectionUpper.project,Formula.size,Bool.false_eq_true,↓reduceIte] <;> omega
    · simp only [Formula.size]; omega
  have hp := hPlace R m n hn k (2*K) e _ h2 hSelected
  change (place R hn k e c mask U).symbols≤_ at hp
  have hq := hRoute R n hn false k (2*K) (.perm P .nil) (source e c mask U) h2 (source_size K e c mask U hK hU) (by change 1≤1*(R+1); omega)
  change (route R hn k P (source e c mask U)).symbols≤_ at hq
  have hs := Proof.chain_symbols (place R hn k e c mask U) (route R hn k P (source e c mask U))
  change (prove R hn k P e c mask U).symbols≤_ at hs
  have hb : (prove R hn k P e c mask U).symbols≤(8*(CP*(2^R)^dP+CR*(2^R)^dR))*K := by
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm _ 2] at hp hq hs ⊢
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg R 0))
end MlkPsim.LK.RoutedSourceUpper
