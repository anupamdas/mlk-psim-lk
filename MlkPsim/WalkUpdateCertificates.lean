import MlkPsim.WalkLabelWords
import MlkPsim.CounterTransposeCertificates

/-! Closed ordinary-LK update certificates for actual walk counters.
The transpose reorders the original endpoint formulas; no semantic
completeness step or new extension variable is used. -/
namespace MlkPsim.LK.WalkUpdateCertificates
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates
open Expander Network WalkLabelWords

def matrix {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n)
    (k : Fin (2^(s*t))) (a : Fin (2^s)) : Formula := paths s t g S (g.neighbor v a) k

theorem height (s t : Nat) : s*(t+1)=s*t+s := by simp only [Nat.mul_add,Nat.mul_one]

theorem rows_paths {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n)
    (i : Fin (2^(s*t+s))) :
    CounterTransposeCertificates.rows (s*t) s (matrix s t g S v) i=
      paths s (t+1) g S v (Fin.cast (congrArg (fun h => 2^h) (height s t).symm) i) := by
  have hi := encode_decode (s*t) s i
  have hj : Fin.cast (Nat.pow_mul 2 s (t+1))
      (Fin.cast (congrArg (fun h => 2^h) (height s t).symm) i)=
      Fin.cast (Nat.pow_succ (2^s) t).symm
        (Grid.pair (Fin.cast (Nat.pow_mul 2 s t) (decode (s*t) s i).1) (decode (s*t) s i).2) := by
    apply Fin.ext
    have H := congrArg Fin.val hi
    simpa only [encode,Fin.coe_cast,Grid.pair] using H.symm
  simp only [CounterTransposeCertificates.rows,matrix,paths,hj,RotationGraph.power_succ_neighbor]

theorem counter_cast {r q : Nat} (h : r=q) (f : Family q) :
    PermutationCounting.counter r (fun i => f (Fin.cast (congrArg (fun k => 2^k) h) i))=
      PermutationCounting.counter q f := by
  subst q
  rfl

theorem rows_counter {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    PermutationCounting.counter (s*t+s) (CounterTransposeCertificates.rows (s*t) s (matrix s t g S v))=
      counts s (t+1) g S v := by
  rw [show CounterTransposeCertificates.rows (s*t) s (matrix s t g S v)=
    (fun i => paths s (t+1) g S v (Fin.cast (congrArg (fun h => 2^h) (height s t).symm) i)) from funext (rows_paths s t g S v)]
  exact counter_cast (height s t).symm _

/-- Outside the port interval use the actual all-false counter, at the same width. -/
def neighborFamily {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n)
    (a : Nat) : Family (s*t) :=
  if h : a<2^s then paths s t g S (g.neighbor v ⟨a,h⟩) else fun _ => .bot

def leaves {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n)
    (a : Nat) : WeightedPairSum.Leaf (s*t) :=
  ⟨PermutationCounting.counter (s*t) (neighborFamily s t g S v a),counter_width _ _⟩

theorem leaf_below {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n)
    (a : Nat) (ha : a<2^s) : (leaves s t g S v a).val=counts s t g S (g.neighbor v ⟨a,ha⟩) := by
  simp only [leaves,neighborFamily,ha,↓reduceDIte,counts]

def neighborSum {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) : Pair :=
  WeightedPairSum.build (s*t) s (leaves s t g S v)

theorem columns_counter {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    PermutationCounting.counter (s*t+s) (CounterTransposeCertificates.columns (s*t) s (matrix s t g S v))=
      neighborSum s t g S v := by
  have hleaf : leaves s t g S v=CounterBlockStructure.row (s*t) (fun a => extend (neighborFamily s t g S v a)) := rfl
  unfold neighborSum
  rw [hleaf,CounterBlockStructure.flatten_rows]
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  have hib : i<2^s*2^(s*t) := by simpa only [Nat.pow_add,Nat.mul_comm] using hi
  have ha : i/2^(s*t)<2^s := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 hib
  have hk : i%2^(s*t)<2^(s*t) := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [CounterBlockStructure.flat,neighborFamily,ha,↓reduceDIte,extend_below _ _ hk,
    CounterTransposeCertificates.columns,matrix,decode,Grid.row,Grid.col,Fin.coe_cast]

def formula {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) : Formula :=
  CountingEquality.pairEq (1+2*(s*t+s)) (counts s (t+1) g S v) (neighborSum s t g S v)

theorem formula_eq {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    CounterTransposeCertificates.formula (s*t) s (matrix s t g S v)=formula s t g S v := by
  simp only [CounterTransposeCertificates.formula,PermutationCounting.formula,rows_counter,columns_counter,formula]

def prove {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) :
    Proof [] [formula s t g S v] :=
  DAG.castProof rfl (congrArg (fun F => [F]) (formula_eq s t g S v))
    (CounterTransposeCertificates.prove (s*t) s (matrix s t g S v))

theorem prove_symbols {n : Nat} (s t K : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) :
    (prove s t g S v).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(s*t+s))^86*K := by
  simp only [prove,DAG.castProof_symbols]
  exact CounterTransposeCertificates.prove_symbols (s*t) s K (matrix s t g S v) hK (fun _ _ => hS _)

theorem neighborSum_value {n : Nat} (s t : Nat) (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n) (b : Nat → Bool) :
    pairValue b (neighborSum s t g S v)=g.step (g.iterateStep t (fun u => Counting.bit ((S u).beval b))) v := by
  rw [neighborSum,WeightedPairSum.conservation,FiniteCounting.sumRange_eq_sum]
  apply Counting.sum_congr
  intro a
  rw [leaf_below _ _ _ _ _ a.val a.isLt,counts_value]

/-- Uniform local cost over a fixed walk-time horizon. -/
theorem prove_symbols_horizon {n : Nat} (s T t K : Nat) (ht : t≤T)
    (g : RotationGraph n (2^s)) (S : Fin n → Formula) (v : Fin n)
    (hK : 1≤K) (hS : ∀u, (S u).size≤K) :
    (prove s t g S v).symbols≤(2^162*(CountingSplit.splitLeafBudget+1)*(2^(s*T+s))^86)*K := by
  apply Nat.le_trans (prove_symbols s t K g S v hK hS)
  exact Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.add_le_add_right (Nat.mul_le_mul_left s ht) s)) 86))

end MlkPsim.LK.WalkUpdateCertificates
