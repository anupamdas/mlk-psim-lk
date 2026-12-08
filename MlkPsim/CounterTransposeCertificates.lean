import MlkPsim.BoundaryCountingCertificates

/-! Actual LK equality between row-major and column-major matrix counters.
The conversion is an explicit finite permutation with polynomial tree cost. -/
namespace MlkPsim.LK.CounterTransposeCertificates
open PermutationCounting BoundaryCountingCertificates
open Network

theorem count_eq (r s : Nat) : 2^(r+s)=2^(s+r) := congrArg (fun k => 2^k) (Nat.add_comm r s)

def forward (r s : Nat) (i : Fin (2^(r+s))) : Fin (2^(r+s)) :=
  let p := decode s r (Fin.cast (count_eq r s) i)
  encode r s (p.2,p.1)

def backward (r s : Nat) (i : Fin (2^(r+s))) : Fin (2^(r+s)) :=
  let p := decode r s i
  Fin.cast (count_eq s r) (encode s r (p.2,p.1))

theorem backward_forward (r s : Nat) (i : Fin (2^(r+s))) : backward r s (forward r s i)=i := by
  simp [backward,forward,Prod.eta]

theorem forward_backward (r s : Nat) (i : Fin (2^(r+s))) : forward r s (backward r s i)=i := by
  simp [backward,forward,Prod.eta]

def permutation (r s : Nat) : Perm (2^(r+s)) where
  toFun := forward r s
  invFun := backward r s
  left_inv := backward_forward r s
  right_inv := forward_backward r s

def rows (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) : Family (r+s) :=
  fun i => f (decode r s i).1 (decode r s i).2

def columns (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) : Family (r+s) :=
  fun i => f (decode s r (Fin.cast (count_eq r s) i)).2 (decode s r (Fin.cast (count_eq r s) i)).1

theorem rows_forward (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) :
    (fun i => rows r s f ((permutation r s).toFun i))=columns r s f := by
  funext i
  simp only [rows,permutation,forward,decode_encode,columns]

def formula (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) : Formula :=
  PermutationCounting.formula (r+s) (rows r s f) (columns r s f)

def prove (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) : Proof [] [formula r s f] :=
  DAG.castProof rfl (by rw [rows_forward]; rfl)
    (PermutationCounting.permutation (r+s) (permutation r s) (rows r s f))

theorem prove_symbols (r s K : Nat) (f : Fin (2^r) → Fin (2^s) → Formula)
    (hK : 1≤K) (hf : ∀i j, (f i j).size≤K) :
    (prove r s f).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+s))^86*K := by
  simp only [prove,DAG.castProof_symbols]
  exact permutation_symbols_polynomial (r+s) (permutation r s) (rows r s f) K hK
    (fun i => hf (decode r s i).1 (decode r s i).2)

theorem formula_eval (r s : Nat) (f : Fin (2^r) → Fin (2^s) → Formula) (v : Nat → Bool) :
    (formula r s f).beval v=true ↔
      Counting.count (fun i => (rows r s f i).beval v)=
        Counting.count (fun i => (columns r s f i).beval v) := by
  rw [formula,PermutationCounting.formula,CountingEquality.pairEq_eval _ _ _ v
    (counter_width _ _) (counter_width _ _),FiniteCounting.counter_value,FiniteCounting.counter_value]

end MlkPsim.LK.CounterTransposeCertificates
