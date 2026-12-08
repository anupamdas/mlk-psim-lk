import MlkPsim.CounterMatrixStructure

/-! A single permutation changes (vertex,(port,copy)) order to
(copy,(vertex,port)) order, counting the complete ordinary LK tree. -/
namespace MlkPsim.LK.CounterTripleTranspose
open CarrySave BalancedCarrySave CountingEquality PermutationCounting BoundaryCountingCertificates Network

theorem count_eq (r s h : Nat) : 2^(r+(s+h))=2^(h+(r+s)) := congrArg (fun k => 2^k) (by omega)
def forward (r s h : Nat) (i : Fin (2^(r+(s+h)))) : Fin (2^(r+(s+h))) :=
  let z := decode h (r+s) (Fin.cast (count_eq r s h) i)
  let p := decode r s z.2
  encode r (s+h) (p.1,encode s h (p.2,z.1))
def backward (r s h : Nat) (i : Fin (2^(r+(s+h)))) : Fin (2^(r+(s+h))) :=
  let z := decode r (s+h) i
  let p := decode s h z.2
  Fin.cast (count_eq r s h).symm (encode h (r+s) (p.2,encode r s (z.1,p.1)))
theorem backward_forward (r s h : Nat) (i) : backward r s h (forward r s h i)=i := by
  simp [backward,forward,Prod.eta]
theorem forward_backward (r s h : Nat) (i) : forward r s h (backward r s h i)=i := by
  simp [backward,forward,Prod.eta]
def permutation (r s h : Nat) : Perm (2^(r+(s+h))) where
  toFun := forward r s h
  invFun := backward r s h
  left_inv := backward_forward r s h
  right_inv := forward_backward r s h

def rows (r s h : Nat) (f : Fin (2^r) → Fin (2^s) → Fin (2^h) → Formula) : Family (r+(s+h)) :=
  fun i => let z := decode r (s+h) i; let p := decode s h z.2; f z.1 p.1 p.2
def cols (r s h : Nat) (f : Fin (2^r) → Fin (2^s) → Fin (2^h) → Formula) : Family (h+(r+s)) :=
  fun i => let z := decode h (r+s) i; let p := decode r s z.2; f p.1 p.2 z.1

theorem counter_cast (a b : Nat) (h : a=b) (f : Family a) :
    counter a f=counter b (fun i => f (Fin.cast (congrArg (fun k => 2^k) h.symm) i)) := by
  cases h; rfl

theorem permuted (r s h : Nat) (f : Fin (2^r) → Fin (2^s) → Fin (2^h) → Formula) :
    counter (r+(s+h)) (fun i => rows r s h f ((permutation r s h).toFun i))=counter (h+(r+s)) (cols r s h f) := by
  rw [counter_cast _ _ (show r+(s+h)=h+(r+s) by omega)]
  congr 1
  funext i
  simp [rows,permutation,forward,cols]

def formula (r s h : Nat) (f : Fin (2^r) → Fin (2^s) → Fin (2^h) → Formula) :=
  pairEq (1+2*(r+(s+h))) (counter (r+(s+h)) (rows r s h f)) (counter (h+(r+s)) (cols r s h f))
def prove (r s h : Nat) (f : Fin (2^r) → Fin (2^s) → Fin (2^h) → Formula) : Proof [] [formula r s h f] :=
  DAG.castProof rfl (by unfold PermutationCounting.formula; rw [permuted]; rfl)
    (PermutationCounting.permutation (r+(s+h)) (permutation r s h) (rows r s h f))
theorem prove_symbols (r s h K : Nat) (f : Fin (2^r) → Fin (2^s) → Fin (2^h) → Formula)
    (hK : 1≤K) (hf : ∀i j k, (f i j k).size≤K) :
    (prove r s h f).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+(s+h)))^86*K := by
  simp only [prove,DAG.castProof_symbols]
  exact permutation_symbols_polynomial _ _ _ _ hK (fun i => hf _ _ _)
end MlkPsim.LK.CounterTripleTranspose
