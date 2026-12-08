import MlkPsim.InnerMismatchRule

namespace MlkPsim.LK.InnerMismatchCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
open BoundaryCountingCertificates (complement cut)

def majority (u : Nat) (S : Family u) := InnerMismatchSyntax.majority u (counter u S)
def disagreement (u : Nat) (S : Family u) := ConditionalMismatch.disagreement u (majority u S) S

def pairs (u t : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) (k : Nat) : Pair :=
  if k=0 then counter u S
  else if k=1 then counter u (complement u S)
  else if k=2 then counter u (disagreement u S)
  else if k=3 then counter (u+t) (cut u t h S)
  else if k=4 then counter (u+t) (cut u t h (complement u S))
  else ([],[])

theorem widths (u t : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :
    InnerMismatchSyntax.Widths u t (pairs u t h S) := by
  intro k
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ 5≤k := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | hk
  all_goals simp only [pairs,InnerMismatchSyntax.height,↓reduceIte]
  all_goals try exact counter_width _ _
  have h0 : k≠0 := by omega
  have h1 : k≠1 := by omega
  have h2 : k≠2 := by omega
  have h3 : k≠3 := by omega
  have h4 : k≠4 := by omega
  simp [h0,h1,h2,h3,h4,PairWidth]

def source (u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :=
  InnerMismatchSyntax.source u t b (pairs u t h S)
def formula (u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :=
  InnerMismatchSyntax.target u t q b (pairs u t h S)

theorem source_expansion (u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :
    source u t b h S 0=EdgeExpansionEncoding.formula u t h b S := rfl
theorem source_complement (u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :
    source u t b h S 1=EdgeExpansionEncoding.formula u t h b (complement u S) := rfl
theorem source_boundary (u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :
    source u t b h S 2=BoundaryCountingCertificates.formula u t h S := rfl
theorem source_partition (u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :
    source u t b h S 3=FiniteComplementCertificates.partition u S := rfl
theorem source_false (u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :
    source u t b h S 4=ConditionalMismatch.formula u false (majority u S) S := rfl
theorem source_true (u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) :
    source u t b h S 5=ConditionalMismatch.formula u true (majority u S) S := rfl

def sourceProof (u t b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u)
    (eS : Proof [] [EdgeExpansionEncoding.formula u t h b S])
    (eC : Proof [] [EdgeExpansionEncoding.formula u t h b (complement u S)])
    (k : Nat) (hk : k∈List.range 6) : Proof [] [source u t b h S k] :=
  if h0 : k=0 then DAG.castProof rfl (by rw [h0,source_expansion]) eS
  else if h1 : k=1 then DAG.castProof rfl (by rw [h1,source_complement]) eC
  else if h2 : k=2 then DAG.castProof rfl (by rw [h2,source_boundary]; rfl) (BoundaryCountingCertificates.prove u t h S)
  else if h3 : k=3 then DAG.castProof rfl (by rw [h3,source_partition]) (FiniteComplementCertificates.partitionProof u S)
  else if h4 : k=4 then DAG.castProof rfl (by rw [h4,source_false]) (ConditionalMismatch.prove u false (majority u S) S)
  else DAG.castProof rfl (by
    have hkl := List.mem_range.mp hk
    have h5 : k=5 := by omega
    rw [h5,source_true]) (ConditionalMismatch.prove u true (majority u S) S)

def prove (u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) (hb : b<2^q)
    (eS : Proof [] [EdgeExpansionEncoding.formula u t h b S])
    (eC : Proof [] [EdgeExpansionEncoding.formula u t h b (complement u S)]) : Proof [] [formula u t q b h S] :=
  InnerMismatchSyntax.proveFromSources u t q b (pairs u t h S) (widths u t h S) hb (sourceProof u t b h S eS eC)

theorem formula_eval (u t q b : Nat) (h : RotationGraph (2^u) (2^t)) (S : Family u) (hb : b<2^q) (v) :
    (formula u t q b h S).beval v=true ↔
      2^t*Network.Counting.count (fun i => (disagreement u S i).beval v)≤b*h.boundary (fun i => (S i).beval v) := by
  rw [formula,InnerMismatchSyntax.target_eval _ _ _ _ _ (widths u t h S) hb v]
  change 2^t*pairValue v (counter u (disagreement u S))≤b*pairValue v (counter (u+t) (cut u t h S)) ↔ _
  rw [FiniteCounting.counter_value,BoundaryCountingCertificates.counter_value]

end MlkPsim.LK.InnerMismatchCertificates
