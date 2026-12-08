import MlkPsim.LazyTensorPortLayout
import MlkPsim.PairEqualityWidth

/-! Remove three false flag slots after an explicit permutation, and retain
the exact replicated original counter. Every imported proof is used once. -/
namespace MlkPsim.LK.SparsePermutationReplication
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Network

def ports (a s : Nat) (S : Family a) := PortReplicationCertificates.ports a s S
def sparse (a s : Nat) (S : Family a) := SparseBlockCounterBridge.selected (a+s) 2 (ports a s S)
def repeated (a s : Nat) (S : Family a) := PortReplicationCertificates.repeated a s (counter a S) (counter_width _ _)
theorem ports_width (a s R : Nat) (hR : R=a+s+2) (S : Family a) :
    PairWidth (counter (a+s) (ports a s S)) (1+2*R) :=
  CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _)
theorem sparse_width (a s R : Nat) (hR : R=a+s+2) (S : Family a) :
    PairWidth (counter (a+s+2) (sparse a s S)) (1+2*R) := by
  rw [hR]; exact counter_width _ _
theorem repeated_width (a s R : Nat) (hR : R=a+s+2) (S : Family a) :
    PairWidth (repeated a s S) (1+2*R) :=
  CounterPaddingStructure.width_mono _ (by omega) (PortReplicationCertificates.repeated_width _ _ _ _)
def formula (a s R : Nat) (F : Family R) (S : Family a) :=
  pairEq (1+2*R) (counter R F) (repeated a s S)

def permutationProof (a s R : Nat) (F : Family R) (S : Family a) (p : Perm (2^R))
    (hp : counter R (fun i => F (p.toFun i))=counter (a+s+2) (sparse a s S)) :
    Proof [] [pairEq (1+2*R) (counter R F) (counter (a+s+2) (sparse a s S))] :=
  DAG.castProof rfl (by unfold PermutationCounting.formula; rw [hp])
    (PermutationCounting.permutation R p F)
def sparseProof (a s R : Nat) (hR : R=a+s+2) (S : Family a) :
    Proof [] [pairEq (1+2*R) (counter (a+s) (ports a s S)) (counter (a+s+2) (sparse a s S))] :=
  DAG.castProof rfl (by rw [hR]; rfl) (SparseBlockCounterBridge.prove (a+s) 2 (ports a s S))
def joinRule (a s R : Nat) (hR : R=a+s+2) (F : Family R) (S : Family a) :=
  CountingEqualityJoin.joinRule (1+2*R) (counter R F) (counter (a+s+2) (sparse a s S)) (counter (a+s) (ports a s S))
    (counter_width _ _) (sparse_width a s R hR S) (ports_width a s R hR S)
def middleProof (a s R : Nat) (hR : R=a+s+2) (F : Family R) (S : Family a) (p : Perm (2^R))
    (hp : counter R (fun i => F (p.toFun i))=counter (a+s+2) (sparse a s S)) :
    Proof [] [pairEq (1+2*R) (counter R F) (counter (a+s) (ports a s S))] :=
  (joinRule a s R hR F S).applyClosedTwo (permutationProof a s R F S p hp) (sparseProof a s R hR S)
def widthRule (a s R : Nat) (hR : R=a+s+2) (S : Family a) :=
  PairEqualityWidth.rule (1+2*(a+s)) (1+2*R) (by omega)
    (counter (a+s) (ports a s S)) (repeated a s S) (counter_width _ _) (PortReplicationCertificates.repeated_width _ _ _ _)
def replicationProof (a s R : Nat) (hR : R=a+s+2) (S : Family a) :
    Proof [] [pairEq (1+2*R) (counter (a+s) (ports a s S)) (repeated a s S)] :=
  (widthRule a s R hR S).applyClosed (PortReplicationCertificates.prove a s S)
def transRule (a s R : Nat) (hR : R=a+s+2) (F : Family R) (S : Family a) :=
  CountingEquality.transRule (1+2*R) (counter R F) (counter (a+s) (ports a s S)) (repeated a s S)
    (counter_width _ _) (ports_width a s R hR S) (repeated_width a s R hR S)
def prove (a s R : Nat) (hR : R=a+s+2) (F : Family R) (S : Family a) (p : Perm (2^R))
    (hp : counter R (fun i => F (p.toFun i))=counter (a+s+2) (sparse a s S)) :
    Proof [] [formula a s R F S] :=
  (transRule a s R hR F S).applyClosedTwo (middleProof a s R hR F S p hp) (replicationProof a s R hR S)

end MlkPsim.LK.SparsePermutationReplication
