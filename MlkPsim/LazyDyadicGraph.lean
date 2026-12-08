import MlkPsim.LazyCutCounterBridge
import MlkPsim.EdgeExpansionEncoding

/-! A dyadic-degree presentation of the actual lazy graph and its exact cut syntax. -/
namespace MlkPsim.LK.LazyDyadicGraph
open Expander Network RotationGraph PermutationCounting

def castDegree {n d e : Nat} (h : d=e) (g : RotationGraph n d) : RotationGraph n e := h ▸ g

theorem castDegree_neighbor {n d e : Nat} (h : d=e) (g : RotationGraph n d)
    (v : Fin n) (a : Fin e) : (castDegree h g).neighbor v a=g.neighbor v (Fin.cast h.symm a) := by
  cases h
  rfl

theorem degree_eq (s : Nat) : 2*2^s=2^(s+1) := by rw [Nat.pow_succ]; ac_rfl

def graph (r s : Nat) (g : RotationGraph (2^r) (2^s)) : RotationGraph (2^r) (2^(s+1)) :=
  castDegree (degree_eq s) g.lazyGraph

theorem decode_vertex (r s : Nat) (i : Fin (2^(r+s+1))) :
    (BoundaryCountingCertificates.decode r (s+1) i).1=(LazyBoundaryCertificates.decode r s i).1 := by
  apply Fin.ext
  simp only [BoundaryCountingCertificates.decode,LazyBoundaryCertificates.decode,Grid.row,Fin.coe_cast]
  rw [degree_eq s]

theorem decode_port (r s : Nat) (i : Fin (2^(r+s+1))) :
    Fin.cast (degree_eq s).symm (BoundaryCountingCertificates.decode r (s+1) i).2=
      (LazyBoundaryCertificates.decode r s i).2 := by
  apply Fin.ext
  simp only [BoundaryCountingCertificates.decode,LazyBoundaryCertificates.decode,Grid.col,Fin.coe_cast]
  rw [degree_eq s]

theorem cut_eq (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    BoundaryCountingCertificates.cut r (s+1) (graph r s g) S=
      LazyBoundaryCertificates.lazyCut r s g S := by
  funext i
  change Formula.conj _ (.neg (S ((graph r s g).neighbor _ _)))=_
  rw [graph,castDegree_neighbor]
  change Formula.conj (S (BoundaryCountingCertificates.decode r (s+1) i).1)
    (.neg (S (g.lazyGraph.neighbor (BoundaryCountingCertificates.decode r (s+1) i).1
      (Fin.cast (degree_eq s).symm (BoundaryCountingCertificates.decode r (s+1) i).2))))=_
  rw [decode_vertex,decode_port]
  rfl

def cutBridge (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    Proof [] [CountingEquality.pairEq (1+2*(r+s+1))
      (counter (r+s) (BoundaryCountingCertificates.cut r s g S))
      (counter (r+(s+1)) (BoundaryCountingCertificates.cut r (s+1) (graph r s g) S))] :=
  DAG.castProof rfl (by rw [cut_eq]; rfl) (LazyCutCounterBridge.prove r s g S)

theorem cutBridge_symbols (r s : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r)
    (K : Nat) (hK : 1≤K) (hS : ∀i, (S i).size≤K) :
    (cutBridge r s g S).symbols≤LazyCutCounterBridge.coefficient*(2^(r+s+1))^86*K := by
  simpa only [cutBridge,DAG.castProof_symbols] using LazyCutCounterBridge.prove_symbols r s g S K hK hS

end MlkPsim.LK.LazyDyadicGraph
