import MlkPsim.PortNeighborhoodCounting
import MlkPsim.FinitePaddedCounting

/-! Loop padding of finite rotation graphs, with exact active formulas and
explicit constant false formulas at inactive vertices. -/

namespace MlkPsim.Expander.RotationGraph
variable {n N d : Nat}
def includeVertex (h : n≤N) (i : Fin n) : Fin N := ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩
def padRotate (g : RotationGraph n d) (h : n≤N) (p : Fin N × Fin d) : Fin N × Fin d :=
  if hv : p.1.val<n then
    let q := g.rotate (⟨p.1.val,hv⟩,p.2)
    (includeVertex h q.1,q.2)
  else p
theorem padRotate_include (g : RotationGraph n d) (h : n≤N) (p : Fin n × Fin d) :
    padRotate g h (includeVertex h p.1,p.2)=(includeVertex h (g.rotate p).1,(g.rotate p).2) := by
  simp only [padRotate,includeVertex,p.1.isLt,↓reduceDIte]
theorem padRotate_involutive (g : RotationGraph n d) (h : n≤N) (p : Fin N × Fin d) :
    padRotate g h (padRotate g h p)=p := by
  by_cases hv : p.1.val<n
  · let q : Fin n × Fin d := (⟨p.1.val,hv⟩,p.2)
    have he : p=(includeVertex h q.1,q.2) := rfl
    rw [he,padRotate_include,padRotate_include,g.involutive]
  · simp only [padRotate,hv,↓reduceDIte]
def padVertices (g : RotationGraph n d) (h : n≤N) : RotationGraph N d where
  rotate := padRotate g h
  involutive := padRotate_involutive g h
theorem padVertices_neighbor (g : RotationGraph n d) (h : n≤N) (i : Fin n) (a : Fin d) :
    (g.padVertices h).neighbor (includeVertex h i) a=includeVertex h (g.neighbor i a) := by
  exact congrArg Prod.fst (padRotate_include g h (i,a))
theorem padVertices_inactive (g : RotationGraph n d) (h : n≤N) (i : Fin N) (hi : ¬i.val<n) (a : Fin d) :
    (g.padVertices h).neighbor i a=i := by simp only [neighbor,padVertices,padRotate,hi,↓reduceDIte]
end MlkPsim.Expander.RotationGraph

namespace MlkPsim.LK.FiniteRotationPadding
open PermutationCounting CarrySave BalancedCarrySave Expander
def family (r : Nat) {n : Nat} (S : Fin n → Formula) : Family r := fun i => extend S i.val
theorem family_active (r : Nat) {n : Nat} (h : n≤2^r) (S : Fin n → Formula) (i : Fin n) :
    family r S (RotationGraph.includeVertex h i)=S i := by simp only [family,RotationGraph.includeVertex,extend_below S i.val i.isLt]
theorem counter_identity (r : Nat) {n : Nat} (S : Fin n → Formula) :
    counter r (family r S)=FinitePaddedCounting.counter r S := by
  apply CounterBlockStructure.build_congr
  intro i hi
  rw [extend_below _ i hi]
  rfl
def neighbors {n d : Nat} (g : RotationGraph n d) (S : Fin n → Formula) (i : Fin n) :=
  NeighborhoodCounting.join ((List.finRange d).map (fun a => S (g.neighbor i a)))
def next {n d : Nat} (g : RotationGraph n d) (S : Fin n → Formula) (i : Fin n) :=
  Formula.disj (S i) (neighbors g S i)
def fresh {n d : Nat} (g : RotationGraph n d) (S : Fin n → Formula) (i : Fin n) :=
  Formula.conj (next g S i) (.neg (S i))
def offNeighbors (s : Nat) := NeighborhoodCounting.join ((List.finRange (2^s)).map (fun _ => Formula.bot))
def offNext (s : Nat) := Formula.disj .bot (offNeighbors s)
def offFresh (s : Nat) := Formula.conj (offNext s) (.neg .bot)
theorem neighbors_active (r s : Nat) {n : Nat} (h : n≤2^r) (g : RotationGraph n (2^s))
    (S : Fin n → Formula) (i : Fin n) :
    PortNeighborhoodCounting.neighbors r s (g.padVertices h) (family r S) (RotationGraph.includeVertex h i)=neighbors g S i := by
  simp only [PortNeighborhoodCounting.neighbors,neighbors,RotationGraph.padVertices_neighbor,family_active]
theorem next_active (r s : Nat) {n : Nat} (h : n≤2^r) (g : RotationGraph n (2^s))
    (S : Fin n → Formula) (i : Fin n) :
    PortNeighborhoodCounting.next r s (g.padVertices h) (family r S) (RotationGraph.includeVertex h i)=next g S i := by
  simp only [PortNeighborhoodCounting.next,next,family_active,neighbors_active]
theorem fresh_active (r s : Nat) {n : Nat} (h : n≤2^r) (g : RotationGraph n (2^s))
    (S : Fin n → Formula) (i : Fin n) :
    PortNeighborhoodCounting.fresh r s (g.padVertices h) (family r S) (RotationGraph.includeVertex h i)=fresh g S i := by
  simp only [PortNeighborhoodCounting.fresh,fresh,next_active,family_active]
theorem family_inactive (r : Nat) {n : Nat} (S : Fin n → Formula) (i : Fin (2^r)) (hi : ¬i.val<n) :
    family r S i=.bot := by simp only [family,extend,hi,↓reduceDIte]
theorem neighbors_inactive (r s : Nat) {n : Nat} (h : n≤2^r) (g : RotationGraph n (2^s))
    (S : Fin n → Formula) (i : Fin (2^r)) (hi : ¬i.val<n) :
    PortNeighborhoodCounting.neighbors r s (g.padVertices h) (family r S) i=offNeighbors s := by
  simp only [PortNeighborhoodCounting.neighbors,RotationGraph.padVertices_inactive _ _ _ hi,family_inactive _ S i hi,offNeighbors]
theorem next_inactive (r s : Nat) {n : Nat} (h : n≤2^r) (g : RotationGraph n (2^s))
    (S : Fin n → Formula) (i : Fin (2^r)) (hi : ¬i.val<n) :
    PortNeighborhoodCounting.next r s (g.padVertices h) (family r S) i=offNext s := by
  simp only [PortNeighborhoodCounting.next,family_inactive _ S i hi,neighbors_inactive _ _ _ _ _ _ hi,offNext]
theorem fresh_inactive (r s : Nat) {n : Nat} (h : n≤2^r) (g : RotationGraph n (2^s))
    (S : Fin n → Formula) (i : Fin (2^r)) (hi : ¬i.val<n) :
    PortNeighborhoodCounting.fresh r s (g.padVertices h) (family r S) i=offFresh s := by
  simp only [PortNeighborhoodCounting.fresh,family_inactive _ S i hi,next_inactive _ _ _ _ _ _ hi,offFresh]
theorem offNeighbors_atoms (s : Nat) : (offNeighbors s).AllAtoms (fun i => i<0) := by
  apply PortNeighborhoodCounting.join_atoms
  intro F hF; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hF; trivial
theorem offNext_atoms (s : Nat) : (offNext s).AllAtoms (fun i => i<0) := ⟨True.intro,offNeighbors_atoms s⟩
theorem offFresh_atoms (s : Nat) : (offFresh s).AllAtoms (fun i => i<0) := ⟨offNext_atoms s,True.intro⟩
theorem offNeighbors_eval (s : Nat) (v) : (offNeighbors s).beval v=false := by
  simp only [offNeighbors,NeighborhoodCounting.join_eval,List.any_map,Formula.beval]
  simp [Formula.beval]
theorem offNext_eval (s : Nat) (v) : (offNext s).beval v=false := by
  simp only [offNext,Formula.beval,offNeighbors_eval,Bool.false_or]
theorem offFresh_eval (s : Nat) (v) : (offFresh s).beval v=false := by
  simp only [offFresh,Formula.beval,offNext_eval,Bool.false_and]
end MlkPsim.LK.FiniteRotationPadding
