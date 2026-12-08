import MlkPsim.PortNeighborhoodCounting
import MlkPsim.RotationBipartiteExpansion

namespace MlkPsim.LK.CoverNeighborhoodSupport
open Expander Expander.RotationGraph
open NeighborhoodCounting
variable {n d : Nat}

def atoms (n : Nat) : Fin n → Formula := fun i => .atom i.val
def selection (n : Nat) (c : Bool) : Fin (2*n) → Formula := selected (side (n:=n)) c (atoms (2*n))
def neighborhoodFormula (g : RotationGraph n d) (c : Bool) (j : Fin (2*n)) :=
  NeighborhoodCounting.neighborhood g.doubleCoverPorts.adjacent (selection n c) j
def portSupport (g : RotationGraph n d) (j : Fin (2*n)) : List Nat :=
  (List.finRange d).map (fun a => (g.doubleCover.neighbor j a).val)
theorem portSupport_length (g : RotationGraph n d) (j : Fin (2*n)) : (portSupport g j).length=d := by
  simp [portSupport]
theorem adjacent_neighbor (g : RotationGraph n d) (i j : Fin (2*n))
    (h : g.doubleCoverPorts.adjacent i j=true) : ∃a, g.doubleCover.neighbor j a=i := by
  obtain ⟨a,b,hab⟩ := (g.doubleCoverPorts.adjacent_iff i j).mp h
  have hr := g.doubleCoverPorts.reciprocal i a j b hab
  change some (g.doubleCover.rotate (j,b))=some (i,a) at hr
  refine ⟨b,?_⟩
  exact congrArg Prod.fst (Option.some.inj hr)
theorem neighborhood_atoms (g : RotationGraph n d) (c : Bool) (j : Fin (2*n)) :
    (neighborhoodFormula g c j).AllAtoms (fun i => i∈portSupport g j) := by
  apply PortNeighborhoodCounting.join_atoms
  intro F hF
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hF
  unfold edgeTerm
  split
  · rename_i he
    obtain ⟨a,ha⟩ := adjacent_neighbor g i j he
    unfold selection selected
    split
    · change i.val∈portSupport g j
      exact List.mem_map.mpr ⟨a,by simp [List.finRange,List.mem_ofFn],congrArg Fin.val ha⟩
    · trivial
  · trivial
theorem neighborhood_size (g : RotationGraph n d) (c : Bool) (j : Fin (2*n)) :
    (neighborhoodFormula g c j).size≤(2*n)*2+1 :=
  NeighborhoodCounting.neighborhood_size g.doubleCoverPorts.adjacent _ 1 (by decide)
    (NeighborhoodCounting.selected_size _ c _ 1 (by decide) (fun _ => Nat.le_refl _)) j

end MlkPsim.LK.CoverNeighborhoodSupport
