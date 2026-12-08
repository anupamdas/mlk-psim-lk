import MlkPsim.PortHalverCertificates

/-! Exact carrier casts for reciprocal ports and formula neighborhoods. -/

namespace MlkPsim.Network.Bipartite.Ports
variable {m n D : Nat} {side : Fin m → Bool}
def recast (h : n=m) (g : Ports side D) : Ports (fun i => side (Fin.cast h i)) D := by
  subst n; exact g
theorem recast_adjacent (h : n=m) (g : Ports side D) (i j : Fin n) :
    (g.recast h).adjacent i j=g.adjacent (Fin.cast h i) (Fin.cast h j) := by
  subst n; rfl
theorem recast_run (h : n=m) (g : Ports side D) (U : Wires n) (i : Fin n) :
    (g.recast h).net.run U i=g.net.run (fun j => U (Fin.cast h.symm j)) (Fin.cast h i) := by
  subst n; rfl
end MlkPsim.Network.Bipartite.Ports

namespace MlkPsim.LK.NeighborhoodCounting
open Network.Bipartite
variable {m n D : Nat} {side : Fin m → Bool}
theorem recast_selected (h : n=m) (c : Bool) (U : Fin n → Formula) (i : Fin n) :
    selected (fun j => side (Fin.cast h j)) c U i=
      selected side c (fun j => U (Fin.cast h.symm j)) (Fin.cast h i) := by
  subst n; rfl
theorem recast_neighborhood (h : n=m) (g : Ports side D) (U : Fin n → Formula) (i : Fin n) :
    neighborhood (g.recast h).adjacent U i=
      neighborhood g.adjacent (fun j => U (Fin.cast h.symm j)) (Fin.cast h i) := by
  subst n; rfl
end MlkPsim.LK.NeighborhoodCounting
