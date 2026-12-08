import MlkPsim.NetworkCombinators
import MlkPsim.BipartiteEdgeSchedule

/-!
Concrete rotation-map groundwork for the expander construction in goal (c).
A regular undirected multigraph is represented by an involution on ports.
Squaring reverses the two incoming port labels; the bipartite double cover
reverses the side at every edge. These are actual finite constructions.
No expansion or expansion-preservation theorem is asserted in this module.
-/
namespace MlkPsim.Expander

/-- Loops and parallel edges are permitted; every vertex has exactly d ports. -/
structure RotationGraph (n d : Nat) where
  rotate : Fin n × Fin d → Fin n × Fin d
  involutive : ∀ p, rotate (rotate p) = p

namespace RotationGraph

variable {n d : Nat}

def neighbor (g : RotationGraph n d) (v : Fin n) (a : Fin d) : Fin n :=
  (g.rotate (v,a)).1

def adjacent (g : RotationGraph n d) (v w : Fin n) : Prop :=
  ∃ a, g.neighbor v a = w

theorem adjacent_symm (g : RotationGraph n d) {v w : Fin n}
    (h : g.adjacent v w) : g.adjacent w v := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(g.rotate (v,a)).2, ?_⟩
  have hrot := congrArg Prod.fst (g.involutive (v,a))
  simpa only [neighbor, ←ha] using hrot

/-- The first and second port along a two-edge walk. -/
def squareRotate (g : RotationGraph n d) (hd : 0 < d)
    (p : Fin n × Fin (d*d)) : Fin n × Fin (d*d) :=
  let q := g.rotate (p.1, Network.Grid.row hd p.2)
  let r := g.rotate (q.1, Network.Grid.col hd p.2)
  (r.1, Network.Grid.pair r.2 q.2)

theorem squareRotate_involutive (g : RotationGraph n d) (hd : 0 < d)
    (p : Fin n × Fin (d*d)) :
    g.squareRotate hd (g.squareRotate hd p) = p := by
  rcases p with ⟨v,k⟩
  generalize hq : g.rotate (v, Network.Grid.row hd k) = q
  generalize hr : g.rotate (q.1, Network.Grid.col hd k) = r
  have hq' : g.rotate q = (v, Network.Grid.row hd k) := by
    rw [←hq, g.involutive]
  have hr' : g.rotate r = (q.1, Network.Grid.col hd k) := by
    rw [←hr, g.involutive]
  simp only [squareRotate, hq, hr, Network.Grid.row_pair,
    Network.Grid.col_pair, Prod.eta, hr', hq',
    Network.Grid.pair_row_col]

private theorem degree_pos_of_square_port (k : Fin (d*d)) : 0 < d := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ d => omega

/-- Squaring doubles walk length and squares the degree, including degree zero. -/
def square (g : RotationGraph n d) : RotationGraph n (d*d) where
  rotate p := g.squareRotate (degree_pos_of_square_port p.2) p
  involutive p := g.squareRotate_involutive (degree_pos_of_square_port p.2) p

theorem square_neighbor_pair (g : RotationGraph n d) (v : Fin n)
    (a b : Fin d) :
    g.square.neighbor v (Network.Grid.pair a b) =
      g.neighbor (g.neighbor v a) b := by
  simp only [neighbor, square, squareRotate,
    Network.Grid.row_pair, Network.Grid.col_pair]

/-- A squared-graph edge is exactly a walk of two original edges. -/
theorem square_adjacent_iff (g : RotationGraph n d) (v w : Fin n) :
    g.square.adjacent v w ↔ ∃ u, g.adjacent v u ∧ g.adjacent u w := by
  constructor
  · rintro ⟨k,hk⟩
    have hd : 0 < d := degree_pos_of_square_port k
    let a := Network.Grid.row hd k
    let b := Network.Grid.col hd k
    refine ⟨g.neighbor v a, ⟨a,rfl⟩, b, ?_⟩
    have he := g.square_neighbor_pair v a b
    have hab : Network.Grid.pair a b = k := Network.Grid.pair_row_col hd k
    rw [hab] at he
    exact he.symm.trans hk
  · rintro ⟨u, ⟨a,ha⟩, ⟨b,hb⟩⟩
    refine ⟨Network.Grid.pair a b, ?_⟩
    rw [g.square_neighbor_pair, ha, hb]

/-- The left and right copies used by the bipartite double cover. -/
def left (v : Fin n) : Fin (2*n) := ⟨v.val, by omega⟩
def right (v : Fin n) : Fin (2*n) := ⟨n+v.val, by omega⟩
def side (v : Fin (2*n)) : Bool := decide (n ≤ v.val)

@[simp] theorem side_left (v : Fin n) : side (left v) = false := by
  simp [side, left, Nat.not_le_of_lt v.isLt]

@[simp] theorem side_right (v : Fin n) : side (right v) = true := by
  simp [side, right]

/-- Every finite index belongs to exactly one copy, with its original vertex. -/
theorem cover_cases (v : Fin (2*n)) :
    (∃ x : Fin n, v = left x) ∨ (∃ x : Fin n, v = right x) := by
  by_cases h : v.val < n
  · exact Or.inl ⟨⟨v.val,h⟩, by apply Fin.ext; rfl⟩
  · refine Or.inr ⟨⟨v.val-n, by have := v.isLt; omega⟩, ?_⟩
    apply Fin.ext
    simp only [right]
    omega

def coverRotate (g : RotationGraph n d) (p : Fin (2*n) × Fin d) :
    Fin (2*n) × Fin d :=
  if h : p.1.val < n then
    let q := g.rotate (⟨p.1.val,h⟩,p.2)
    (right q.1,q.2)
  else
    let q := g.rotate (⟨p.1.val-n,by have := p.1.isLt; omega⟩,p.2)
    (left q.1,q.2)

@[simp] theorem coverRotate_left (g : RotationGraph n d) (v : Fin n) (a : Fin d) :
    g.coverRotate (left v,a) =
      (right (g.rotate (v,a)).1,(g.rotate (v,a)).2) := by
  simp only [coverRotate, left, v.isLt, ↓reduceDIte]

@[simp] theorem coverRotate_right (g : RotationGraph n d) (v : Fin n) (a : Fin d) :
    g.coverRotate (right v,a) =
      (left (g.rotate (v,a)).1,(g.rotate (v,a)).2) := by
  simp only [coverRotate, right, show ¬ n+v.val<n by omega, ↓reduceDIte,
    Nat.add_sub_cancel_left]

def doubleCover (g : RotationGraph n d) : RotationGraph (2*n) d where
  rotate := g.coverRotate
  involutive p := by
    rcases p with ⟨v,a⟩
    rcases cover_cases v with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · simp only [coverRotate_left, coverRotate_right, Prod.eta, g.involutive]
    · simp only [coverRotate_right, coverRotate_left, Prod.eta, g.involutive]

theorem doubleCover_crosses (g : RotationGraph n d) (p : Fin (2*n) × Fin d) :
    side (g.doubleCover.rotate p).1 = !(side p.1) := by
  rcases p with ⟨v,a⟩
  rcases cover_cases v with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · simp [doubleCover]
  · simp [doubleCover]

/-- Exact input to the checked D²-stage edge scheduling construction. -/
def doubleCoverPorts (g : RotationGraph n d) :
    Network.Bipartite.Ports (side (n := n)) d where
  port v a := some (g.doubleCover.rotate (v,a))
  reciprocal i a j b h := by
    have he : g.doubleCover.rotate (i,a) = (j,b) := Option.some.inj h
    have hr := g.doubleCover.involutive (i,a)
    rw [he] at hr
    simp only [hr]
  crosses i a j b h := by
    have he : g.doubleCover.rotate (i,a) = (j,b) := Option.some.inj h
    have hc := g.doubleCover_crosses (i,a)
    simpa only [he] using hc

theorem doubleCoverPorts_adjacent_iff (g : RotationGraph n d) (v w : Fin n) :
    g.doubleCoverPorts.adjacent (left v) (right w) = true ↔ g.adjacent v w := by
  rw [g.doubleCoverPorts.adjacent_iff]
  constructor
  · rintro ⟨a,b,h⟩
    have he := congrArg (fun q => q.map (fun z => z.1.val)) h
    simp only [doubleCoverPorts, doubleCover, coverRotate_left, Option.map_some,
      Option.some.injEq, right, Option.map] at he
    refine ⟨a, ?_⟩
    apply Fin.ext
    change (g.rotate (v,a)).1.val = w.val
    omega
  · rintro ⟨a,h⟩
    refine ⟨a, (g.rotate (v,a)).2, ?_⟩
    simp only [doubleCoverPorts, doubleCover, coverRotate_left]
    change some (right (g.neighbor v a), (g.rotate (v,a)).2) = _
    rw [h]

/-- A certificate for every concrete outgoing port of the original graph. -/
def doubleCoverEdgeProof (g : RotationGraph n d) (U : Network.Wires (2*n))
    (v : Fin n) (a : Fin d) :
    Deriv [g.doubleCoverPorts.net.run U (left v)]
      [g.doubleCoverPorts.net.run U (right (g.neighbor v a))] :=
  g.doubleCoverPorts.edgeProof U (left v) (right (g.neighbor v a)) a
    (g.rotate (v,a)).2 (side_left v) (by
      simp only [doubleCoverPorts, doubleCover, coverRotate_left, neighbor])

theorem doubleCoverEdgeProof_symbols (g : RotationGraph n d)
    (U : Network.Wires (2*n)) (v : Fin n) (a : Fin d) (M : Nat)
    (hU : ∀ k, (U k).size+1 ≤ M) :
    (g.doubleCoverEdgeProof U v a).symbols ≤
      40*(d*d+1)*(2^(d*d)*M+1) := by
  exact g.doubleCoverPorts.edgeProof_symbols U (left v) (right (g.neighbor v a)) a
    (g.rotate (v,a)).2 (side_left v) _ M hU

/-- The regular graph now supplies a concrete bipartite comparator network. -/
def doubleCoverNetwork (g : RotationGraph n d) : Network.Net (2*n) :=
  g.doubleCoverPorts.net

theorem doubleCoverNetwork_depth (g : RotationGraph n d) :
    g.doubleCoverNetwork.depth = d*d := by
  exact g.doubleCoverPorts.net_depth

/-- A small non-loop example; squaring its sole edge returns to the input. -/
def twoVertex : RotationGraph 2 1 where
  rotate p := (p.1.rev,p.2)
  involutive p := by simp

theorem twoVertex_square_neighbor (v : Fin 2) :
    twoVertex.square.neighbor v 0 = v := by
  have h := twoVertex.square_neighbor_pair v 0 0
  simpa only [Network.Grid.pair, neighbor, twoVertex, Fin.rev_rev] using h

theorem twoVertex_cover_depth : twoVertex.doubleCoverNetwork.depth = 1 := by
  exact twoVertex.doubleCoverNetwork_depth

end RotationGraph
end MlkPsim.Expander
