import MlkPsim.HalverCompatibility

/-!
The bounded-degree graph-to-network step of Jeřábek's Lemma 3.4.
An edge is stored at one of D ports at either endpoint, with reciprocal port
labels. No matching decomposition is supplied: the D² comparator layers are
constructed from the two endpoint labels. Expansion is not needed here.
-/
namespace MlkPsim.Network.Bipartite

/-- A bipartite graph of maximum port degree D. Parallel edges are harmless.
Unused ports are represented by `none`; reciprocal ports certify undirected
incidence, and every occupied port crosses the specified bipartition. -/
structure Ports {m : Nat} (side : Fin m → Bool) (D : Nat) where
  port : Fin m → Fin D → Option (Fin m × Fin D)
  reciprocal : ∀ i a j b, port i a = some (j,b) → port j b = some (i,a)
  crosses : ∀ i a j b, port i a = some (j,b) → side j = !(side i)

namespace Ports

variable {m D : Nat} {side : Fin m → Bool}

def selected (g : Ports side D) (a b : Fin D) (i : Fin m) : Option (Fin m) :=
  if side i then
    match g.port i b with
    | none => none
    | some (j,c) => if c = a then some j else none
  else
    match g.port i a with
    | none => none
    | some (j,c) => if c = b then some j else none

theorem selected_low (g : Ports side D) (a b : Fin D) (i j : Fin m)
    (hi : side i = false) (he : g.port i a = some (j,b)) :
    g.selected a b i = some j := by simp [selected,hi,he]

theorem selected_high (g : Ports side D) (a b : Fin D) (i j : Fin m)
    (hi : side i = true) (he : g.port i b = some (j,a)) :
    g.selected a b i = some j := by simp [selected,hi,he]

theorem selected_spec (g : Ports side D) (a b : Fin D) (i j : Fin m)
    (h : g.selected a b i = some j) :
    (side i = false ∧ g.port i a = some (j,b)) ∨
    (side i = true ∧ g.port i b = some (j,a)) := by
  cases hs : side i with
  | false =>
    left
    refine ⟨rfl,?_⟩
    simp only [selected,hs,Bool.false_eq_true,↓reduceIte] at h
    cases hp : g.port i a with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨k,c⟩
      simp only [hp] at h
      split at h
      · rename_i hc
        subst c
        have hk : k = j := Option.some.inj h
        subst k
        rfl
      · simp at h
  | true =>
    right
    refine ⟨rfl,?_⟩
    simp only [selected,hs,↓reduceIte] at h
    cases hp : g.port i b with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨k,c⟩
      simp only [hp] at h
      split at h
      · rename_i hc
        subst c
        have hk : k = j := Option.some.inj h
        subst k
        rfl
      · simp at h

theorem selected_reciprocal (g : Ports side D) (a b : Fin D) (i j : Fin m)
    (h : g.selected a b i = some j) : g.selected a b j = some i := by
  rcases g.selected_spec a b i j h with ⟨hi,he⟩ | ⟨hi,he⟩
  · have hj := g.crosses i a j b he
    simp only [hi,Bool.not_false] at hj
    exact g.selected_high a b j i hj (g.reciprocal i a j b he)
  · have hj := g.crosses i b j a he
    simp only [hi,Bool.not_true] at hj
    exact g.selected_low a b j i hj (g.reciprocal i b j a he)

theorem selected_crosses (g : Ports side D) (a b : Fin D) (i j : Fin m)
    (h : g.selected a b i = some j) : side j = !(side i) := by
  rcases g.selected_spec a b i j h with ⟨_,he⟩ | ⟨_,he⟩
  · exact g.crosses i a j b he
  · exact g.crosses i b j a he

def partner (g : Ports side D) (a b : Fin D) (i : Fin m) : Fin m :=
  match g.selected a b i with
  | none => i
  | some j => j

theorem partner_selected (g : Ports side D) (a b : Fin D) (i j : Fin m)
    (h : g.selected a b i = some j) : g.partner a b i = j := by
  simp [partner,h]

theorem partner_partner (g : Ports side D) (a b : Fin D) (i : Fin m) :
    g.partner a b (g.partner a b i) = i := by
  cases hs : g.selected a b i with
  | none => simp [partner,hs]
  | some j =>
    rw [g.partner_selected a b i j hs]
    exact g.partner_selected a b j i (g.selected_reciprocal a b i j hs)

theorem partner_side (g : Ports side D) (a b : Fin D) (i : Fin m)
    (h : g.partner a b i ≠ i) : side (g.partner a b i) = !(side i) := by
  cases hs : g.selected a b i with
  | none => simp [partner,hs] at h
  | some j =>
    rw [g.partner_selected a b i j hs]
    exact g.selected_crosses a b i j hs

def stage (g : Ports side D) (a b : Fin D) : Stage side where
  layer := {
    partner := g.partner a b
    partner_partner := g.partner_partner a b
    high := side
    high_partner := g.partner_side a b
  }
  high_eq := fun _ => rfl

/-- Lexicographic schedule of all pairs of endpoint port labels. -/
def schedule (g : Ports side D) : List (Stage side) :=
  (List.ofFn (fun a : Fin D => List.ofFn (fun b : Fin D => g.stage a b))).flatten

theorem schedule_length (g : Ports side D) : g.schedule.length = D*D := by
  have length_flatten {α : Type} (n k : Nat) (f : Fin n → List α)
      (h : ∀ i, (f i).length = k) : (List.ofFn f).flatten.length = n*k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ]
      simp only [List.flatten_cons,List.length_append,h]
      rw [ih (fun i => f i.succ) (fun i => h i.succ)]
      simp [Nat.add_mul,Nat.add_comm]
  exact length_flatten D D _ (fun _ => List.length_ofFn)

theorem stage_mem_schedule (g : Ports side D) (a b : Fin D) :
    g.stage a b ∈ g.schedule := by
  apply List.mem_flatten.mpr
  refine ⟨List.ofFn (fun b : Fin D => g.stage a b),?_,?_⟩
  · exact List.mem_ofFn.mpr ⟨a,rfl⟩
  · exact List.mem_ofFn.mpr ⟨b,rfl⟩

/-- Extract a computational occurrence witness using decidable equality of
wire indices. The existence proof is used solely to justify termination with
a found edge; there is no choice of an arbitrary proof or network. -/
def locateEdge (i j : Fin m) : (ss : List (Stage side)) →
    (∃ s, s ∈ ss ∧ s.layer.partner i = j) → EdgeAt i j ss
  | [],h => False.elim (by simp at h)
  | s::ss,h =>
    if he : s.layer.partner i = j then .here s ss he
    else .later s (locateEdge i j ss (by
      obtain ⟨t,ht,he'⟩ := h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact False.elim (he he')
      · exact ⟨t,ht,he'⟩))

/-- Each low-to-high graph edge occurs in its prescribed label-pair layer. -/
def edgeWitness (g : Ports side D) (i j : Fin m) (a b : Fin D)
    (hi : side i = false) (he : g.port i a = some (j,b)) :
    EdgeAt i j g.schedule :=
  locateEdge i j g.schedule ⟨g.stage a b,g.stage_mem_schedule a b,
    g.partner_selected a b i j (g.selected_low a b i j hi he)⟩

/-- Boolean adjacency of the represented graph, forgetting parallel ports. -/
def adjacent (g : Ports side D) (i j : Fin m) : Bool :=
  (List.ofFn (fun a : Fin D => a)).any (fun a =>
    (List.ofFn (fun b : Fin D => b)).any (fun b =>
      g.port i a == some (j,b)))

theorem adjacent_iff (g : Ports side D) (i j : Fin m) :
    g.adjacent i j = true ↔ ∃ a b, g.port i a = some (j,b) := by
  simp [adjacent,List.any_eq_true,List.mem_ofFn]

theorem adjacent_symm (g : Ports side D) (i j : Fin m)
    (h : g.adjacent i j = true) : g.adjacent j i = true := by
  obtain ⟨a,b,he⟩ := (g.adjacent_iff i j).mp h
  exact (g.adjacent_iff j i).mpr ⟨b,a,g.reciprocal i a j b he⟩

theorem adjacent_crosses (g : Ports side D) (i j : Fin m)
    (h : g.adjacent i j = true) : side j = !(side i) := by
  obtain ⟨a,b,he⟩ := (g.adjacent_iff i j).mp h
  exact g.crosses i a j b he

/-- Coverage formulated directly for the Boolean graph relation. -/
def cover (g : Ports side D) (i j : Fin m)
    (h : g.adjacent i j = true) (hi : side i = false) :
    EdgeAt i j g.schedule :=
  locateEdge i j g.schedule (by
    obtain ⟨a,b,he⟩ := (g.adjacent_iff i j).mp h
    exact ⟨g.stage a b,g.stage_mem_schedule a b,
      g.partner_selected a b i j (g.selected_low a b i j hi he)⟩)

def net (g : Ports side D) : Net m := network g.schedule

theorem net_depth (g : Ports side D) : g.net.depth = D*D := by
  rw [net,network_depth,g.schedule_length]

def edgeProof (g : Ports side D) (U : Wires m) (i j : Fin m) (a b : Fin D)
    (hi : side i = false) (he : g.port i a = some (j,b)) :
    Deriv [g.net.run U i] [g.net.run U j] := by
  have hj : side j = true := by simpa [hi] using g.crosses i a j b he
  exact (edgeOrder (g.edgeWitness i j a b hi he) U hi hj).reindex
    (by rw [net,network_run]) (by rw [net,network_run])

theorem edgeProof_nodes (g : Ports side D) (U : Wires m) (i j : Fin m) (a b : Fin D)
    (hi : side i = false) (he : g.port i a = some (j,b)) :
    (g.edgeProof U i j a b hi he).nodes ≤ 10*(D*D)+3 := by
  unfold edgeProof
  rw [Deriv.reindex_nodes]
  simpa only [g.schedule_length] using
    edgeOrder_nodes (g.edgeWitness i j a b hi he) U hi (by simpa [hi] using g.crosses i a j b he)

theorem edgeProof_symbols (g : Ports side D) (U : Wires m) (i j : Fin m) (a b : Fin D)
    (hi : side i = false) (he : g.port i a = some (j,b)) (M : Nat)
    (hU : ∀ k, (U k).size+1 ≤ M) :
    (g.edgeProof U i j a b hi he).symbols ≤
      40*(D*D+1)*(2^(D*D)*M+1) := by
  unfold edgeProof
  rw [Deriv.reindex_symbols]
  simpa only [g.schedule_length] using
    edgeOrder_symbols_from_input (g.edgeWitness i j a b hi he) U hi
      (by simpa [hi] using g.crosses i a j b he) M hU

/-- Concrete degree-one graph: the two wires are joined by one edge. -/
def twoWire : Ports (fun i : Fin 2 => i.val == 0) 1 where
  port i _ := some (i.rev,0)
  reciprocal := by
    intro i a j b h
    have hp := Option.some.inj h
    have hj : i.rev = j := congrArg Prod.fst hp
    subst j
    simp only [Fin.rev_rev]
    have ha : a = 0 := Fin.ext (by omega)
    rw [ha]
  crosses := by
    intro i a j b h
    have hj : i.rev = j := congrArg Prod.fst (Option.some.inj h)
    subst j
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0
      subst i
      rfl
    · have hi : i = 1 := Fin.ext (by have hlt := i.isLt; omega)
      subst i
      rfl

theorem twoWire_depth : twoWire.net.depth = 1 := by
  simpa using net_depth twoWire

theorem twoWire_low_to_high : twoWire.adjacent 1 0 = true := by decide

end Ports
end MlkPsim.Network.Bipartite
