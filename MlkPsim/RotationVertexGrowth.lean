import MlkPsim.RotationExpansionBounds
import MlkPsim.RotationLazyBoundary

/-! The edge-to-vertex growth step in the bipartite expander construction.
Every cut port reaches a new neighbor, and no vertex receives more than d
ports. All counts include multiplicity before passing to vertex sets. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

def neighborhood {n d : Nat} (g : RotationGraph n d) (S : Fin n → Bool)
    (v : Fin n) : Bool := (List.finRange d).any (fun a => S (g.neighbor v a))

theorem neighborhood_true_iff {n d : Nat} (g : RotationGraph n d)
    (S : Fin n → Bool) (v : Fin n) :
    neighborhood g S v=true ↔ ∃a, S (g.neighbor v a)=true := by
  simp [neighborhood,List.any_eq_true,List.finRange,List.mem_ofFn]

theorem neighborhood_adjacent_iff {n d : Nat} (g : RotationGraph n d)
    (S : Fin n → Bool) (v : Fin n) :
    neighborhood g S v=true ↔ ∃u, S u=true ∧ g.adjacent u v := by
  rw [neighborhood_true_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨g.neighbor v a,ha,g.adjacent_symm ⟨a,rfl⟩⟩
  · rintro ⟨u,hu,hadj⟩
    obtain ⟨a,ha⟩ := g.adjacent_symm hadj
    exact ⟨a,by rw [ha]; exact hu⟩

def Reflexive {n d : Nat} (g : RotationGraph n d) : Prop := ∀v, g.adjacent v v

theorem lazy_reflexive {n d : Nat} (g : RotationGraph n d) (hd : 0<d) :
    Reflexive g.lazyGraph := fun v => (g.lazy_adjacent_iff v v).mpr (Or.inr ⟨hd,rfl⟩)

theorem subset_neighborhood {n d : Nat} (g : RotationGraph n d) (hr : Reflexive g)
    (S : Fin n → Bool) (v : Fin n) (hv : S v=true) : neighborhood g S v=true :=
  (neighborhood_adjacent_iff g S v).mpr ⟨v,hv,hr v⟩

theorem neighborhood_mono {n d : Nat} (g : RotationGraph n d)
    (S T : Fin n → Bool) (h : ∀v, S v=true → T v=true) (v : Fin n)
    (hv : neighborhood g S v=true) : neighborhood g T v=true := by
  obtain ⟨a,ha⟩ := (neighborhood_true_iff g S v).mp hv
  exact (neighborhood_true_iff g T v).mpr ⟨a,h _ ha⟩

def newNeighbors {n d : Nat} (g : RotationGraph n d) (S : Fin n → Bool) : Fin n → Bool :=
  fun v => neighborhood g S v && !(S v)

theorem boundary_le_newNeighbors {n d : Nat} (g : RotationGraph n d)
    (S : Fin n → Bool) : boundary g S≤d*count (newNeighbors g S) := by
  rw [boundary_complement g S,←source_ports (d:=d) (newNeighbors g S)]
  apply sum_mono
  intro v
  apply sum_mono
  intro a
  have hn : S (g.neighbor v a)=true → neighborhood g S v=true :=
    fun h => (neighborhood_true_iff g S v).mpr ⟨a,h⟩
  change bit (!(S v) && !(!(S (g.neighbor v a))))≤bit (neighborhood g S v && !(S v))
  cases hs : S v <;> cases ht : S (g.neighbor v a) <;>
    cases hN : neighborhood g S v <;> simp_all [bit]

theorem neighborhood_partition {n d : Nat} (g : RotationGraph n d)
    (hr : Reflexive g) (S : Fin n → Bool) :
    count S+count (newNeighbors g S)=count (neighborhood g S) := by
  unfold count
  rw [←sum_add]
  apply sum_congr
  intro v
  have hn := subset_neighborhood g hr S v
  change bit (S v)+bit (neighborhood g S v && !(S v))=bit (neighborhood g S v)
  cases hs : S v <;> cases hN : neighborhood g S v <;> simp_all [bit]

theorem neighborhood_count_mono {n d : Nat} (g : RotationGraph n d)
    (hr : Reflexive g) (S : Fin n → Bool) : count S≤count (neighborhood g S) := by
  have h := neighborhood_partition g hr S
  omega

/-- Unified small-set growth / large-set complement shrinkage inequality. -/
theorem neighborhood_increment {n d a : Nat} (g : RotationGraph n d) (hd : 0<d)
    (hr : Reflexive g) (he : EdgeExpands g a) (S : Fin n → Bool) :
    min (count S) (n-count S)≤a*(count (neighborhood g S)-count S) := by
  have hcut := he.min_bound S
  have hnew := Nat.mul_le_mul_left a (boundary_le_newNeighbors g S)
  have h : d*min (count S) (n-count S)≤d*(a*count (newNeighbors g S)) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm] using Nat.le_trans hcut hnew
  have hm := Nat.le_of_mul_le_mul_left h hd
  have hp := neighborhood_partition g hr S
  have hc : count (newNeighbors g S)=count (neighborhood g S)-count S := by omega
  simpa only [hc] using hm

end MlkPsim.Expander.RotationGraph
