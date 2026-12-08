import MlkPsim.NeighborMomentBounds
import MlkPsim.SparseTruthTable

/-! Explicit finite endpoint support for one lazy-walk update. -/
namespace MlkPsim.LK.WalkEndpointSupport
open CarrySave WordArithmetic BalancedCarrySave PermutationCounting Expander

def endpoints {n : Nat} (q t : Nat) (g : RotationGraph n (2^q)) (v : Fin n) : List Nat :=
  List.ofFn (fun k : Fin (2^(q*t)) => ((g.power t).neighbor v (Fin.cast (Nat.pow_mul 2 q t) k)).val)
@[simp] theorem endpoints_length {n : Nat} (q t : Nat) (g : RotationGraph n (2^q)) (v : Fin n) :
    (endpoints q t g v).length=2^(q*t) := List.length_ofFn

def vertex {n : Nat} (s : Nat) (g : RotationGraph n (2^s)) (v : Fin n) (j : Fin (2^s+1)) : Fin n :=
  if j.val=0 then v else g.neighbor v ⟨(j.val-1)%2^s,Nat.mod_lt _ (Nat.two_pow_pos s)⟩
def roster (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) : List Nat :=
  endpoints (s+1) (t+1) (LazyDyadicGraph.graph r s g) v ++
  (List.ofFn (fun j : Fin (2^s+1) => endpoints (s+1) t (LazyDyadicGraph.graph r s g) (vertex s g v j))).flatten

def count (s t : Nat) := 2^((s+1)*(t+1))+(2^s+1)*2^((s+1)*t)
private theorem flat_length (n L : Nat) (f : Fin n → List Nat) (hf : ∀i, (f i).length=L) :
    (List.ofFn f).flatten.length=n*L := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.length_append,hf,ih (fun i => f i.succ) (fun i => hf i.succ),Nat.add_mul,Nat.one_mul]
    omega
theorem roster_length (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) :
    (roster r s t g v).length=count s t := by
  rw [roster,List.length_append,endpoints_length,flat_length _ _ _ (fun _ => endpoints_length _ _ _ _)]
  rfl
theorem count_mono (s t T : Nat) (ht : t≤T) : count s t≤count s T :=
  Nat.add_le_add (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ht)))
theorem next_mem (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) (i : Nat)
    (h : i∈endpoints (s+1) (t+1) (LazyDyadicGraph.graph r s g) v) : i∈roster r s t g v := List.mem_append_left _ h
theorem current_mem (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) (j : Fin (2^s+1)) (i : Nat)
    (h : i∈endpoints (s+1) t (LazyDyadicGraph.graph r s g) (vertex s g v j)) : i∈roster r s t g v :=
  List.mem_append_right _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩)

theorem padded_atoms {n : Nat} (P : Nat → Prop) (q T t : Nat) (g : RotationGraph n (2^q)) (v : Fin n)
    (hp : ∀i, i∈endpoints q t g v → P i) :
    Atoms P (WalkLabelWords.padded q T t g (fun u => .atom u.val) v) := by
  have hc : PairAtoms P (WalkLabelWords.counts q t g (fun u => .atom u.val) v) := by
    apply build_atoms
    intro i hi
    rw [extend_below _ i hi]
    exact hp _ (List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩)
  exact pad_allAtoms P _ _ (ripple_atoms P _ _ _ .bot hc.1 hc.2 trivial)

theorem input_atoms (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (v : Fin (2^r)) :
    Atoms (fun i => i∈roster r s t g v)
      (GraphLazyDissipation.input s (WalkLabelWords.commonWidth (s+1) T) g
        (WalkMomentCertificates.labels r s T t g (fun u => .atom u.val)) v) := by
  apply SummaryPackingSyntax.pack_atoms
  intro j hj
  have H := padded_atoms _ (s+1) T t (LazyDyadicGraph.graph r s g) (vertex s g v ⟨j,hj⟩)
    (current_mem r s t g v ⟨j,hj⟩)
  by_cases hz : j=0 <;> simpa only [vertex,GraphLazyDissipation.tuple,WalkMomentCertificates.labels,hz,↓reduceIte] using H

theorem labels_subst (σ : Nat → Formula) (r s T t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    (fun v => (WalkMomentCertificates.labels r s T t g S v).map (Formula.subst σ))=
      WalkMomentCertificates.labels r s T t g (fun v => (S v).subst σ) := by
  funext v
  simp only [WalkMomentCertificates.labels,WalkLabelWords.padded,pad_subst,WalkLabelWords.word_subst]
end MlkPsim.LK.WalkEndpointSupport
