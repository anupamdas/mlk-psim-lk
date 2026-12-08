import MlkPsim.RotationLazyBoundary

/-! Finite seed candidates built from permutations and their inverses.
The cut identities below reduce the seed-existence problem to a precise
finite permutation counting problem. They do not assert that a successful
family exists. All rotations and inverse labels are explicitly constructed. -/
namespace MlkPsim.Expander.RotationGraph
open Network Network.Counting

def permutationRotate {n k : Nat} (P : Fin k → Perm n)
    (p : Fin n × Fin (2*k)) : Fin n × Fin (2*k) :=
  if h : p.2.val<k then
    ((P ⟨p.2.val,h⟩).toFun p.1,lazyLoop ⟨p.2.val,h⟩)
  else
    let i : Fin k := ⟨p.2.val-k,by have := p.2.isLt; omega⟩
    ((P i).invFun p.1,lazyOriginal i)

@[simp] theorem permutationRotate_original {n k : Nat} (P : Fin k → Perm n)
    (v : Fin n) (i : Fin k) :
    permutationRotate P (v,lazyOriginal i)=((P i).toFun v,lazyLoop i) := by
  simp only [permutationRotate,lazyOriginal,i.isLt,↓reduceDIte]

@[simp] theorem permutationRotate_inverse {n k : Nat} (P : Fin k → Perm n)
    (v : Fin n) (i : Fin k) :
    permutationRotate P (v,lazyLoop i)=((P i).invFun v,lazyOriginal i) := by
  simp only [permutationRotate,lazyLoop,show ¬k+i.val<k by omega,↓reduceDIte,
    Nat.add_sub_cancel_left]

def permutationGraph {n k : Nat} (P : Fin k → Perm n) : RotationGraph n (2*k) where
  rotate := permutationRotate P
  involutive p := by
    rcases p with ⟨v,a⟩
    rcases lazyPort_cases a with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [permutationRotate_original,permutationRotate_inverse,Perm.left_inv]
    · simp only [permutationRotate_inverse,permutationRotate_original,Perm.right_inv]

@[simp] theorem permutationGraph_neighbor_original {n k : Nat} (P : Fin k → Perm n)
    (v : Fin n) (i : Fin k) :
    (permutationGraph P).neighbor v (lazyOriginal i)=(P i).toFun v := by
  exact congrArg Prod.fst (permutationRotate_original P v i)

@[simp] theorem permutationGraph_neighbor_inverse {n k : Nat} (P : Fin k → Perm n)
    (v : Fin n) (i : Fin k) :
    (permutationGraph P).neighbor v (lazyLoop i)=(P i).invFun v := by
  exact congrArg Prod.fst (permutationRotate_inverse P v i)

def permutationEscape {n : Nat} (p : Perm n) (S : Fin n → Bool) : Nat :=
  sum (fun v => bit (S v && !(S (p.toFun v))))

def permutationPreserved {n : Nat} (p : Perm n) (S : Fin n → Bool) : Nat :=
  sum (fun v => bit (S v && S (p.toFun v)))

theorem permutationEscape_add_preserved {n : Nat} (p : Perm n) (S : Fin n → Bool) :
    permutationEscape p S+permutationPreserved p S=count S := by
  rw [permutationEscape,permutationPreserved,←sum_add]
  apply sum_congr
  intro v
  cases S v <;> cases S (p.toFun v) <;> decide

theorem permutation_escape_inverse {n : Nat} (p : Perm n) (S : Fin n → Bool) :
    sum (fun v => bit (S v && !(S (p.invFun v))))=permutationEscape p S := by
  have hi : sum (fun v => bit (S v && S (p.invFun v)))=permutationPreserved p S := by
    have h := sum_perm p.toFun p.invFun p.left_inv p.right_inv
      (fun v => bit (S v && S (p.invFun v)))
    simpa only [p.left_inv,Bool.and_comm,permutationPreserved] using h.symm
  have hsum : sum (fun v => bit (S v && !(S (p.invFun v))))+
      sum (fun v => bit (S v && S (p.invFun v)))=count S := by
    rw [←sum_add]
    apply sum_congr
    intro v
    cases S v <;> cases S (p.invFun v) <;> decide
  rw [hi] at hsum
  have h := permutationEscape_add_preserved p S
  omega

/-- Each permutation contributes the same number of escaping arcs in both
directions, including its fixed points and any repeated generators. -/
theorem permutationGraph_boundary {n k : Nat} (P : Fin k → Perm n)
    (S : Fin n → Bool) :
    boundary (permutationGraph P) S=2*sum (fun i => permutationEscape (P i) S) := by
  unfold boundary portSum
  simp only [sum_lazyPorts,permutationGraph_neighbor_original,
    permutationGraph_neighbor_inverse]
  rw [sum_add,sum_swap,sum_swap (fun v i => bit (S v && !(S ((P i).invFun v))))]
  simp only [permutation_escape_inverse,permutationEscape]
  omega

theorem permutation_total_partition {n k : Nat} (P : Fin k → Perm n)
    (S : Fin n → Bool) :
    sum (fun i => permutationEscape (P i) S)+
      sum (fun i => permutationPreserved (P i) S)=k*count S := by
  rw [←sum_add]
  simp only [permutationEscape_add_preserved,sum_const]

/-- Exact reduction of undirected expansion to the directed generator cuts.
The right side is the finite counting obligation for a seed family. -/
theorem permutationGraph_expands_iff {n k a : Nat} (P : Fin k → Perm n) :
    EdgeExpands (permutationGraph P) a ↔
      ∀ S : Fin n → Bool, 2*count S≤n →
        k*count S≤a*sum (fun i => permutationEscape (P i) S) := by
  constructor
  · intro h S hs
    have he := h S hs
    rw [permutationGraph_boundary] at he
    have h1 : (2*k)*count S=2*(k*count S) := Nat.mul_assoc _ _ _
    have h2 : a*(2*sum (fun i => permutationEscape (P i) S))=
        2*(a*sum (fun i => permutationEscape (P i) S)) := by ac_rfl
    rw [h1,h2] at he
    omega
  · intro h S hs
    rw [permutationGraph_boundary]
    have he := Nat.mul_le_mul_left 2 (h S hs)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm] using he

/-- Equivalent overlap criterion, convenient for counting bad families.
It is exact, with no division or rounding convention. -/
theorem permutationGraph_expands_iff_overlap {n k a : Nat}
    (P : Fin k → Perm n) :
    EdgeExpands (permutationGraph P) a ↔
      ∀ S : Fin n → Bool, 2*count S≤n →
        a*sum (fun i => permutationPreserved (P i) S)+k*count S≤a*(k*count S) := by
  rw [permutationGraph_expands_iff]
  constructor
  · intro h S hs
    have hp := congrArg (fun z => a*z) (permutation_total_partition P S)
    simp only [Nat.mul_add] at hp
    have he := h S hs
    omega
  · intro h S hs
    have hp := congrArg (fun z => a*z) (permutation_total_partition P S)
    simp only [Nat.mul_add] at hp
    have he := h S hs
    omega

end MlkPsim.Expander.RotationGraph
