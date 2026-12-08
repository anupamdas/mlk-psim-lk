import MlkPsim.RotationOperations

/-! Arbitrary powers of an involutive rotation graph. The port code is an
exact base-degree encoding of a fixed-length list, including the empty walk. -/
namespace MlkPsim.Expander.RotationGraph
open Network
variable {n d : Nat}

def encodePorts : (xs : List (Fin d)) → Fin (d^xs.length)
  | [] => ⟨0,by simp⟩
  | a::as => (Grid.pair (encodePorts as) a).cast (Nat.pow_succ d as.length).symm

private theorem pos_of_power_port (t : Nat) (k : Fin (d^(t+1))) : 0<d := by
  cases d with
  | zero => exact Fin.elim0 (k.cast (by simp))
  | succ d => omega

def decodePorts : (t : Nat) → Fin (d^t) → List (Fin d)
  | 0, _ => []
  | t+1, k =>
      let hd := pos_of_power_port t k
      let p := k.cast (Nat.pow_succ d t)
      Grid.col hd p :: decodePorts t (Grid.row hd p)

@[simp] theorem decodePorts_length (t : Nat) (k : Fin (d^t)) :
    (decodePorts t k).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [decodePorts,List.length_cons,ih]

@[simp] theorem decodePorts_encode (xs : List (Fin d)) :
    decodePorts xs.length (encodePorts xs)=xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.length_cons,encodePorts,decodePorts,Fin.cast_trans,
        Fin.cast_refl, id_eq,Grid.col_pair,Grid.row_pair,ih]

theorem encodePorts_decode_val (t : Nat) (k : Fin (d^t)) :
    (encodePorts (decodePorts t k)).val=k.val := by
  induction t with
  | zero =>
      have hk := k.isLt
      simp only [Nat.pow_zero] at hk
      change 0=k.val
      omega
  | succ t ih =>
      simp only [decodePorts,encodePorts,Fin.coe_cast,Grid.pair]
      rw [ih]
      exact (congrArg Fin.val (Grid.pair_row_col (pos_of_power_port t k)
        (k.cast (Nat.pow_succ d t))))

def encodePortsAt (t : Nat) (xs : List (Fin d)) (h : xs.length=t) : Fin (d^t) :=
  (encodePorts xs).cast (congrArg (fun j => d^j) h)

@[simp] theorem decodePorts_encodeAt (t : Nat) (xs : List (Fin d)) (h : xs.length=t) :
    decodePorts t (encodePortsAt t xs h)=xs := by
  subst t
  simp only [encodePortsAt,Fin.cast_refl, id_eq,decodePorts_encode]

@[simp] theorem encodePortsAt_decode (t : Nat) (k : Fin (d^t)) :
    encodePortsAt t (decodePorts t k) (decodePorts_length t k)=k := by
  apply Fin.ext
  exact encodePorts_decode_val t k

/-- Follow the listed outgoing ports and return the incoming ports in reverse
order, so the result can be traversed backwards without an extra reversal. -/
def walkRotate (g : RotationGraph n d) : Fin n → List (Fin d) → Fin n × List (Fin d)
  | v, [] => (v,[])
  | v, a::as =>
      let q := g.rotate (v,a)
      let z := walkRotate g q.1 as
      (z.1,z.2++[q.2])

@[simp] theorem walkRotate_length (g : RotationGraph n d) (v : Fin n)
    (xs : List (Fin d)) : (g.walkRotate v xs).2.length=xs.length := by
  induction xs generalizing v with
  | nil => rfl
  | cons a as ih => simp only [walkRotate,List.length_append,List.length_cons,
      List.length_nil,ih,Nat.zero_add]

theorem walkRotate_append (g : RotationGraph n d) (v : Fin n)
    (xs ys : List (Fin d)) :
    g.walkRotate v (xs++ys)=
      let p := g.walkRotate v xs
      let q := g.walkRotate p.1 ys
      (q.1,q.2++p.2) := by
  induction xs generalizing v with
  | nil => simp only [List.nil_append,walkRotate,List.append_nil,Prod.eta]
  | cons a as ih => simp only [List.cons_append,walkRotate,ih,List.append_assoc]

theorem walkRotate_involutive (g : RotationGraph n d) (v : Fin n)
    (xs : List (Fin d)) :
    g.walkRotate (g.walkRotate v xs).1 (g.walkRotate v xs).2=(v,xs) := by
  induction xs generalizing v with
  | nil => rfl
  | cons a as ih =>
      simp only [walkRotate,walkRotate_append,ih,Prod.eta,g.involutive,
        List.nil_append,List.singleton_append]

def powerRotate (g : RotationGraph n d) (t : Nat) (p : Fin n × Fin (d^t)) :
    Fin n × Fin (d^t) :=
  let q := g.walkRotate p.1 (decodePorts t p.2)
  (q.1,encodePortsAt t q.2 (by rw [walkRotate_length,decodePorts_length]))

theorem powerRotate_involutive (g : RotationGraph n d) (t : Nat)
    (p : Fin n × Fin (d^t)) : g.powerRotate t (g.powerRotate t p)=p := by
  rcases p with ⟨v,k⟩
  simp only [powerRotate,decodePorts_encodeAt,walkRotate_involutive,encodePortsAt_decode]

def power (g : RotationGraph n d) (t : Nat) : RotationGraph n (d^t) where
  rotate := g.powerRotate t
  involutive := g.powerRotate_involutive t

theorem power_neighbor (g : RotationGraph n d) (t : Nat) (v : Fin n) (a : Fin (d^t)) :
    (g.power t).neighbor v a=(g.walkRotate v (decodePorts t a)).1 := rfl

theorem power_neighbor_encode (g : RotationGraph n d) (t : Nat) (v : Fin n)
    (xs : List (Fin d)) (h : xs.length=t) :
    (g.power t).neighbor v (encodePortsAt t xs h)=(g.walkRotate v xs).1 := by
  rw [power_neighbor,decodePorts_encodeAt]

/-- A walk predicate stated solely with original graph adjacency. -/
def Walk (g : RotationGraph n d) : Nat → Fin n → Fin n → Prop
  | 0, v, w => v=w
  | t+1, v, w => ∃ u, g.adjacent v u ∧ g.Walk t u w

theorem walk_iff_ports (g : RotationGraph n d) (t : Nat) (v w : Fin n) :
    g.Walk t v w ↔ ∃ xs : List (Fin d), xs.length=t ∧ (g.walkRotate v xs).1=w := by
  induction t generalizing v with
  | zero =>
      constructor
      · intro h; exact ⟨[],rfl,h⟩
      · rintro ⟨xs,hxs,h⟩
        have he : xs=[] := List.length_eq_zero_iff.mp hxs
        simpa only [he,walkRotate] using h
  | succ t ih =>
      constructor
      · rintro ⟨u,⟨a,ha⟩,hu⟩
        obtain ⟨xs,hxs,hw⟩ := (ih u).mp hu
        refine ⟨a::xs,by simp [hxs],?_⟩
        simpa only [walkRotate,show (g.rotate (v,a)).1=u from ha] using hw
      · rintro ⟨xs,hxs,hw⟩
        cases xs with
        | nil => simp at hxs
        | cons a as =>
            refine ⟨g.neighbor v a,⟨a,rfl⟩,(ih _).mpr ⟨as,by simpa using hxs,?_⟩⟩
            exact hw

theorem power_adjacent_iff (g : RotationGraph n d) (t : Nat) (v w : Fin n) :
    (g.power t).adjacent v w ↔ g.Walk t v w := by
  rw [walk_iff_ports]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨decodePorts t a,decodePorts_length t a,ha⟩
  · rintro ⟨xs,hxs,h⟩
    exact ⟨encodePortsAt t xs hxs,by simpa only [power_neighbor_encode] using h⟩

@[simp] theorem power_zero_neighbor (g : RotationGraph n d) (v : Fin n)
    (a : Fin (d^0)) : (g.power 0).neighbor v a=v := rfl

theorem power_zero_adjacent_iff (g : RotationGraph n d) (v w : Fin n) :
    (g.power 0).adjacent v w ↔ v=w := power_adjacent_iff g 0 v w

theorem power_one_adjacent_iff (g : RotationGraph n d) (v w : Fin n) :
    (g.power 1).adjacent v w ↔ g.adjacent v w := by
  rw [power_adjacent_iff]
  simp only [Walk,exists_eq_right]

theorem walk_add_iff (g : RotationGraph n d) (s t : Nat) (v w : Fin n) :
    g.Walk (s+t) v w ↔ ∃ u, g.Walk s v u ∧ g.Walk t u w := by
  induction s generalizing v with
  | zero =>
      simp only [Nat.zero_add]
      constructor
      · intro h; exact ⟨v,rfl,h⟩
      · rintro ⟨u,hvu,hu⟩; cases hvu; exact hu
  | succ s ih =>
      simp only [Nat.succ_add,Walk]
      constructor
      · rintro ⟨a,hva,haw⟩
        obtain ⟨u,hau,huw⟩ := (ih a).mp haw
        exact ⟨u,⟨a,hva,hau⟩,huw⟩
      · rintro ⟨u,⟨a,hva,hau⟩,huw⟩
        exact ⟨a,hva,(ih a).mpr ⟨u,hau,huw⟩⟩

theorem power_add_adjacent_iff (g : RotationGraph n d) (s t : Nat) (v w : Fin n) :
    (g.power (s+t)).adjacent v w ↔
      ∃ u, (g.power s).adjacent v u ∧ (g.power t).adjacent u w := by
  simp only [power_adjacent_iff,walk_add_iff]

theorem power_two_adjacent_iff (g : RotationGraph n d) (v w : Fin n) :
    (g.power 2).adjacent v w ↔ g.square.adjacent v w := by
  rw [show (2:Nat)=1+1 from rfl,power_add_adjacent_iff,g.square_adjacent_iff]
  simp only [power_one_adjacent_iff]

end MlkPsim.Expander.RotationGraph
