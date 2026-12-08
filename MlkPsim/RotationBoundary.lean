import MlkPsim.RotationGraph
import MlkPsim.NetworkCounting
import MlkPsim.ExpanderHalver

/-! Exact outgoing-port cut counts for regular undirected multigraphs.
Parallel edges are counted with multiplicity and loops contribute zero. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

theorem sum_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i≤g i) : sum f≤sum g :=
  Network.Bipartite.Halver.sum_mono h

theorem sum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sum (fun i => c*f i)=c*sum f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum,ih,Nat.mul_add]

theorem sum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sum (fun i => f i*c)=sum f*c := by
  simpa only [Nat.mul_comm] using sum_mul_left c f

theorem count_le {n : Nat} (S : Fin n → Bool) : count S≤n := by
  have h : ∀i, bit (S i)≤1 := by intro i; cases S i <;> decide
  have hs := sum_mono h
  simpa only [count,sum_const,Nat.mul_one] using hs

theorem count_complement {n : Nat} (S : Fin n → Bool) :
    count S+count (fun i => !(S i))=n :=
  Network.Bipartite.Halver.count_complement S

def portSum {n d : Nat} (f : Fin n × Fin d → Nat) : Nat :=
  sum (fun v => sum (fun a => f (v,a)))

theorem portSum_congr {n d : Nat} {f g : Fin n × Fin d → Nat}
    (h : ∀p, f p=g p) : portSum f=portSum g :=
  sum_congr (fun v => sum_congr (fun a => h (v,a)))

theorem portSum_single {n d : Nat} (p : Fin n × Fin d) (c : Nat) :
    portSum (fun q => if q=p then c else 0)=c := by
  rcases p with ⟨pv,pa⟩
  change portSum (fun q => if q=(pv,pa) then c else 0)=c
  unfold portSum
  calc
    sum (fun v => sum (fun a => if (v,a)=(pv,pa) then c else 0)) =
        sum (fun v => if v=pv then c else 0) := by
      apply sum_congr
      intro v
      by_cases hv : v=pv
      · subst v
        simpa only [Prod.mk.injEq,true_and,↓reduceIte] using sum_single pa c
      · simp only [Prod.mk.injEq,hv,false_and,↓reduceIte,sum_zero]
    _ = c := sum_single pv c

theorem sum_portSum {m n d : Nat} (f : Fin m → Fin n × Fin d → Nat) :
    sum (fun i => portSum (f i))=portSum (fun p => sum (fun i => f i p)) := by
  unfold portSum
  rw [sum_swap]
  apply sum_congr
  intro v
  exact sum_swap (fun i a => f i (v,a))

theorem portSum_swap {n d m e : Nat} (f : Fin n × Fin d → Fin m × Fin e → Nat) :
    portSum (fun p => portSum (f p))=portSum (fun q => portSum (fun p => f p q)) := by
  unfold portSum
  calc
    sum (fun v => sum (fun a => sum (fun w => sum (fun b => f (v,a) (w,b))))) =
        sum (fun v => sum (fun w => sum (fun b => sum (fun a => f (v,a) (w,b))))) := by
      apply sum_congr
      intro v
      exact sum_portSum (fun a q => f (v,a) q)
    _ = sum (fun w => sum (fun b => sum (fun v => sum (fun a => f (v,a) (w,b))))) :=
      sum_portSum (fun v q => sum (fun a => f (v,a) q))

theorem portSum_perm {n d : Nat} (p q : Fin n × Fin d → Fin n × Fin d)
    (hp : ∀x, q (p x)=x) (hq : ∀x, p (q x)=x) (f : Fin n × Fin d → Nat) :
    portSum (fun x => f (p x))=portSum f := by
  have he (x y : Fin n × Fin d) : p x=y ↔ x=q y := by
    constructor
    · intro h; rw [←hp x,h]
    · intro h; rw [h,hq]
  calc
    portSum (fun x => f (p x)) =
        portSum (fun x => portSum (fun y => if y=p x then f (p x) else 0)) :=
      portSum_congr (fun x => (portSum_single (p x) (f (p x))).symm)
    _ = portSum (fun x => portSum (fun y => if p x=y then f y else 0)) := by
      apply portSum_congr
      intro x
      apply portSum_congr
      intro y
      by_cases h : p x=y
      · simp [h]
      · simp [h,Ne.symm h]
    _ = portSum (fun y => portSum (fun x => if p x=y then f y else 0)) := portSum_swap _
    _ = portSum f := by
      apply portSum_congr
      intro y
      simpa only [he] using portSum_single (q y) (f y)

theorem sum_grid {n d : Nat} (hd : 0<d) (f : Fin (n*d) → Nat) :
    sum f=sum (fun v : Fin n => sum (fun a : Fin d => f (Network.Grid.pair v a))) := by
  have single (i : Fin (n*d)) :
      portSum (fun p : Fin n × Fin d => if Network.Grid.pair p.1 p.2=i then f i else 0)=f i := by
    have he (p : Fin n × Fin d) : Network.Grid.pair p.1 p.2=i ↔
        p=(Network.Grid.row hd i,Network.Grid.col hd i) := by
      constructor
      · intro h
        have h1 := congrArg (Network.Grid.row hd) h
        have h2 := congrArg (Network.Grid.col hd) h
        simp only [Network.Grid.row_pair,Network.Grid.col_pair] at h1 h2
        exact Prod.ext h1 h2
      · intro h
        rw [h,Network.Grid.pair_row_col]
    simpa only [he] using portSum_single (Network.Grid.row hd i,Network.Grid.col hd i) (f i)
  calc
    sum f = sum (fun i => portSum (fun p : Fin n × Fin d =>
        if Network.Grid.pair p.1 p.2=i then f i else 0)) :=
      sum_congr (fun i => (single i).symm)
    _ = portSum (fun p : Fin n × Fin d => sum (fun i =>
        if Network.Grid.pair p.1 p.2=i then f i else 0)) := sum_portSum _
    _ = _ := by
      change portSum _=portSum (fun p : Fin n × Fin d => f (Network.Grid.pair p.1 p.2))
      apply portSum_congr
      intro p
      calc
        sum (fun i => if Network.Grid.pair p.1 p.2=i then f i else 0)=
            sum (fun i => if i=Network.Grid.pair p.1 p.2 then f (Network.Grid.pair p.1 p.2) else 0) := by
          apply sum_congr
          intro i
          by_cases h : i=Network.Grid.pair p.1 p.2
          · simp [h]
          · simp [h,Ne.symm h]
        _=f (Network.Grid.pair p.1 p.2) := sum_single _ _

def boundary {n d : Nat} (g : RotationGraph n d) (S : Fin n → Bool) : Nat :=
  portSum (fun p => bit (S p.1 && !(S (g.neighbor p.1 p.2))))

/-- Reciprocal edge expansion, with denominators cleared. -/
def EdgeExpands {n d : Nat} (g : RotationGraph n d) (a : Nat) : Prop :=
  ∀ S : Fin n → Bool, 2*count S≤n → d*count S≤a*boundary g S

theorem bit_and (b c : Bool) : bit (b && c)=bit b*bit c := by
  cases b <;> cases c <;> decide

theorem source_ports {n d : Nat} (S : Fin n → Bool) :
    portSum (fun p : Fin n × Fin d => bit (S p.1))=d*count S := by
  simp only [portSum,sum_const,sum_mul_left,count]

/-- Port reversal bijects the two orientations of every cut edge. -/
theorem boundary_complement {n d : Nat} (g : RotationGraph n d) (S : Fin n → Bool) :
    boundary g S=boundary g (fun i => !(S i)) := by
  have h := portSum_perm g.rotate g.rotate g.involutive g.involutive
    (fun p => bit (!(S p.1) && !(!(S (g.neighbor p.1 p.2)))))
  simpa only [boundary,neighbor,Prod.eta,g.involutive,Bool.not_not,Bool.and_comm] using h

theorem boundary_le {n d : Nat} (g : RotationGraph n d) (S : Fin n → Bool) :
    boundary g S≤d*count S := by
  rw [←source_ports (d:=d) S]
  apply sum_mono
  intro v
  apply sum_mono
  intro a
  change bit (S v && !(S (g.neighbor v a)))≤bit (S v)
  cases S v <;> cases S (g.neighbor v a) <;> decide

theorem boundary_le_complement {n d : Nat} (g : RotationGraph n d) (S : Fin n → Bool) :
    boundary g S≤d*(n-count S) := by
  have hc := count_complement S
  have he : count (fun i => !(S i))=n-count S := by omega
  rw [boundary_complement g S]
  simpa only [he] using boundary_le g (fun i => !(S i))

theorem boundary_empty {n d : Nat} (g : RotationGraph n d) :
    boundary g (fun _ => false)=0 := by
  simp only [boundary,portSum,Bool.false_and,bit,Bool.false_eq_true,↓reduceIte,sum_zero]

theorem boundary_full {n d : Nat} (g : RotationGraph n d) :
    boundary g (fun _ => true)=0 := by
  simp only [boundary,portSum,Bool.not_true,Bool.and_false,bit,Bool.false_eq_true,↓reduceIte,sum_zero]

theorem EdgeExpands.mono {n d a b : Nat} {g : RotationGraph n d}
    (h : EdgeExpands g a) (hab : a≤b) : EdgeExpands g b := by
  intro S hS
  exact Nat.le_trans (h S hS) (Nat.mul_le_mul_right (boundary g S) hab)

/-- Complete multigraph with one loop at every vertex. Degree is n. -/
def complete (n : Nat) : RotationGraph n n where
  rotate p := (p.2,p.1)
  involutive p := by cases p; rfl

@[simp] theorem complete_neighbor (n : Nat) (v a : Fin n) :
    (complete n).neighbor v a=a := rfl

theorem complete_boundary (n : Nat) (S : Fin n → Bool) :
    boundary (complete n) S=count S*(n-count S) := by
  have hc := count_complement S
  have he : count (fun i => !(S i))=n-count S := by omega
  simp only [boundary,portSum,complete_neighbor,bit_and,sum_mul_left,sum_mul_right]
  change count S*count (fun i => !(S i))=_
  rw [he]

/-- A concrete finite seed, uniformly with reciprocal expansion two.
Its degree grows with its size; this is not a constant-degree expander family. -/
theorem complete_expands (n : Nat) : EdgeExpands (complete n) 2 := by
  intro S hS
  rw [complete_boundary]
  have h : n≤2*(n-count S) := by omega
  have hm := Nat.mul_le_mul_left (count S) h
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hm

end MlkPsim.Expander.RotationGraph
