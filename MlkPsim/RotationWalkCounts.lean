import MlkPsim.RotationPower
import MlkPsim.RotationLazyBoundary

/-! Unnormalised random-walk counts on actual rotation graphs.  All values
are natural numbers; normalization by the degree is kept out of the kernel
identities, so repeated walks are represented without division or rounding. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting
open Network

/-- Sum the value at every endpoint of a one-step walk, counting ports. -/
def step {n d : Nat} (g : RotationGraph n d) (f : Fin n → Nat) (v : Fin n) : Nat :=
  sum (fun a => f (g.neighbor v a))

/-- The exact scalar product of two nonnegative integer arrays. -/
def dot {n : Nat} (f h : Fin n → Nat) : Nat := sum (fun v => f v*h v)

theorem dot_comm {n : Nat} (f h : Fin n → Nat) : dot f h=dot h f := by
  exact sum_congr (fun _ => Nat.mul_comm _ _)

theorem step_congr {n d : Nat} (g : RotationGraph n d) {f h : Fin n → Nat}
    (hf : ∀v, f v=h v) (v : Fin n) : g.step f v=g.step h v :=
  sum_congr (fun _ => hf _)

theorem step_mono {n d : Nat} (g : RotationGraph n d) {f h : Fin n → Nat}
    (hf : ∀v, f v≤h v) (v : Fin n) : g.step f v≤g.step h v :=
  sum_mono (fun _ => hf _)

theorem step_zero {n d : Nat} (g : RotationGraph n d) (v : Fin n) :
    g.step (fun _ => 0) v=0 := sum_zero

theorem step_const {n d : Nat} (g : RotationGraph n d) (c : Nat) (v : Fin n) :
    g.step (fun _ => c) v=d*c := sum_const c

theorem step_add {n d : Nat} (g : RotationGraph n d) (f h : Fin n → Nat) (v : Fin n) :
    g.step (fun w => f w+h w) v=g.step f v+g.step h v := sum_add _ _

theorem step_mul {n d : Nat} (g : RotationGraph n d) (c : Nat) (f : Fin n → Nat)
    (v : Fin n) : g.step (fun w => c*f w) v=c*g.step f v := sum_mul_left _ _

/-- Rotation involution is exactly the stationarity of counting measure. -/
theorem step_mass {n d : Nat} (g : RotationGraph n d) (f : Fin n → Nat) :
    sum (g.step f)=d*sum f := by
  have h := portSum_perm g.rotate g.rotate g.involutive g.involutive
    (fun p => f p.1)
  change sum (g.step f)=portSum (fun p : Fin n × Fin d => f p.1) at h
  rw [h]
  simp only [portSum,sum_const,sum_mul_left]

/-- Exact self-adjointness, including loops and parallel edges. -/
theorem step_dot {n d : Nat} (g : RotationGraph n d) (f h : Fin n → Nat) :
    dot f (g.step h)=dot (g.step f) h := by
  have hp := portSum_perm g.rotate g.rotate g.involutive g.involutive
    (fun p => f p.1*h (g.neighbor p.1 p.2))
  have he : portSum (fun p : Fin n × Fin d => f (g.neighbor p.1 p.2)*h p.1)=
      portSum (fun p : Fin n × Fin d => f p.1*h (g.neighbor p.1 p.2)) := by
    simpa only [neighbor,Prod.eta,g.involutive] using hp
  unfold dot step
  simpa only [portSum,sum_mul_left,sum_mul_right] using he.symm

/-- The added self-loops contribute exactly d times the original array. -/
theorem step_lazy {n d : Nat} (g : RotationGraph n d) (f : Fin n → Nat) (v : Fin n) :
    g.lazyGraph.step f v=g.step f v+d*f v := by
  unfold step
  rw [sum_lazyPorts]
  simp only [lazy_neighbor_original,lazy_neighbor_loop,sum_const]

theorem sum_cast {m n : Nat} (h : m=n) (f : Fin n → Nat) :
    sum (fun i : Fin m => f (i.cast h))=sum f := by
  subst n
  rfl

/-- The last port-code digit is the first step of a walk. -/
theorem power_succ_neighbor {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (v : Fin n) (k : Fin (d^t)) (a : Fin d) :
    (g.power (t+1)).neighbor v ((Grid.pair k a).cast (Nat.pow_succ d t).symm)=
      (g.power t).neighbor (g.neighbor v a) k := by
  simp only [neighbor,power,powerRotate,decodePorts,Fin.cast_trans,Fin.cast_refl,id_eq,
    Grid.col_pair,Grid.row_pair,walkRotate]

/-- Exact decomposition of all length-(t+1) walks, with multiplicities. -/
theorem step_power_succ {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (f : Fin n → Nat) (v : Fin n) :
    (g.power (t+1)).step f v=g.step ((g.power t).step f) v := by
  by_cases hd : 0<d
  · unfold step
    rw [←sum_cast (Nat.pow_succ d t).symm]
    rw [sum_grid hd]
    simp only [power_succ_neighbor]
    exact sum_swap _
  · have hz : d=0 := by omega
    subst d
    simp only [Nat.zero_pow (Nat.zero_lt_succ t),step,sum]

/-- Iterated integer transition, with zero steps giving the original array. -/
def iterateStep {n d : Nat} (g : RotationGraph n d) : Nat → (Fin n → Nat) → Fin n → Nat
  | 0, f => f
  | t+1, f => g.step (g.iterateStep t f)

theorem step_power {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (f : Fin n → Nat) (v : Fin n) :
    (g.power t).step f v=g.iterateStep t f v := by
  induction t generalizing v with
  | zero => simp only [step,iterateStep,power_zero_neighbor,sum_const,Nat.pow_zero,Nat.one_mul]
  | succ t ih =>
      rw [step_power_succ]
      exact step_congr g ih v

theorem iterateStep_mass {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (f : Fin n → Nat) : sum (g.iterateStep t f)=d^t*sum f := by
  have h := step_mass (g.power t) f
  have he : (g.power t).step f=g.iterateStep t f := funext (step_power g t f)
  rw [he] at h
  exact h

/-- The internal walks and the outgoing cut partition every selected port. -/
theorem boundary_add_internal {n d : Nat} (g : RotationGraph n d) (S : Fin n → Bool) :
    boundary g S+dot (fun v => bit (S v)) (g.step (fun v => bit (S v)))=d*count S := by
  have hp (p : Fin n × Fin d) :
      bit (S p.1 && !(S (g.neighbor p.1 p.2)))+
      bit (S p.1)*bit (S (g.neighbor p.1 p.2))=bit (S p.1) := by
    cases S p.1 <;> cases S (g.neighbor p.1 p.2) <;> decide
  have h := portSum_congr hp
  simp only [portSum,sum_add,sum_const,sum_mul_left] at h
  exact h

/-- Split a walk at any specified time without changing endpoint counts. -/
theorem iterateStep_add {n d : Nat} (g : RotationGraph n d) (s t : Nat)
    (f : Fin n → Nat) (v : Fin n) :
    g.iterateStep (s+t) f v=g.iterateStep s (g.iterateStep t f) v := by
  induction s generalizing v with
  | zero => simp only [Nat.zero_add,iterateStep]
  | succ s ih =>
      simp only [Nat.succ_add,iterateStep]
      exact step_congr g ih v

theorem iterateStep_step {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (f : Fin n → Nat) (v : Fin n) :
    g.iterateStep t (g.step f) v=g.step (g.iterateStep t f) v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
      change g.step (g.iterateStep t (g.step f)) v=
        g.step (g.step (g.iterateStep t f)) v
      exact step_congr g ih v

theorem iterateStep_dot {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (f h : Fin n → Nat) : dot f (g.iterateStep t h)=dot (g.iterateStep t f) h := by
  induction t generalizing f h with
  | zero => rfl
  | succ t ih =>
      change dot f (g.step (g.iterateStep t h))=dot (g.step (g.iterateStep t f)) h
      rw [step_dot,ih]
      have he : g.iterateStep t (g.step f)=g.step (g.iterateStep t f) :=
        funext (iterateStep_step g t f)
      rw [he]

theorem iterateStep_congr {n d : Nat} (g : RotationGraph n d) (t : Nat)
    {f h : Fin n → Nat} (hf : ∀v, f v=h v) (v : Fin n) :
    g.iterateStep t f v=g.iterateStep t h v := by
  rw [←step_power,←step_power]
  exact step_congr (g.power t) hf v

theorem iterateStep_mono {n d : Nat} (g : RotationGraph n d) (t : Nat)
    {f h : Fin n → Nat} (hf : ∀v, f v≤h v) (v : Fin n) :
    g.iterateStep t f v≤g.iterateStep t h v := by
  rw [←step_power,←step_power]
  exact step_mono (g.power t) hf v

theorem iterateStep_const {n d : Nat} (g : RotationGraph n d) (t c : Nat) (v : Fin n) :
    g.iterateStep t (fun _ => c) v=d^t*c := by
  rw [←step_power,step_const]

theorem iterateStep_mul {n d : Nat} (g : RotationGraph n d) (t c : Nat)
    (f : Fin n → Nat) (v : Fin n) :
    g.iterateStep t (fun w => c*f w) v=c*g.iterateStep t f v := by
  rw [←step_power,←step_power,step_mul]

theorem iterateStep_add_values {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (f h : Fin n → Nat) (v : Fin n) :
    g.iterateStep t (fun w => f w+h w) v=g.iterateStep t f v+g.iterateStep t h v := by
  rw [←step_power,←step_power,←step_power,step_add]

/-- Boolean starting data give exact integer walk counts between zero and
 the total number of port sequences. -/
theorem iterateStep_bit_le {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (S : Fin n → Bool) (v : Fin n) :
    g.iterateStep t (fun w => bit (S w)) v≤d^t := by
  have h : ∀w, bit (S w)≤1 := by intro w; cases S w <;> decide
  have hm := iterateStep_mono g t h v
  simpa only [iterateStep_const,Nat.mul_one] using hm

/-- For even time the internal-walk count is exactly the square of the
half-time walk-count vector.  This is the division-free mixing-to-cut bridge. -/
theorem boundary_power_even {n d : Nat} (g : RotationGraph n d) (t : Nat)
    (S : Fin n → Bool) :
    boundary (g.power (2*t)) S+
      dot (g.iterateStep t (fun v => bit (S v))) (g.iterateStep t (fun v => bit (S v)))=
      d^(2*t)*count S := by
  have h := boundary_add_internal (g.power (2*t)) S
  have he : (g.power (2*t)).step (fun v => bit (S v))=
      g.iterateStep t (g.iterateStep t (fun v => bit (S v))) := by
    funext v
    rw [step_power,show 2*t=t+t by omega,iterateStep_add]
  rw [he,iterateStep_dot] at h
  exact h

end MlkPsim.Expander.RotationGraph
