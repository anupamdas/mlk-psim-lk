import MlkPsim.RotationWalkCounts
import MlkPsim.FiniteEnergy

/-! Exact squared-energy dissipation for lazy walks. All quantities are
unnormalised natural numbers and every edge occurrence is counted by its
actual port, including multiplicities. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

def squareSum {n : Nat} (f : Fin n → Nat) : Nat := sum (fun v => (f v)^2)

def energy {n d : Nat} (g : RotationGraph n d) (f : Fin n → Nat) : Nat :=
  portSum (fun p => (f p.1-f (g.neighbor p.1 p.2))^2+
    (f (g.neighbor p.1 p.2)-f p.1)^2)

def variance {n : Nat} (f : Fin n → Nat) : Nat := n*squareSum f-(sum f)^2

theorem variance_add_mass {n : Nat} (f : Fin n → Nat) :
    variance f+(sum f)^2=n*squareSum f := by
  exact Nat.sub_add_cancel (FiniteEnergy.sum_square_le f)

theorem squareSum_eq_dot {n : Nat} (f : Fin n → Nat) : squareSum f=dot f f := by
  simp only [squareSum,dot,Nat.pow_two]

theorem energy_add_dot {n d : Nat} (g : RotationGraph n d) (f : Fin n → Nat) :
    g.energy f+2*dot f (g.step f)=2*d*squareSum f := by
  have h := portSum_congr (fun p : Fin n × Fin d =>
    FiniteEnergy.distance_squares (f p.1) (f (g.neighbor p.1 p.2)))
  have ht := g.step_mass (fun v => (f v)^2)
  simp only [portSum,sum_add,sum_mul_left,sum_mul_right,sum_const,Nat.mul_assoc] at h
  change (sum (fun v => sum (fun a => (f v-f (g.neighbor v a))^2)))+
    (sum (fun v => sum (fun a => (f (g.neighbor v a)-f v)^2)))+
    2*dot f (g.step f)=d*squareSum f+sum (g.step (fun v => (f v)^2)) at h
  rw [ht] at h
  unfold energy
  simp only [portSum,sum_add]
  change _=2*d*squareSum f
  change _=d*squareSum f+d*squareSum f at h
  rw [Nat.mul_assoc]
  omega

/-- Jensen's squared-sum inequality, with the degree denominator cleared. -/
theorem squareSum_step_le {n d : Nat} (g : RotationGraph n d) (f : Fin n → Nat) :
    squareSum (g.step f)≤d^2*squareSum f := by
  have h := sum_mono (fun v => FiniteEnergy.sum_square_le (fun a => f (g.neighbor v a)))
  change squareSum (g.step f)≤sum (fun v => d*g.step (fun w => (f w)^2) v) at h
  rw [sum_mul_left,g.step_mass] at h
  simpa only [squareSum,Nat.pow_two,Nat.mul_assoc] using h

/-- Cleared-denominator form of the lazy-walk dissipation inequality. -/
theorem lazy_squareSum_dissipation {n d : Nat} (g : RotationGraph n d)
    (f : Fin n → Nat) :
    squareSum (g.lazyGraph.step f)+d*g.energy f≤(2*d)^2*squareSum f := by
  have he := congrArg (fun x => d*x) (g.energy_add_dot f)
  have hs := g.squareSum_step_le f
  have hl : squareSum (g.lazyGraph.step f)=
      squareSum (g.step f)+2*d*dot f (g.step f)+d^2*squareSum f := by
    simp only [squareSum,step_lazy,FiniteEnergy.sum_add_square,Nat.mul_pow,
      sum_mul_left,dot,sum_mul_right]
    have hd : (sum (fun i => g.step f i*(d*f i)))=
        d*sum (fun i => f i*g.step f i) := by
      calc
        _=sum (fun i => d*(f i*g.step f i)) := sum_congr (fun _ => by ac_rfl)
        _=_ := sum_mul_left _ _
    rw [hd]
    ac_rfl
  rw [hl]
  simp only [Nat.pow_two,Nat.mul_assoc] at he hs ⊢
  have he' : d*g.energy f+2*d*dot f (g.step f)=2*(d*(d*squareSum f)) := by
    simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using he
  have rhs : 2*(d*(2*(d*squareSum f)))=4*(d*(d*squareSum f)) := by
    ac_rfl
  rw [rhs]
  simp only [Nat.mul_assoc] at he'
  omega

/-- The same dissipation statement for centered squared mass. -/
theorem lazy_variance_dissipation {n d : Nat} (g : RotationGraph n d)
    (f : Fin n → Nat) :
    variance (g.lazyGraph.step f)+n*d*g.energy f≤(2*d)^2*variance f := by
  have hs := Nat.mul_le_mul_left n (g.lazy_squareSum_dissipation f)
  have hv := variance_add_mass (g.lazyGraph.step f)
  have hf := variance_add_mass f
  have hm := g.lazyGraph.step_mass f
  rw [hm,Nat.mul_pow] at hv
  have hnf : n*((2*d)^2*squareSum f)=(2*d)^2*(n*squareSum f) := by ac_rfl
  rw [Nat.mul_add,hnf,←hf,Nat.mul_add] at hs
  have hne : n*(d*g.energy f)=n*d*g.energy f := by ac_rfl
  rw [hne] at hs
  omega

theorem variance_bit {n : Nat} (S : Fin n → Bool) :
    variance (fun v => bit (S v))=count S*(n-count S) := by
  have h : squareSum (fun v => bit (S v))=count S := by
    apply sum_congr
    intro v
    change bit (S v)^2=bit (S v)
    cases S v <;> decide
  unfold variance
  rw [h]
  change n*count S-(count S)^2=count S*(n-count S)
  rw [Nat.pow_two,Nat.mul_comm n (count S),Nat.mul_sub_left_distrib]

/-- An exact even-length cut formula expressed as centered squared mass. -/
theorem boundary_power_even_variance {n d : Nat} (g : RotationGraph n d)
    (t : Nat) (S : Fin n → Bool) :
    n*boundary (g.power (2*t)) S+variance (g.iterateStep t (fun v => bit (S v)))=
      d^(2*t)*count S*(n-count S) := by
  let f := fun v => bit (S v)
  have hb := congrArg (fun z => n*z) (g.boundary_power_even t S)
  rw [←squareSum_eq_dot] at hb
  have hv := variance_add_mass (g.iterateStep t f)
  have hm := g.iterateStep_mass t f
  rw [hm] at hv
  have hp : (d^t*count S)^2=d^(2*t)*(count S)^2 := by
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm t 2]
  change variance (g.iterateStep t f)+(d^t*count S)^2=
    n*squareSum (g.iterateStep t f) at hv
  rw [hp] at hv
  dsimp only at hb
  rw [Nat.mul_add] at hb
  change n*boundary (g.power (2*t)) S+n*squareSum (g.iterateStep t f)=
    n*(d^(2*t)*count S) at hb
  have hc : d^(2*t)*count S*(n-count S)+d^(2*t)*(count S)^2=
      n*(d^(2*t)*count S) := by
    rw [Nat.pow_two]
    calc
      _=d^(2*t)*count S*((n-count S)+count S) := by
        rw [Nat.mul_add]
        ac_rfl
      _=_ := by rw [Nat.sub_add_cancel (count_le S)]; ac_rfl
  change n*boundary (g.power (2*t)) S+variance (g.iterateStep t f)=_
  omega

/-- Any quantitative Poincare bound supplies lazy-walk variance contraction. -/
theorem lazy_variance_contraction_of_bound {n d : Nat} (g : RotationGraph n d)
    (f : Fin n → Nat) (C : Nat) (hC : 1≤C)
    (h : d*variance f≤C*n*g.energy f) :
    (4*C)*variance (g.lazyGraph.step f)≤
      (4*C-1)*(2*d)^2*variance f := by
  have he := Nat.mul_le_mul_left C (g.lazy_variance_dissipation f)
  have hp := Nat.mul_le_mul_left d h
  have hp' : d^2*variance f≤C*(n*d*g.energy f) := by
    simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hp
  rw [Nat.mul_add] at he
  have hh : C*variance (g.lazyGraph.step f)+d^2*variance f≤C*((2*d)^2*variance f) := by
    omega
  have hh4 := Nat.mul_le_mul_left 4 hh
  have heq : 4*(d^2*variance f)=(2*d)^2*variance f := by
    simp only [Nat.mul_pow,show (2:Nat)^2=4 from rfl]
    ac_rfl
  rw [Nat.mul_add,heq] at hh4
  have hleft : 4*(C*variance (g.lazyGraph.step f))=(4*C)*variance (g.lazyGraph.step f) := by ac_rfl
  rw [hleft] at hh4
  have hright : 4*(C*((2*d)^2*variance f))=
      (4*C-1)*(2*d)^2*variance f+(2*d)^2*variance f := by
    have hx : 4*C=(4*C-1)+1 := by omega
    calc
      _=(4*C)*((2*d)^2*variance f) := by ac_rfl
      _=((4*C-1)+1)*((2*d)^2*variance f) :=
        congrArg (fun z => z*((2*d)^2*variance f)) hx
      _=_ := by rw [Nat.add_mul,Nat.one_mul]; ac_rfl
  rw [hright] at hh4
  omega

end MlkPsim.Expander.RotationGraph
