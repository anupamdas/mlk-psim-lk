import MlkPsim.RotationBoundary

/-! Integer-only squared-sum estimates for finite graph energy arguments.
All sums use the project's executable finite counter, and no real analysis
or spectral theorem is involved. -/
namespace MlkPsim.Expander.FiniteEnergy
open Network.Counting RotationGraph

theorem young (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm z x]
    simp only [Nat.mul_assoc]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm z y]
    simp only [Nat.mul_assoc, Nat.mul_comm z y]
    omega

theorem add_sq_le (x y : Nat) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  have h := young x y
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul] at h ⊢
  rw [Nat.mul_comm y x]
  simp only [Nat.mul_assoc] at h ⊢
  omega

theorem square_sub_mul_add (x y : Nat) : (x-y)*(x+y)=x^2-y^2 := by
  rcases Nat.le_total x y with h | h
  · have hsq : x*x≤y*y := Nat.mul_le_mul h h
    simp only [Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.pow_two,
      Nat.sub_eq_zero_of_le hsq]
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left,Nat.pow_two,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm z y]
    omega

theorem distance_squares (x y : Nat) :
    (x-y)^2+(y-x)^2+2*x*y=x^2+y^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left,Nat.sub_add_eq,Nat.sub_self,Nat.zero_sub,
      Nat.pow_two,Nat.zero_mul,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm z x]
    simp only [Nat.mul_assoc]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left,Nat.sub_add_eq,Nat.sub_self,Nat.zero_sub,
      Nat.pow_two,Nat.zero_mul,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm z y]
    simp only [Nat.mul_assoc, Nat.mul_comm z y]
    omega

theorem sum_product {m n : Nat} (f : Fin m → Nat) (g : Fin n → Nat) :
    sum (fun i => sum (fun j => f i*g j))=sum f*sum g := by
  simp only [sum_mul_left,sum_mul_right]

theorem cauchy_schwarz {n : Nat} (f g : Fin n → Nat) :
    (sum (fun i => f i*g i))^2 ≤ sum (fun i => (f i)^2)*sum (fun i => (g i)^2) := by
  have hi (i j : Fin n) :
      2*(f i*g i)*(f j*g j) ≤ (f i)^2*(g j)^2+(f j)^2*(g i)^2 := by
    have h := young (f i*g j) (f j*g i)
    simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have hh := sum_mono (fun i => sum_mono (hi i))
  have hl : sum (fun i => sum (fun j => 2*(f i*g i)*(f j*g j)))=
      2*(sum (fun i => f i*g i))^2 := by
    simp only [sum_mul_left,sum_mul_right,Nat.pow_two]
    ac_rfl
  have hr : sum (fun i => sum (fun j => (f i)^2*(g j)^2+(f j)^2*(g i)^2))=
      2*(sum (fun i => (f i)^2)*sum (fun i => (g i)^2)) := by
    simp only [sum_add,sum_mul_left,sum_mul_right]
    omega
  rw [hl,hr] at hh
  omega

theorem sum_square_le {n : Nat} (f : Fin n → Nat) :
    (sum f)^2 ≤ n*sum (fun i => (f i)^2) := by
  have h := cauchy_schwarz f (fun _ => 1)
  simpa only [Nat.mul_one,Nat.one_pow,sum_const,Nat.mul_comm] using h

theorem sum_add_square {n : Nat} (f g : Fin n → Nat) :
    sum (fun i => (f i+g i)^2)=
      sum (fun i => (f i)^2)+2*sum (fun i => f i*g i)+sum (fun i => (g i)^2) := by
  have h (i : Fin n) : (f i+g i)^2=(f i)^2+2*(f i*g i)+(g i)^2 := by
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm (g i) (f i)]
    omega
  simp only [h,sum_add,sum_mul_left]

theorem portSum_cauchy_schwarz {n d : Nat} (f g : Fin n × Fin d → Nat) :
    (portSum (fun p => f p*g p))^2 ≤
      portSum (fun p => (f p)^2)*portSum (fun p => (g p)^2) := by
  have hi (p q : Fin n × Fin d) :
      2*(f p*g p)*(f q*g q) ≤ (f p)^2*(g q)^2+(f q)^2*(g p)^2 := by
    have h := young (f p*g q) (f q*g p)
    simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have hh := sum_mono (fun v => sum_mono (fun a =>
    sum_mono (fun w => sum_mono (fun b => hi (v,a) (w,b)))))
  have hl : portSum (fun p => portSum (fun q => 2*(f p*g p)*(f q*g q)))=
      2*(portSum (fun p => f p*g p))^2 := by
    simp only [portSum,sum_mul_left,sum_mul_right,Nat.pow_two]
    ac_rfl
  have hr : portSum (fun p => portSum (fun q => (f p)^2*(g q)^2+(f q)^2*(g p)^2))=
      2*(portSum (fun p => (f p)^2)*portSum (fun p => (g p)^2)) := by
    simp only [portSum,sum_add,sum_mul_left,sum_mul_right]
    omega
  change portSum (fun p => portSum (fun q => 2*(f p*g p)*(f q*g q)))≤
    portSum (fun p => portSum (fun q => (f p)^2*(g q)^2+(f q)^2*(g p)^2)) at hh
  rw [hl,hr] at hh
  omega

theorem sum_distance_squares {n : Nat} (f : Fin n → Nat) (m : Nat) :
    sum (fun i => (f i-m)^2+(m-f i)^2)+2*m*sum f=
      sum (fun i => (f i)^2)+n*m^2 := by
  have h := sum_congr (fun i => distance_squares (f i) m)
  simp only [sum_add,sum_mul_left,sum_mul_right,sum_const] at h ⊢
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

/-- The unnormalized variance is no larger than the squared distance from
any constant, with every denominator cleared. -/
theorem variance_shift {n : Nat} (f : Fin n → Nat) (m : Nat) :
    n*sum (fun i => (f i)^2) ≤
      (sum f)^2+n*sum (fun i => (f i-m)^2+(m-f i)^2) := by
  have h := congrArg (fun t => n*t) (sum_distance_squares f m)
  have hy := young (sum f) (n*m)
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h hy ⊢
  omega

theorem squares_le_add_square (x y : Nat) : x^2+y^2≤(x+y)^2 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  omega

/-- Cutting a scalar function above and below a level cannot increase its
total squared edge difference. Both orientations are represented by Nat
subtraction, so the statement needs no ordering hypothesis. -/
theorem truncation_energy_split (x y m : Nat) :
    ((x-m)-(y-m))^2+((y-m)-(x-m))^2+
      ((m-x)-(m-y))^2+((m-y)-(m-x))^2 ≤ (x-y)^2+(y-x)^2 := by
  rcases Nat.le_total x y with h | h
  · have hp := Nat.sub_le_sub_right h m
    have hn := Nat.sub_le_sub_left h m
    have hs : ((y-m)-(x-m))+((m-x)-(m-y))=y-x := by omega
    have hh := squares_le_add_square ((y-m)-(x-m)) ((m-x)-(m-y))
    rw [hs] at hh
    simpa only [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le hp,
      Nat.sub_eq_zero_of_le hn,Nat.zero_pow (by decide : 0<(2:Nat)),
      Nat.zero_add,Nat.add_zero] using hh
  · have hp := Nat.sub_le_sub_right h m
    have hn := Nat.sub_le_sub_left h m
    have hs : ((x-m)-(y-m))+((m-y)-(m-x))=x-y := by omega
    have hh := squares_le_add_square ((x-m)-(y-m)) ((m-y)-(m-x))
    rw [hs] at hh
    simpa only [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le hp,
      Nat.sub_eq_zero_of_le hn,Nat.zero_pow (by decide : 0<(2:Nat)),
      Nat.zero_add,Nat.add_zero] using hh

end MlkPsim.Expander.FiniteEnergy
