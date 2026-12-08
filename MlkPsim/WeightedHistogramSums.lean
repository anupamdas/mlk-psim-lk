import MlkPsim.FiniteEnergy

/-! Arithmetic of arbitrary natural-valued histograms. No realization by
vertices or graph edges is assumed. -/
namespace MlkPsim.Expander.WeightedHistogram
open Network.Counting RotationGraph

def total {m : Nat} (h : Fin m → Nat) (f : Fin m → Nat) : Nat :=
  sum (fun i => h i*f i)

def edges {m : Nat} (e : Fin m → Fin m → Nat) (f : Fin m → Fin m → Nat) : Nat :=
  sum (fun i => sum (fun j => e i j*f i j))

theorem total_congr {m : Nat} (h : Fin m → Nat) {f g : Fin m → Nat}
    (H : ∀i, f i=g i) : total h f=total h g :=
  sum_congr (fun i => congrArg (fun z => h i*z) (H i))

theorem total_mono {m : Nat} (h : Fin m → Nat) {f g : Fin m → Nat}
    (H : ∀i, f i≤g i) : total h f≤total h g :=
  sum_mono (fun i => Nat.mul_le_mul_left _ (H i))

theorem total_add {m : Nat} (h f g : Fin m → Nat) :
    total h (fun i => f i+g i)=total h f+total h g := by
  simp only [total,Nat.mul_add,sum_add]

theorem total_mul {m : Nat} (h f : Fin m → Nat) (c : Nat) :
    total h (fun i => c*f i)=c*total h f := by
  simp only [total,Nat.mul_left_comm (h _) c,sum_mul_left]

theorem total_const {m : Nat} (h : Fin m → Nat) (c : Nat) :
    total h (fun _ => c)=sum h*c := sum_mul_right _ _

theorem edges_congr {m : Nat} (e : Fin m → Fin m → Nat)
    {f g : Fin m → Fin m → Nat} (H : ∀i j, f i j=g i j) : edges e f=edges e g :=
  sum_congr (fun i => sum_congr (fun j => congrArg (fun z => e i j*z) (H i j)))

theorem edges_mono {m : Nat} (e : Fin m → Fin m → Nat)
    {f g : Fin m → Fin m → Nat} (H : ∀i j, f i j≤g i j) : edges e f≤edges e g :=
  sum_mono (fun i => sum_mono (fun j => Nat.mul_le_mul_left _ (H i j)))

theorem edges_add {m : Nat} (e f g : Fin m → Fin m → Nat) :
    edges e (fun i j => f i j+g i j)=edges e f+edges e g := by
  simp only [edges,Nat.mul_add,sum_add]

theorem edges_mul {m : Nat} (e f : Fin m → Fin m → Nat) (c : Nat) :
    edges e (fun i j => c*f i j)=c*edges e f := by
  simp only [edges,Nat.mul_left_comm (e _ _) c,sum_mul_left]

theorem edges_swap {m : Nat} (e : Fin m → Fin m → Nat)
    (he : ∀i j, e i j=e j i) (f : Fin m → Fin m → Nat) :
    edges e (fun i j => f j i)=edges e f := by
  unfold edges
  rw [sum_swap]
  exact sum_congr (fun i => sum_congr (fun j => by rw [he j i]))

theorem weighted_cauchy {m : Nat} (h f g : Fin m → Nat) :
    (total h (fun i => f i*g i))^2≤
      total h (fun i => (f i)^2)*total h (fun i => (g i)^2) := by
  have hi (i j : Fin m) := Nat.mul_le_mul_left (h i*h j)
    (FiniteEnergy.young (f i*g j) (f j*g i))
  have hi' (i j : Fin m) :
      2*(h i*(f i*g i))*(h j*(f j*g j))≤
        (h i*(f i)^2)*(h j*(g j)^2)+(h j*(f j)^2)*(h i*(g i)^2) := by
    simpa only [Nat.mul_add,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hi i j
  have hh := sum_mono (fun i => sum_mono (hi' i))
  have hl : sum (fun i => sum (fun j => 2*(h i*(f i*g i))*(h j*(f j*g j))))=
      2*(total h (fun i => f i*g i))^2 := by
    simp only [total,sum_mul_left,sum_mul_right,Nat.pow_two]
    ac_rfl
  have hr : sum (fun i => sum (fun j =>
      (h i*(f i)^2)*(h j*(g j)^2)+(h j*(f j)^2)*(h i*(g i)^2)))=
      2*(total h (fun i => (f i)^2)*total h (fun i => (g i)^2)) := by
    simp only [total,sum_add,sum_mul_left,sum_mul_right]
    omega
  rw [hl,hr] at hh
  omega

theorem edge_cauchy {m : Nat} (e f g : Fin m → Fin m → Nat) :
    (edges e (fun i j => f i j*g i j))^2≤
      edges e (fun i j => (f i j)^2)*edges e (fun i j => (g i j)^2) := by
  have hi (i j k l : Fin m) := Nat.mul_le_mul_left (e i j*e k l)
    (FiniteEnergy.young (f i j*g k l) (f k l*g i j))
  have hi' (i j k l : Fin m) :
      2*(e i j*(f i j*g i j))*(e k l*(f k l*g k l))≤
        (e i j*(f i j)^2)*(e k l*(g k l)^2)+
          (e k l*(f k l)^2)*(e i j*(g i j)^2) := by
    simpa only [Nat.mul_add,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hi i j k l
  have hh := sum_mono (fun i => sum_mono (fun j => sum_mono (fun k => sum_mono (hi' i j k))))
  have hl : sum (fun i => sum (fun j => sum (fun k => sum (fun l =>
      2*(e i j*(f i j*g i j))*(e k l*(f k l*g k l))))))=
      2*(edges e (fun i j => f i j*g i j))^2 := by
    simp only [edges,sum_mul_left,sum_mul_right,Nat.pow_two]
    ac_rfl
  have hr : sum (fun i => sum (fun j => sum (fun k => sum (fun l =>
      (e i j*(f i j)^2)*(e k l*(g k l)^2)+(e k l*(f k l)^2)*(e i j*(g i j)^2)))))=
      2*(edges e (fun i j => (f i j)^2)*edges e (fun i j => (g i j)^2)) := by
    simp only [edges,sum_add,sum_mul_left,sum_mul_right]
    omega
  rw [hl,hr] at hh
  omega

theorem variance_shift {m : Nat} (h f : Fin m → Nat) (c : Nat) :
    sum h*total h (fun i => (f i)^2)≤
      (total h f)^2+sum h*total h (fun i => (f i-c)^2+(c-f i)^2) := by
  have hd := total_congr h (fun i => FiniteEnergy.distance_squares (f i) c)
  have hd' : total h (fun i => (f i-c)^2+(c-f i)^2)+2*c*total h f=
      total h (fun i => (f i)^2)+sum h*c^2 := by
    have ht : total h (fun i => 2*f i*c)=2*c*total h f := by
      calc
        _=total h (fun i => (2*c)*f i) := total_congr h (fun _ => by ac_rfl)
        _=_ := total_mul h f (2*c)
    simpa only [total_add,total_const,ht] using hd
  have hs := congrArg (fun z => sum h*z) hd'
  have hy := FiniteEnergy.young (total h f) (sum h*c)
  simp only [Nat.pow_two,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hs hy ⊢
  omega

end MlkPsim.Expander.WeightedHistogram
