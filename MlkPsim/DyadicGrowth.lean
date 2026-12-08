import MlkPsim.NetworkCounting

/-! Closure bounds for scalar certificate budgets. All constants and exponents
are independent of the two vertex-width variables. -/
namespace MlkPsim.DyadicGrowth

def Linear (f : Nat → Nat → Nat) : Prop :=
  ∃ a b : Nat, ∀ i j, f i j ≤ a*(i+j)+b
def Bound (f : Nat → Nat → Nat) : Prop :=
  ∃ a b : Nat, ∀ i j, f i j ≤ 2^(a*(i+j)+b)

theorem linear_const (c : Nat) : Linear (fun _ _ => c) := by
  refine ⟨0,c,?_⟩; intro i j; simp
theorem linear_left : Linear (fun i _ => i) := by
  refine ⟨1,0,?_⟩; intro i j; simp
theorem linear_right : Linear (fun _ j => j) := by
  refine ⟨1,0,?_⟩; intro i j; simp
theorem linear_add {f g} (hf : Linear f) (hg : Linear g) : Linear (fun i j => f i j+g i j) := by
  obtain ⟨a,b,hf⟩ := hf; obtain ⟨c,d,hg⟩ := hg
  refine ⟨a+c,b+d,?_⟩; intro i j
  have h := Nat.add_le_add (hf i j) (hg i j)
  simpa only [Nat.add_mul,Nat.add_assoc,Nat.add_left_comm] using h
theorem linear_mul_left (c : Nat) {f} (hf : Linear f) : Linear (fun i j => c*f i j) := by
  obtain ⟨a,b,hf⟩ := hf
  refine ⟨c*a,c*b,?_⟩; intro i j
  simpa only [Nat.mul_add,Nat.mul_assoc] using Nat.mul_le_mul_left c (hf i j)
theorem linear_mul_right (c : Nat) {f} (hf : Linear f) : Linear (fun i j => f i j*c) := by
  simpa only [Nat.mul_comm] using linear_mul_left c hf
theorem linear_mono {f g} (h : ∀ i j, f i j≤g i j) (hg : Linear g) : Linear f := by
  obtain ⟨a,b,hg⟩ := hg
  exact ⟨a,b,fun i j => Nat.le_trans (h i j) (hg i j)⟩

theorem constant (c : Nat) : Bound (fun _ _ => c) := by
  refine ⟨0,c,?_⟩; intro i j
  simpa only [Nat.zero_mul,Nat.zero_add] using Nat.le_of_lt (Nat.lt_two_pow_self (n := c))
theorem of_linear {f} (hf : Linear f) : Bound f := by
  obtain ⟨a,b,hf⟩ := hf
  exact ⟨a,b,fun i j => Nat.le_trans (hf i j) (Nat.le_of_lt (Nat.lt_two_pow_self))⟩
theorem mono {f g} (h : ∀ i j, f i j≤g i j) (hg : Bound g) : Bound f := by
  obtain ⟨a,b,hg⟩ := hg
  exact ⟨a,b,fun i j => Nat.le_trans (h i j) (hg i j)⟩
theorem add {f g} (hf : Bound f) (hg : Bound g) : Bound (fun i j => f i j+g i j) := by
  obtain ⟨a,b,hf⟩ := hf; obtain ⟨c,d,hg⟩ := hg
  refine ⟨a+c,b+d+1,?_⟩; intro i j
  have he₁ : a*(i+j)+b≤(a+c)*(i+j)+(b+d) := by rw [Nat.add_mul]; omega
  have he₂ : c*(i+j)+d≤(a+c)*(i+j)+(b+d) := by rw [Nat.add_mul]; omega
  have h := Nat.add_le_add
    (Nat.le_trans (hf i j) (Nat.pow_le_pow_right (by decide : 0<2) he₁))
    (Nat.le_trans (hg i j) (Nat.pow_le_pow_right (by decide : 0<2) he₂))
  change f i j+g i j≤2^((a+c)*(i+j)+(b+d)+1)
  simpa only [Nat.pow_succ,Nat.mul_two] using h
theorem mul {f g} (hf : Bound f) (hg : Bound g) : Bound (fun i j => f i j*g i j) := by
  obtain ⟨a,b,hf⟩ := hf; obtain ⟨c,d,hg⟩ := hg
  refine ⟨a+c,b+d,?_⟩; intro i j
  have h := Nat.mul_le_mul (hf i j) (hg i j)
  simpa only [←Nat.pow_add,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm] using h
theorem power {f} (hf : Bound f) (n : Nat) : Bound (fun i j => (f i j)^n) := by
  obtain ⟨a,b,hf⟩ := hf
  refine ⟨a*n,b*n,?_⟩; intro i j
  have h := Nat.pow_le_pow_left (hf i j) n
  rw [←Nat.pow_mul,Nat.add_mul] at h
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
theorem constant_power (c : Nat) {f} (hf : Linear f) : Bound (fun i j => c^(f i j)) := by
  obtain ⟨a,b,hf⟩ := hf
  refine ⟨c*a,c*b,?_⟩; intro i j
  calc
    c^(f i j) ≤ (2^c)^(f i j) := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) _
    _ ≤ (2^c)^(a*(i+j)+b) := Nat.pow_le_pow_right (Nat.two_pow_pos _) (hf i j)
    _ = 2^((c*a)*(i+j)+c*b) := by rw [←Nat.pow_mul,Nat.mul_add,Nat.mul_assoc]

theorem sum {n : Nat} (f : Fin n → Nat → Nat → Nat)
    (h : ∀ t, Bound (f t)) : Bound (fun i j => Network.Counting.sum (fun t => f t i j)) := by
  induction n with
  | zero => exact constant 0
  | succ n ih => exact add (h 0) (ih (fun t => f t.succ) (fun t => h t.succ))

theorem polynomial {f} (hf : Bound f) : ∃ C d : Nat, 1≤C ∧ ∀ i j, f i j≤C*(2^(i+j))^d := by
  obtain ⟨a,b,hf⟩ := hf
  refine ⟨2^b,a,Nat.two_pow_pos _,?_⟩; intro i j
  have he : 2^(a*(i+j)+b)=2^b*(2^(i+j))^a := by
    rw [Nat.pow_add,←Nat.pow_mul,Nat.mul_comm (i+j) a,Nat.mul_comm]
  simpa only [he] using hf i j

end MlkPsim.DyadicGrowth
