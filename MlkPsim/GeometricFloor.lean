import MlkPsim.PatersonStrangerBudget

namespace MlkPsim.Network.GeometricFloor

def sum (q n D m : Nat) := Counting.sum (fun i : Fin q => n/(D*m^i.val))

theorem sum_step (q n D m : Nat) : sum (q+1) n D m=n/D+sum q n (D*m) m := by
  change n/(D*m^0)+Counting.sum (fun i : Fin q => n/(D*m^i.succ.val))=n/D+sum q n (D*m) m
  simp only [Nat.pow_zero,Nat.mul_one]
  apply congrArg (fun x => n/D+x)
  apply Counting.sum_congr
  intro i
  change n/(D*m^(i.val+1))=n/((D*m)*m^i.val)
  rw [Nat.pow_succ]
  congr 1
  ac_rfl

theorem scaled (m : Nat) (hm : 2≤m) (q n D : Nat) (hD : 0<D) :
    (m-1)*D*sum q n D m≤m*n := by
  induction q generalizing D with
  | zero => simp only [sum,Counting.sum,Nat.mul_zero,Nat.zero_le]
  | succ q ih =>
    rw [sum_step,Nat.mul_add]
    have hTail := ih (D*m) (Nat.mul_pos hD (by omega))
    have he : (m-1)*(D*m)*sum q n (D*m) m=m*((m-1)*D*sum q n (D*m) m) := by ac_rfl
    rw [he] at hTail
    have ht : (m-1)*D*sum q n (D*m) m≤n := Nat.le_of_mul_le_mul_left hTail (by omega)
    have hh := Nat.mul_le_mul_left (m-1) (Nat.div_mul_le_self n D)
    have heh : (m-1)*D*(n/D)=(m-1)*((n/D)*D) := by ac_rfl
    rw [heh]
    have hn : (m-1)*n+n=m*n := by
      calc
        (m-1)*n+n=((m-1)+1)*n := by rw [Nat.add_mul,Nat.one_mul]
        _=m*n := congrArg (fun x => x*n) (by omega)
    exact Nat.le_trans (Nat.add_le_add hh ht) (Nat.le_of_eq hn)

theorem bound (m : Nat) (hm : 2≤m) (q n D : Nat) (hD : 0<D) :
    sum q n D m≤(m*n)/((m-1)*D) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hD)).mpr
  rw [Nat.mul_comm]
  exact scaled m hm q n D hD

theorem sum_mono {q : Nat} (f g : Fin q → Nat) (h : ∀i,f i≤g i) : Counting.sum f≤Counting.sum g := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih => exact Nat.add_le_add (h 0) (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem weighted_div_le (a b n D : Nat) (hD : 0<D) : (a*b)*(n/(D*b))≤(a*n)/D := by
  apply (Nat.le_div_iff_mul_le hD).mpr
  have h := Nat.mul_le_mul_left a (Nat.div_mul_le_self n (D*b))
  have he : (a*b)*(n/(D*b))*D=a*((n/(D*b))*(D*b)) := by ac_rfl
  rw [he]
  exact h
end MlkPsim.Network.GeometricFloor
