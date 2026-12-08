import MlkPsim.RotationBoundary

/-! Denominator-cleared failure bounds for finite seed counting. No probability
space, random permutation estimate, or existence premise is hidden in these
arithmetic lemmas. The moment and Markov bounds are explicit inputs. -/
namespace MlkPsim.Expander.SeedFailureBounds
open Network.Counting RotationGraph

/-- A loose integer estimate sufficient for sixteen-generator blocks. -/
theorem three_power_block (u : Nat) : 3^(16*u)≤2^(27*u) := by
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide : (3:Nat)^16≤2^27) u

/-- Combine an aggregate exponential-moment estimate and its finite Markov
bound. The factor 2^(t*s) is obtained without division or square roots. -/
theorem block_bad_count (t s W M B : Nat)
    (hm : 2^(16*t*s)*W≤3^(16*t*s)*M)
    (hb : 2^(12*t*s)*B≤W) : 2^(t*s)*B≤M := by
  have h1 := Nat.mul_le_mul_left (2^(16*t*s)) hb
  have h2 := Nat.le_trans h1 hm
  have h3 := Nat.mul_le_mul_right M (three_power_block (t*s))
  have hexp : 16*t*s+12*t*s=28*(t*s) := by simp only [Nat.mul_assoc]; omega
  have hleft : 2^(16*t*s)*(2^(12*t*s)*B)=2^(28*(t*s))*B := by
    rw [←Nat.mul_assoc,←Nat.pow_add,hexp]
  rw [hleft] at h2
  have h4 : 2^(28*(t*s))*B≤2^(27*(t*s))*M := by
    exact Nat.le_trans h2 (by simpa only [Nat.mul_assoc] using h3)
  have hexp2 : 28*(t*s)=27*(t*s)+t*s := by omega
  rw [hexp2,Nat.pow_add,Nat.mul_assoc] at h4
  exact Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos (by decide))

/-- At power-of-two vertex size, the generator budget supplies one geometric
factor and one factor for counting the sets of a fixed cardinality. -/
theorem bad_count (r t s W M B : Nat) (ht : r+1≤t)
    (hm : 2^(16*t*s)*W≤3^(16*t*s)*M)
    (hb : 2^(12*t*s)*B≤W) : (2*(2^r))^s*B≤M := by
  have h := block_bad_count t s W M B hm hb
  have he : (2*(2^r))^s=2^((r+1)*s) := by
    rw [Nat.pow_mul,Nat.pow_succ]
    simp only [Nat.mul_comm]
  rw [he]
  apply Nat.le_trans (Nat.mul_le_mul_right B ?_) h
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right s ht)

/-- The aggregate moment estimate follows from independent product sampling;
this form takes the resulting exact product weight W^k as its Markov input. -/
theorem bad_count_of_single_moment (r t s W M B : Nat) (ht : r+1≤t)
    (hm : 2^s*W≤3^s*M)
    (hb : 2^(12*t*s)*B≤W^(16*t)) :
    (2*(2^r))^s*B≤M^(16*t) := by
  have hpow := Nat.pow_le_pow_left hm (16*t)
  have hmoment : 2^(16*t*s)*W^(16*t)≤3^(16*t*s)*M^(16*t) := by
    simpa only [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm s (16*t)] using hpow
  exact bad_count r t s _ _ B ht hmoment hb

/-- A finite geometric union estimate, written without rational numbers or
truncated subtraction. The empty index set is included. -/
theorem geometric_count_sum {l : Nat} (M : Nat) (f : Fin l → Nat)
    (h : ∀i, 2^(i.val+1)*f i≤M) :
    2^l*sum f+M≤2^l*M := by
  induction l with
  | zero => simp [sum]
  | succ l ih =>
      have ht : ∀i : Fin l, 2^(i.val+1)*(2*f i.succ)≤M := by
        intro i
        have hi := h i.succ
        simpa only [Fin.val_succ,Nat.pow_succ,Nat.mul_assoc] using hi
      have hi := ih (fun i => 2*f i.succ) ht
      have h0 := Nat.mul_le_mul_left (2^l) (h 0)
      simp only [Fin.val_zero,Nat.zero_add,Nat.pow_one] at h0
      simp only [sum_mul_left] at hi
      simp only [sum,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc] at hi h0 ⊢
      simp only [Nat.two_mul,Nat.mul_add] at hi h0 ⊢
      omega

theorem geometric_count_sum_lt {l : Nat} (M : Nat) (hM : 0<M)
    (f : Fin l → Nat) (h : ∀i, 2^(i.val+1)*f i≤M) : sum f<M := by
  have hg := geometric_count_sum M f h
  by_cases hh : sum f<M
  · exact hh
  · have hm := Nat.mul_le_mul_left (2^l) (show M≤sum f from by omega)
    omega

/-- Sum the failures over at most n^s sets of cardinality s. -/
theorem sized_family_bound {m : Nat} (n s M : Nat) (hn : 0<n)
    (f : Fin m → Nat) (hm : m≤n^s)
    (hf : ∀i, (2*n)^s*f i≤M) : 2^s*sum f≤M := by
  have h := sum_mono hf
  rw [sum_mul_left,sum_const] at h
  have hcard := Nat.mul_le_mul_right M hm
  have hall := Nat.le_trans h hcard
  rw [Nat.mul_pow] at hall
  have he : (2^s*n^s)*sum f=n^s*(2^s*sum f) := by ac_rfl
  rw [he] at hall
  exact Nat.le_of_mul_le_mul_left hall (Nat.pow_pos hn)

end MlkPsim.Expander.SeedFailureBounds
