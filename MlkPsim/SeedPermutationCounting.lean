import MlkPsim.ExpanderSeedPermutations
import MlkPsim.FinitePermutationSwaps
import MlkPsim.FiniteAverages
import MlkPsim.SeedFallingFactorial

/-! A finite insertion distribution on actual permutations. No random or
uniform-distribution primitive is used: every sum is over an explicit list. -/
namespace MlkPsim.Expander.SeedPermutationCounting
open Network Network.Counting Network.FinitePermutationSwaps RotationGraph
open SeedFallingFactorial

def lift {n : Nat} (p : Perm n) : Perm (n+1) where
  toFun := Fin.cases 0 (fun i => (p.toFun i).succ)
  invFun := Fin.cases 0 (fun i => (p.invFun i).succ)
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Fin.cases_succ,p.left_inv]
  right_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Fin.cases_succ,p.right_inv]

def insert {n : Nat} (j : Fin (n+1)) (p : Perm n) : Perm (n+1) where
  toFun := fun v => swapIndex 0 j ((lift p).toFun v)
  invFun := fun v => (lift p).invFun (swapIndex 0 j v)
  left_inv v := by simp only [swapIndex_involutive,(lift p).left_inv]
  right_inv v := by simp only [(lift p).right_inv,swapIndex_involutive]

@[simp] theorem insert_zero {n : Nat} (j : Fin (n+1)) (p : Perm n) :
    (insert j p).toFun 0=j := by simp [insert,lift]

@[simp] theorem insert_succ {n : Nat} (j : Fin (n+1)) (p : Perm n) (v : Fin n) :
    (insert j p).toFun v.succ=swapIndex 0 j (p.toFun v).succ := by
  simp only [insert,lift,Fin.cases_succ]

def permutations : (n : Nat) → List (Perm n)
  | 0 => [identity 0]
  | n+1 => (List.finRange (n+1)).flatMap (fun j => (permutations n).map (insert j))

def submask : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0,_,_ => true
  | n+1,T,S => (!T 0 || S 0) && submask (fun i : Fin n => T i.succ) (fun i => S i.succ)

theorem submask_iff {n : Nat} (T S : Fin n → Bool) :
    submask T S=true ↔ ∀v, T v=true → S v=true := by
  induction n with
  | zero => simp [submask]; exact fun v => Fin.elim0 v
  | succ n ih =>
      rw [submask,Bool.and_eq_true,ih]
      constructor
      · rintro ⟨h0,ht⟩ v
        refine Fin.cases ?_ (fun i => ?_) v
        · intro hv; simpa [hv] using h0
        · exact ht i
      · intro h
        constructor
        · cases he : T 0
          · simp
          · simp [h 0 he]
        · intro v hv; exact h v.succ hv

def allImages {n : Nat} (T S : Fin n → Bool) (p : Perm n) : Bool :=
  submask T (fun v => S (p.toFun v))

def allowedCount {n : Nat} (T S : Fin n → Bool) : Nat :=
  FiniteAverages.total (permutations n) (fun p => bit (allImages T S p))

def deleteImage {n : Nat} (S : Fin (n+1) → Bool) (j : Fin (n+1)) : Fin n → Bool :=
  fun v => S (swapIndex 0 j v.succ)

theorem deleteImage_count {n : Nat} (S : Fin (n+1) → Bool) (j : Fin (n+1)) :
    bit (S j)+count (deleteImage S j)=count S := by
  have h := sum_perm (swapIndex 0 j) (swapIndex 0 j)
    (swapIndex_involutive 0 j) (swapIndex_involutive 0 j) (fun v => bit (S v))
  simpa only [count,sum,swapIndex_left,deleteImage] using h

theorem allImages_insert {n : Nat} (T S : Fin (n+1) → Bool) (j : Fin (n+1))
    (p : Perm n) :
    allImages T S (insert j p)=((!T 0 || S j) &&
      allImages (fun v => T v.succ) (deleteImage S j) p) := by
  simp only [allImages,submask,insert_zero,insert_succ,deleteImage]

theorem total_finRange {n : Nat} (f : Fin n → Nat) :
    FiniteAverages.total (List.finRange n) f=sum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.finRange_succ]
      simp only [FiniteAverages.total,FiniteAverages.total_map,sum]
      rw [ih]

theorem allowedCount_succ {n : Nat} (T S : Fin (n+1) → Bool) :
    allowedCount T S=sum (fun j => bit (!T 0 || S j)*
      allowedCount (fun v => T v.succ) (deleteImage S j)) := by
  simp only [allowedCount,permutations,FiniteAverages.total_flatMap,
    FiniteAverages.total_map,allImages_insert,bit_and,
    FiniteAverages.total_mul_left,total_finRange]

theorem permutations_length (n : Nat) : (permutations n).length=factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h : FiniteAverages.total (permutations (n+1)) (fun _ => 1)=
          (n+1)*(permutations n).length := by
        rw [permutations,FiniteAverages.total_flatMap]
        simp only [FiniteAverages.total_map,
          FiniteAverages.total_const,Nat.mul_one,List.length_map,List.length_finRange,
          total_finRange,sum_const]
      simpa only [FiniteAverages.total_const,Nat.mul_one,ih,factorial] using h

theorem permutations_length_pos (n : Nat) : 0<(permutations n).length := by
  rw [permutations_length]
  exact factorial_pos n

theorem sum_bool_select {n : Nat} (S : Fin n → Bool) (A B : Nat) :
    sum (fun v => if S v then A else B)=count S*A+(n-count S)*B := by
  have he (v : Fin n) : (if S v then A else B)=bit (S v)*A+bit (!(S v))*B := by
    cases S v <;> simp [bit]
  rw [sum_congr he,sum_add,sum_mul_right,sum_mul_right]
  have hc := count_complement S
  change count S*A+count (fun v => !(S v))*B=_
  have hn : count (fun v => !(S v))=n-count S := by omega
  rw [hn]

/-- Exact constrained-image count for arbitrary source and target masks.
The insertion list has factorial length; this identity proves the required
sampling law directly, without an assumed uniform-distribution principle. -/
theorem allowedCount_eq {n : Nat} (T S : Fin n → Bool) :
    allowedCount T S=fall (count S) (count T)*factorial (n-count T) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let T' : Fin n → Bool := fun v => T v.succ
      have ht : count T'≤n := count_le T'
      have hc : count T=bit (T 0)+count T' := rfl
      have hd (j : Fin (n+1)) : count (deleteImage S j)=count S-bit (S j) := by
        have h := deleteImage_count S j
        omega
      rw [allowedCount_succ]
      cases h0 : T 0 with
      | true =>
          have hct : count T=count T'+1 := by simp [h0,bit] at hc; omega
          rw [hct,Nat.add_sub_add_right,fall_succ_top]
          have he (j : Fin (n+1)) :
              bit (!true || S j)*allowedCount T' (deleteImage S j)=
                bit (S j)*(fall (count S-1) (count T')*factorial (n-count T')) := by
            rw [ih,hd]
            cases hj : S j <;> simp [h0,hj,bit]
          change sum (fun j => bit (!true || S j)*allowedCount T' (deleteImage S j))=_
          rw [sum_congr he,sum_mul_right]
          change count S*(fall (count S-1) (count T')*factorial (n-count T'))=_
          ac_rfl
      | false =>
          have hct : count T=count T' := by simpa [h0,bit] using hc
          rw [hct]
          have he (j : Fin (n+1)) :
              bit (!false || S j)*allowedCount T' (deleteImage S j)=
                if S j then fall (count S-1) (count T')*factorial (n-count T')
                else fall (count S) (count T')*factorial (n-count T') := by
            rw [ih,hd]
            cases hj : S j <;> simp [h0,hj,bit]
          change sum (fun j => bit (!false || S j)*allowedCount T' (deleteImage S j))=_
          rw [sum_congr he,sum_bool_select]
          rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.add_mul,
            fall_convolution n (count S) (count T') (count_le S) ht]
          have hn : n+1-count T'=(n-count T')+1 := by omega
          rw [hn,factorial]
          ac_rfl

/-- Any prescribed t distinct source positions land in a half-sized target
set on at most a 2^(-t) fraction of the explicit permutation samples. -/
theorem allowedCount_half {n : Nat} (T S : Fin n → Bool) (hs : 2*count S≤n) :
    2^(count T)*allowedCount T S≤(permutations n).length := by
  rw [allowedCount_eq,permutations_length]
  exact half_constrained_count (count S) n (count T) hs (count_le T)

end MlkPsim.Expander.SeedPermutationCounting
