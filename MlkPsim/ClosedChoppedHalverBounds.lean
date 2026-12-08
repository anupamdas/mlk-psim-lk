import MlkPsim.ClosedChoppedHalver

namespace MlkPsim.LK.ClosedChoppedHalver
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
open Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff
variable {m : Nat}

theorem width_bound (half : Nat) (hn : 0<half) : 2^(height half)≤4*half := by
  have h := covering_width_upper half hn
  change 2^(AllFinitePortHalver.height half)≤2*half at h
  have hp := Nat.pow_succ 2 (AllFinitePortHalver.height half)
  change 2^(AllFinitePortHalver.height half+1)≤4*half
  omega

theorem polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀half (hn : 0<half) m k (hk : k≤half) K (e : WireInclusion m (2*half)) c (U : Wires m),
      1≤K → (∀i,(U i).size+1≤K) → (error half hn ratio hq k hk e c U).symbols≤C*half^d*K := by
  obtain ⟨A,a,_hA,hA⟩ := AllFinitePortHalver.errors_polynomial ratio hq
  obtain ⟨C,d,hC,hCpoly⟩ := ChoppedHalverCertificates.polynomial (depthConstant ratio)
  have hPos : 1≤32*A+C*4^d := by have h := Nat.mul_pos hC (Nat.pow_pos (by decide : 0<4) (n:=d)); omega
  refine ⟨32*A+C*4^d,a+d,hPos,?_⟩
  intro half hn m k hk K e c U hK hU
  have h2K : 1≤2*K := by omega
  have hFill (j : Fin (2*half)) : (fill e c U j).size+1≤2*K := by
    cases hj : e.locate j with
    | some i => have h := hU i; simp only [fill,hj]; omega
    | none => cases c <;> simp only [fill,hj,Bool.false_eq_true,↓reduceIte,Form.size] <;> omega
  have hSource : (source half hn ratio hq k hk e c U).symbols≤A*half^a*(2*K) := by
    simpa only [source,DAG.castProof_symbols] using hA c half hn k hk (2*K) (fill e c U) h2K hFill
  have hH : (AllFinitePortHalver.net half hn ratio).depth≤depthConstant ratio := by
    rw [AllFinitePortHalver.net_depth]
    exact Nat.le_refl _
  have ht := hCpoly (height half) m half (capacity half) ratio k K (AllFinitePortHalver.net half hn ratio) e c U
    (source half hn ratio hq k hk e c U) hH hK hU
  change (error half hn ratio hq k hk e c U).symbols≤_ at ht
  have hFirst := Nat.mul_le_mul_left 16 hSource
  have algFirst (A X K : Nat) : 16*(A*X*(2*K))=(32*A)*X*K := by rw [show (32:Nat)=16*2 by decide]; ac_rfl
  rw [algFirst] at hFirst
  have hSecond := Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (width_bound half hn) d))
  have algSecond (C n d K : Nat) : C*(4*n)^d*K=(C*4^d)*n^d*K := by rw [Nat.mul_pow]; ac_rfl
  rw [algSecond] at hSecond
  have hs := Nat.le_trans ht (Nat.add_le_add hFirst hSecond)
  have hbase : 1≤half := by omega
  have h0 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (32*A) (Nat.pow_le_pow_right hbase (by omega : a≤a+d)))
  have h1 := Nat.mul_le_mul_right K (Nat.mul_le_mul_left (C*4^d) (Nat.pow_le_pow_right hbase (by omega : d≤a+d)))
  have he (A B X K : Nat) : A*X*K+B*X*K=(A+B)*X*K := by simp only [Nat.add_mul]
  have hb := Nat.add_le_add h0 h1
  rw [he] at hb
  exact Nat.le_trans hs hb

theorem polynomial_in_retained (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀half (hn : 0<half) m (_hm : half≤m) k (hk : k≤half) K (e : WireInclusion m (2*half)) c (U : Wires m),
      1≤K → (∀i,(U i).size+1≤K) → (error half hn ratio hq k hk e c U).symbols≤C*m^d*K := by
  obtain ⟨C,d,hC,h⟩ := polynomial ratio hq
  refine ⟨C,d,hC,?_⟩; intro half hn m hm k hk K e c U hK hU
  exact Nat.le_trans (h half hn m k hk K e c U hK hU)
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm d)))

theorem error_eval (half : Nat) (hn : 0<half) (ratio : Nat) (hq : 1≤ratio) (e : WireInclusion m (2*half)) (c : Bool)
    (U : Wires m) (v : Nat → Bool) :
    let k := Counting.count (fun i => if c then !((U i).beval v) else (U i).beval v)
    k≤half → ratio*Counting.count (fun i => if ChoppedHalverCounting.bad c half i then
      (if c then !(((net half hn ratio e c).run U i).beval v) else ((net half hn ratio e c).run U i).beval v) else false)≤k := by
  intro k hk
  have hm := Nat.le_trans (WireInclusionPermutation.capacity e) (capacity half)
  have h := ClosedPortHalver.implication_beval (error half hn ratio hq k hk e c U) v
    ((FiniteNetworkUpper.upper_eval c (height half) k hm U v).mpr (Nat.le_refl _))
  exact (ChoppedHalverCertificates.bound_eval (height half) ratio k hm (AllFinitePortHalver.net half hn ratio) e c U v hq).mp h
end MlkPsim.LK.ClosedChoppedHalver
