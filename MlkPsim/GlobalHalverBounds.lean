import MlkPsim.GlobalHalverCertificates

namespace MlkPsim.LK.GlobalHalverCertificates
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m : Nat}

theorem coarse_sizes (half : Nat) (hn : 0<half) (ratio K : Nat) (c : Bool) (U : Wires (2*half))
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) : ∀i,(coarseBad half hn ratio c U i).size≤S ratio*K :=
  (output_sizes half hn ratio K c (WireInclusion.interval 0 (2*half) (2*half) (by omega)) U U hK hU hU).1
theorem fine_sizes (half : Nat) (hn : 0<half) (ratio K : Nat) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m)
    (hK : 1≤K) (hU : ∀i,(U i).size+1≤K) : ∀i,(fineBad half hn ratio e c U i).size≤S ratio*K := by
  intro i
  exact (output_sizes half hn ratio K c e (fun _ => U i) U hK (fun _ => hU i) hU).2 i

theorem combine (A a B b N h K p T : Nat) (hN : 1≤N) (hh : h≤N)
    (hp : p≤A*h^a*K) (ht : T≤16*p+B*N^b*K) : T≤(16*A+B)*N^(a+b)*K := by
  have hp' := Nat.le_trans hp (Nat.mul_le_mul_right K (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hh a)))
  have ha := Nat.mul_le_mul_left 16 hp'
  have alg (A X K : Nat) : 16*(A*X*K)=(16*A)*X*K := by ac_rfl
  rw [alg] at ha
  have ha' := Nat.le_trans ha (Nat.mul_le_mul_right K (Nat.mul_le_mul_left (16*A) (Nat.pow_le_pow_right hN (by omega : a≤a+b))))
  have hb := Nat.mul_le_mul_right K (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hN (by omega : b≤a+b)))
  have hs := Nat.add_le_add ha' hb
  have he (A B X K : Nat) : A*X*K+B*X*K=(A+B)*X*K := by simp only [Nat.add_mul]
  rw [he] at hs
  exact Nat.le_trans ht hs

theorem coarse_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R half (hn : 0<half) (hR : localHeight half≤R) k (hk : k≤half) K c (U : Wires (2*half)),
      1≤K → (∀i,(U i).size+1≤K) → (coarse R half hn hR ratio hq k hk c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,_hA,hA⟩ := AllFinitePortHalver.errors_polynomial ratio hq
  obtain ⟨B,b,hB,hLift⟩ := CounterHeightProofLift.polynomial (S ratio) (S_pos ratio)
  refine ⟨16*A+B,a+b,by omega,?_⟩; intro R half hn hR k hk K c U hK hU
  have hF (i) : (FiniteNetworkUpper.labels c U i).size≤K := Nat.le_trans (FiniteNetworkUpper.labels_size c U i) (hU i)
  have ht := hLift (localHeight half) R hR (2*half) (2*half) (ClosedChoppedHalver.capacity half) (ClosedChoppedHalver.capacity half)
    k (k/ratio) K _ _ (coarseLocal half hn ratio hq k hk c U) hK hF (coarse_sizes half hn ratio K c U hK hU)
  change (coarse R half hn hR ratio hq k hk c U).symbols≤_ at ht
  have hp : (coarseLocal half hn ratio hq k hk c U).symbols≤A*half^a*K := by
    simpa only [coarseLocal,DAG.castProof_symbols] using hA c half hn k hk K U hK hU
  have hwidth := Nat.le_trans (ClosedChoppedHalver.capacity half) (Nat.pow_le_pow_right (by decide : 1≤2) hR)
  exact combine A a B b (2^R) half K _ _ (Nat.two_pow_pos R) (by omega) hp ht

theorem fine_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R half (hn : 0<half) (hR : localHeight half≤R) m k (hk : k≤half) K (e : WireInclusion m (2*half)) c (U : Wires m),
      1≤K → (∀i,(U i).size+1≤K) → (fine R half hn hR ratio hq k hk e c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,_hA,hA⟩ := ClosedChoppedHalver.polynomial ratio hq
  obtain ⟨B,b,hB,hLift⟩ := CounterHeightProofLift.polynomial (S ratio) (S_pos ratio)
  refine ⟨16*A+B,a+b,by omega,?_⟩; intro R half hn hR m k hk K e c U hK hU
  have hF (i) : (FiniteNetworkUpper.labels c U i).size≤K := Nat.le_trans (FiniteNetworkUpper.labels_size c U i) (hU i)
  have hm := Nat.le_trans (WireInclusionPermutation.capacity e) (ClosedChoppedHalver.capacity half)
  have ht := hLift (localHeight half) R hR m m hm hm k (k/ratio) K _ _
    (ClosedChoppedHalver.error half hn ratio hq k hk e c U) hK hF (fine_sizes half hn ratio K e c U hK hU)
  change (fine R half hn hR ratio hq k hk e c U).symbols≤_ at ht
  have hp := hA half hn m k hk K e c U hK hU
  have hwidth := Nat.le_trans (ClosedChoppedHalver.capacity half) (Nat.pow_le_pow_right (by decide : 1≤2) hR)
  exact combine A a B b (2^R) half K _ _ (Nat.two_pow_pos R) (by omega) hp ht
end MlkPsim.LK.GlobalHalverCertificates
