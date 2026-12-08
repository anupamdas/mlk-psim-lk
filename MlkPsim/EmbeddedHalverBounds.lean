import MlkPsim.EmbeddedHalverCertificates

namespace MlkPsim.LK.EmbeddedHalverCertificates
open Network

theorem combine_three (A a B b C c N K p q t S : Nat) (hN : 1≤N)
    (hp : p≤A*N^a*K) (hq : q≤B*N^b*K) (ht : t≤C*N^c*K) (hS : S≤16*p+16*q+4*t) :
    S≤(16*A+16*B+4*C)*N^(a+b+c)*K := by
  have ha : a≤a+b+c := by omega
  have hb : b≤a+b+c := by omega
  have hc : c≤a+b+c := by omega
  have hp' := Nat.le_trans hp (Nat.mul_le_mul_right K (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hN ha)))
  have hq' := Nat.le_trans hq (Nat.mul_le_mul_right K (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hN hb)))
  have ht' := Nat.le_trans ht (Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN hc)))
  have he (A B C X K : Nat) : (16*A+16*B+4*C)*X*K=16*(A*X*K)+16*(B*X*K)+4*(C*X*K) := by
    simp only [Nat.add_mul]; ac_rfl
  rw [he]
  omega
theorem chain_three_symbols {A B C D : Formula} (p : Proof [A] [B]) (q : Proof [B] [C]) (t : Proof [C] [D]) :
    ((p.chain q).chain t).symbols≤16*p.symbols+16*q.symbols+4*t.symbols := by
  have h := Proof.chain_symbols p q
  have h' := Proof.chain_symbols (p.chain q) t
  omega

theorem combine_two (A a B b N K p q S : Nat) (hN : 1≤N)
    (hp : p≤A*N^a*K) (hq : q≤B*N^b*K) (hS : S≤4*p+4*q) : S≤(4*A+4*B)*N^(a+b)*K := by
  have hp' := Nat.le_trans hp (Nat.mul_le_mul_right K (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hN (show a≤a+b by omega))))
  have hq' := Nat.le_trans hq (Nat.mul_le_mul_right K (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hN (show b≤a+b by omega))))
  have he (A B X K : Nat) : (4*A+4*B)*X*K=4*(A*X*K)+4*(B*X*K) := by simp only [Nat.add_mul]; ac_rfl
  rw [he]
  omega

theorem sum_three (A a B b C c N K p q t S : Nat) (hN : 1≤N)
    (hp : p≤A*N^a*K) (hq : q≤B*N^b*K) (ht : t≤C*N^c*K) (hS : S≤p+q+t) : S≤(A+B+C)*N^(a+b+c)*K := by
  have hp' := Nat.le_trans hp (Nat.mul_le_mul_right K (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hN (show a≤a+b+c by omega))))
  have hq' := Nat.le_trans hq (Nat.mul_le_mul_right K (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hN (show b≤a+b+c by omega))))
  have ht' := Nat.le_trans ht (Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN (show c≤a+b+c by omega))))
  have he (A B C X K : Nat) : (A+B+C)*X*K=A*X*K+B*X*K+C*X*K := by simp only [Nat.add_mul]
  rw [he]
  omega

theorem coarse_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R n half (hn : 0<half) (hR : GlobalHalverCertificates.localHeight half≤R) (hN : n≤2^R)
      k (hk : k≤half) K (e : WireInclusion (2*half) n) c (U : Wires n), 1≤K → (∀i,(U i).size+1≤K) →
        (coarse R half hn hR hN ratio hq k hk e c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,_hA,hLocal⟩ := GlobalHalverCertificates.coarse_polynomial ratio hq
  obtain ⟨B,b,hB,hProj⟩ := ProjectionUpper.polynomial
  obtain ⟨C,dLift,_hC,hLift⟩ := EmbeddedMaskCounting.liftOutput_polynomial (GlobalHalverCertificates.depthConstant ratio)
  refine ⟨16*B+16*A+4*C,b+a+dLift,by omega,?_⟩
  intro R n half hn hR hN k hk K e c U hK hU
  let P := ProjectionUpper.prove R hN k e c U
  let Q := DAG.castProof rfl (by rw [coarse_bad])
    (GlobalHalverCertificates.coarse R half hn hR ratio hq k hk c (ProjectionUpper.project e U))
  let T := EmbeddedMaskCounting.liftOutput R hN (k/ratio) e (AllFinitePortHalver.net half hn ratio) (SeparatorMasks.bad half c) c U
  have hP : P.symbols≤B*(2^R)^b*K := hProj R (2*half) n hN k K e c U hK hU
  have hQ : Q.symbols≤A*(2^R)^a*K := by
    simpa only [Q,DAG.castProof_symbols] using hLocal R half hn hR k hk K c (ProjectionUpper.project e U) hK (fun i => hU (e.forward i))
  have hd : (AllFinitePortHalver.net half hn ratio).depth≤GlobalHalverCertificates.depthConstant ratio := by
    rw [AllFinitePortHalver.net_depth]
    exact Nat.le_refl _
  have hT : T.symbols≤C*(2^R)^dLift*K := hLift R (2*half) n hN (k/ratio) K e _ (SeparatorMasks.bad half c) c U hd hK hU
  exact combine_three B b A a C dLift (2^R) K P.symbols Q.symbols T.symbols _ (Nat.two_pow_pos R) hP hQ hT (chain_three_symbols P Q T)

theorem fine_polynomial (ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat, 1≤C ∧
    ∀R n m half (hn : 0<half) (hR : GlobalHalverCertificates.localHeight half≤R) (hN : n≤2^R)
      k (hk : k≤half) K (small : WireInclusion m (2*half)) (e : WireInclusion m n) c (U : Wires n),
        1≤K → (∀i,(U i).size+1≤K) → (fine R half hn hR hN ratio hq k hk small e c U).symbols≤C*(2^R)^d*K := by
  obtain ⟨A,a,_hA,hLocal⟩ := GlobalHalverCertificates.fine_polynomial ratio hq
  obtain ⟨B,b,hB,hProj⟩ := ProjectionUpper.polynomial
  obtain ⟨C,dLift,_hC,hLift⟩ := EmbeddedMaskCounting.liftOutput_polynomial (GlobalHalverCertificates.depthConstant ratio+1)
  refine ⟨16*B+16*A+4*C,b+a+dLift,by omega,?_⟩
  intro R n m half hn hR hN k hk K small e c U hK hU
  let P := ProjectionUpper.prove R hN k e c U
  let Q := DAG.castProof rfl (by rw [fine_bad])
    (GlobalHalverCertificates.fine R half hn hR ratio hq k hk small c (ProjectionUpper.project e U))
  let T := EmbeddedMaskCounting.liftOutput R hN (k/ratio) e (ClosedChoppedHalver.net half hn ratio small c) (SeparatorMasks.bad half c) c U
  have hP : P.symbols≤B*(2^R)^b*K := hProj R m n hN k K e c U hK hU
  have hQ : Q.symbols≤A*(2^R)^a*K := by
    simpa only [Q,DAG.castProof_symbols] using hLocal R half hn hR m k hk K small c (ProjectionUpper.project e U) hK (fun i => hU (e.forward i))
  have hd := ClosedChoppedHalver.net_depth half hn ratio small c
  have hT : T.symbols≤C*(2^R)^dLift*K := hLift R m n hN (k/ratio) K e _ (SeparatorMasks.bad half c) c U hd hK hU
  exact combine_three B b A a C dLift (2^R) K P.symbols Q.symbols T.symbols _ (Nat.two_pow_pos R) hP hQ hT (chain_three_symbols P Q T)
end MlkPsim.LK.EmbeddedHalverCertificates
