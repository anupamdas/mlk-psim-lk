import MlkPsim.ChoppedHalverBounds

namespace MlkPsim.LK.ChoppedHalverCertificates
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m half : Nat}

theorem M_scale (r D K : Nat) : M r D K=K*M r D 1 := by
  have alg (A L K : Nat) : A*(K*L)=K*(A*(1*L)) := by simp only [Nat.one_mul]; ac_rfl
  exact alg _ _ _
theorem finiteBudget_scale (r K L : Nat) : FinitePermutationCounting.budget r (K*L)=K*FinitePermutationCounting.budget r L := by
  have alg (A K L : Nat) : A*(K*L)=K*(A*L) := by ac_rfl
  unfold FinitePermutationCounting.budget
  exact alg _ _ _
theorem inputBudget_scale (r D K : Nat) : inputBudget r D K=K*inputBudget r D 1 := by
  have alg (A X B C T K : Nat) : 8*(K*A+(K*X)*B+6*((K*X)*C)+3*((K*X)*T))=
      K*(8*(A+X*B+6*(X*C)+3*(X*T))) := by simp only [Nat.mul_add]; ac_rfl
  unfold inputBudget
  rw [ExtremeInputCounting.budget_scale r K,M_scale r D K]
  exact alg _ _ _ _ _ _
theorem outputBudget_scale (r D K : Nat) : outputBudget r D K=K*outputBudget r D 1 := by
  have alg (P X U I T K : Nat) : 4*(K*P+3*((K*X)*U)+8*(K*I+3*((K*X)*T)))=
      K*(4*(P+3*(X*U)+8*(I+3*(X*T)))) := by simp only [Nat.mul_add]; ac_rfl
  unfold outputBudget
  rw [M_scale r D K,finiteBudget_scale r K (S D)]
  simp only [Nat.one_mul]
  exact alg _ _ _ _ _ _

theorem polynomial (D : Nat) : ∃C d : Nat, 1≤C ∧
    ∀r m half (hn : 2*half≤2^r) ratio k K (H : Net (2*half)) (e : WireInclusion m (2*half)) c (U : Wires m)
      (p : Proof [FiniteNetworkUpper.upper c r k (fill e c U)]
        [FiniteHalverCountingCertificates.upper r (k/ratio) (ChoppedHalverCounting.large H e c U)]),
      H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
      (prove r ratio k hn H e c U p).symbols≤16*p.symbols+C*(2^r)^d*K := by
  let B := fun r => 16*inputBudget r D 1+4*outputBudget r D 1
  have hp : DyadicGrowth.Bound (fun r _ => B r) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r m half hn ratio k K H e c U p hd hK hU
  have hi := inputForward_symbols r D k K hn H hd e c U hK hU
  have ho := outputForward_symbols r D ratio k K hn H hd e c U hK hU
  rw [inputBudget_scale] at hi
  rw [outputBudget_scale] at ho
  have h1 := Nat.mul_le_mul_left 4 (Proof.chain_symbols (inputForward r hn k e c U) p)
  have h2 := Proof.chain_symbols ((inputForward r hn k e c U).chain p) (outputForward r ratio k hn H e c U)
  change (prove r ratio k hn H e c U p).symbols≤_ at h2
  have ht : (prove r ratio k hn H e c U p).symbols≤16*(inputForward r hn k e c U).symbols+16*p.symbols+
      4*(outputForward r ratio k hn H e c U).symbols := by omega
  have combine (i p o X Y K : Nat) (hi : i≤K*X) (ho : o≤K*Y) :
      16*i+16*p+4*o≤16*p+K*(16*X+4*Y) := by
    have he (X Y K : Nat) : K*(16*X+4*Y)=16*(K*X)+4*(K*Y) := by simp only [Nat.mul_add]; ac_rfl
    rw [he]
    omega
  have hc := combine _ p.symbols _ _ _ K hi ho
  change 16*(inputForward r hn k e c U).symbols+16*p.symbols+4*(outputForward r ratio k hn H e c U).symbols≤16*p.symbols+K*B r at hc
  exact Nat.le_trans ht (Nat.le_trans hc (Nat.add_le_add_left
    (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hp r 0)) _))
end MlkPsim.LK.ChoppedHalverCertificates
