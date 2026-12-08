import MlkPsim.EmbeddedMaskCounting

namespace MlkPsim.LK.EmbeddedMaskCounting
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m n : Nat}

theorem forward_polynomial (D : Nat) : ∃C d : Nat, 1≤C ∧ ∀r n (hn : n≤2^r) K (H : Net n) (mask : Fin n → Bool)
    (hp : Mask.Preserves H mask) c k (U : Wires n), H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
      (forward r hn H mask hp c k U).symbols≤C*(2^r)^d*K := by
  obtain ⟨A,a,_hA,hCount⟩ := MaskedNetworkCounting.polynomial D
  let B := fun r => 8*(A*(2^r)^a+3*((2^r)^10*MaskedNetworkCounting.sizeBudget D*BalancedThresholdTransport.transportBudget (1+2*r)))
  have hB : DyadicGrowth.Bound (fun r _ => B r) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,d,hC,hB⟩ := DyadicGrowth.polynomial hB
  refine ⟨C,d,hC,?_⟩; intro r n hn K H mask hp c k U hd hK hU
  have hu (i) : (U i).size≤K := by have := hU i; omega
  obtain ⟨_hI,hS,_hO,hSO⟩ := MaskedNetworkCounting.formula_sizes D K H hd mask c U hK hu
  have hSK : 1≤MaskedNetworkCounting.sizeBudget D*K := Nat.mul_pos (MaskedNetworkCounting.sizeBudget_pos D) hK
  have hM : 1≤(2^r)^10*(MaskedNetworkCounting.sizeBudget D*K) := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hSK
  have hb0 := FiniteNetworkCounting.counter_bounded r _ _ hSK hS
  have hb1 := FiniteNetworkCounting.counter_bounded r _ _ hSK hSO
  have hc := hCount r n hn K H mask hp c U hd hK hU
  have ht := FiniteNetworkUpper.pairForward_symbols (1+2*r) k ((2^r)^10*(MaskedNetworkCounting.sizeBudget D*K)) _ _
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (MaskedNetworkCounting.prove r hn H mask hp c U) hM hb0 hb1
  change (forward r hn H mask hp c k U).symbols≤_ at ht
  have he (A X S T K : Nat) : 8*(A*K+3*(X*(S*K)*T))=K*(8*(A+3*(X*S*T))) := by simp only [Nat.mul_add]; ac_rfl
  have hh := Nat.mul_le_mul_left 8 (Nat.add_le_add_right hc (3*((2^r)^10*(MaskedNetworkCounting.sizeBudget D*K)*BalancedThresholdTransport.transportBudget (1+2*r))))
  rw [he] at hh
  change _≤K*B r at hh
  exact Nat.le_trans ht (Nat.le_trans hh (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hB r 0)))

theorem liftOutput_polynomial (D : Nat) : ∃C d : Nat, 1≤C ∧ ∀r m n (hn : n≤2^r) k K
    (e : WireInclusion m n) (H : Net m) (mask : Fin m → Bool) c (U : Wires n), H.depth≤D → 1≤K →
      (∀i,(U i).size+1≤K) → (liftOutput r hn k e H mask c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨A,a,hA,hLift⟩ := InclusionUpper.polynomial
  refine ⟨A*2^D,a,Nat.mul_pos hA (Nat.two_pow_pos _),?_⟩
  intro r m n hn k K e H mask c U hd hK hU
  have hSK : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hF (i) : (MaskedNetworkCounting.selected mask c (H.run (ProjectionUpper.project e U)) i).size≤2^D*K := by
    apply FiniteMaskPartition.selected_size mask _ _ hSK
    intro j
    have h := H.sizeSucc_bound (ProjectionUpper.project e U) K (fun i => hU (e.forward i)) j
    exact Nat.le_trans (FiniteNetworkUpper.labels_size c _ j) (Nat.le_trans h (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd)))
  have ht := hLift r m n hn k (2^D*K) e _ hSK hF
  change (InclusionUpper.prove r hn k e (MaskedNetworkCounting.selected mask c (H.run (ProjectionUpper.project e U)))).symbols≤_ at ht
  have alg (A X S K : Nat) : A*X*(S*K)=(A*S)*X*K := by ac_rfl
  simpa only [liftOutput,DAG.castProof_symbols,alg] using ht
end MlkPsim.LK.EmbeddedMaskCounting
