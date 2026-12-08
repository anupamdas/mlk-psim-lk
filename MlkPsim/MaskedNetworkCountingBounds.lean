import MlkPsim.MaskedNetworkCountingCertificates

namespace MlkPsim.LK.MaskedNetworkCounting
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {n : Nat}

theorem two_le_sizeBudget (D : Nat) : 2≤sizeBudget D := by
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 1≤D+1)
theorem formula_sizes (D K : Nat) (H : Net n) (hd : H.depth≤D) (mask : Fin n → Bool) (c : Bool) (U : Wires n)
    (hK : 1≤K) (hU : ∀i,(U i).size≤K) :
    (∀j,(inputLabels mask c U j).size≤sizeBudget D*K) ∧ (∀j,(selected mask c U j).size≤sizeBudget D*K) ∧
    (∀j,(outputLabels H mask c U j).size≤sizeBudget D*K) ∧ (∀j,(selected mask c (H.run U) j).size≤sizeBudget D*K) := by
  have hσ (i) : (NetworkChopCertificates.substitution U i).toLK.size≤K := by
    simp only [NetworkChopCertificates.substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK
  have bound (F G : Fin n → Formula) (hs : (fun j => (F j).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))=G)
      (L : Nat) (hF : ∀i,(F i).size≤L) (j) : (G j).size≤L*K := by
    rw [←congrFun hs j]
    exact Nat.le_trans (Formula.subst_size_le _ K hK hσ _) (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (hF j))
  obtain ⟨hI,hSel⟩ := input_atom_sizes mask c
  obtain ⟨hO,hSO⟩ := output_atom_sizes D H hd mask c
  have h2 := Nat.mul_le_mul_right K (two_le_sizeBudget D)
  exact ⟨fun j => Nat.le_trans (bound _ _ (inputLabels_subst mask c U) 2 hI j) h2,
    fun j => Nat.le_trans (bound _ _ (selected_subst mask c U) 2 hSel j) h2,
    bound _ _ (outputLabels_subst H mask c U) _ hO,bound _ _ (selected_output_subst H mask c U) _ hSO⟩

theorem polynomial (D : Nat) : ∃C d : Nat, 1≤C ∧ ∀r n (hn : n≤2^r) K (H : Net n) (mask : Fin n → Bool)
    (hp : Mask.Preserves H mask) c (U : Wires n), H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
      (prove r hn H mask hp c U).symbols≤C*(2^r)^d*K := by
  obtain ⟨A,a,_hA,hCount⟩ := FiniteNetworkCounting.polynomial D
  let B := fun r => SmallPointwiseCounting.equalityBudget r 2+2*(A*(2^r)^a)+SmallPointwiseCounting.equalityBudget r (sizeBudget D)+
    ((2^r)^10*sizeBudget D)*reflBudget (1+2*r)+18*(((2^r)^10*sizeBudget D)*transBudget (1+2*r))
  have hB : DyadicGrowth.Bound (fun r _ => B r) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,d,hC,hB⟩ := DyadicGrowth.polynomial hB
  refine ⟨C,d,hC,?_⟩; intro r n hn K H mask hp c U hd hK hU
  have hu (i) : (U i).size≤K := by have := hU i; omega
  have h0 := inputProof_symbols r K mask c U hK hu
  have h2 := outputProof_symbols r D K H hd mask hp c U hK hu
  have h2K : 1≤2*K := by omega
  have hInput (i) : (Mask.input mask c U i).size+1≤2*K := by
    cases hm : mask i
    · cases c <;> simp only [Mask.input,hm,Bool.false_eq_true,↓reduceIte,Form.size] <;> omega
    · simpa only [Mask.input,hm,↓reduceIte] using Nat.le_trans (hU i) (by omega : K≤2*K)
  have hDepth : H.depth≤D*(r+1) := Nat.le_trans hd (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left D (show 1≤r+1 by omega))
  have hc := hCount r n hn (2*K) H (Mask.input mask c U) h2K hInput hDepth
  have h1 : (FiniteNetworkUpper.equality c r hn H (Mask.input mask c U)).symbols≤K*(2*(A*(2^r)^a)) := by
    have alg (X K : Nat) : X*(2*K)=K*(2*X) := by ac_rfl
    cases c
    · simpa only [FiniteNetworkUpper.equality,alg] using hc.1
    · simpa only [FiniteNetworkUpper.equality,alg] using hc.2
  obtain ⟨hI,hS,hO,hSO⟩ := formula_sizes D K H hd mask c U hK hu
  let M := (2^r)^10*(sizeBudget D*K)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (sizeBudget_pos D) hK)
  have hb (F : Fin n → Formula) (hF : ∀i,(F i).size≤sizeBudget D*K) : PairBounded (FinitePaddedCounting.counter r F) M :=
    FiniteNetworkCounting.counter_bounded r (sizeBudget D*K) F (Nat.mul_pos (sizeBudget_pos D) hK) hF
  have hs := CounterEqualityConjugation.prove_symbols (1+2*r) M _ _ _ _
    (FinitePaddedCounting.counter_width r (inputLabels mask c U)) (FinitePaddedCounting.counter_width r (selected mask c U))
    (FinitePaddedCounting.counter_width r (outputLabels H mask c U)) (FinitePaddedCounting.counter_width r (selected mask c (H.run U)))
    (inputProof r mask c U) (FiniteNetworkUpper.equality c r hn H (Mask.input mask c U)) (outputProof r H mask hp c U)
    hM (hb _ hI) (hb _ hS) (hb _ hO) (hb _ hSO)
  change (prove r hn H mask hp c U).symbols≤_ at hs
  have algM (Z S K : Nat) : Z*(S*K)=K*(Z*S) := by ac_rfl
  have hMscale : M=K*((2^r)^10*sizeBudget D) := algM _ _ _
  rw [hMscale] at hs
  have combine (i n o I N O X R T K : Nat) (hi : i≤K*I) (hn : n≤K*N) (ho : o≤K*O) :
      i+n+o+(K*X)*R+18*((K*X)*T)≤K*(I+N+O+X*R+18*(X*T)) := by
    have he (I N O X R T K : Nat) : K*(I+N+O+X*R+18*(X*T))=K*I+K*N+K*O+(K*X)*R+18*((K*X)*T) := by
      simp only [Nat.mul_add]; ac_rfl
    rw [he]
    omega
  have hcomb := combine _ _ _ _ _ _ ((2^r)^10*sizeBudget D) (reflBudget (1+2*r)) (transBudget (1+2*r)) K h0 h1 h2
  change _≤K*B r at hcomb
  exact Nat.le_trans hs (Nat.le_trans hcomb
    (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hB r 0)))
end MlkPsim.LK.MaskedNetworkCounting
