import MlkPsim.SeparatorFineCertificates
import MlkPsim.SeparatorMergeBounds

namespace MlkPsim.LK.SeparatorCompositionBounds
open Network

theorem merge_overhead (D : Nat) : ∃C d : Nat,1≤C ∧ ∀R,
    2^D*MaskPartitionUpper.budget R+5*(2^17*(2^R)^21)≤C*(2^R)^d := by
  obtain ⟨A,a,_hA,hPart⟩ := MaskPartitionUpper.polynomial
  let B := fun R => 2^D*(A*(2^R)^a)+5*(2^17*(2^R)^21)
  have hp : DyadicGrowth.Bound (fun R _ => B R) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro R
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2^D) (hPart R)) _)
    (by simpa only [B,Nat.add_zero] using hp R 0)
theorem half_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀R m l ratio k K (hlm : l≤m) (hq : 1≤ratio) c
    (H : Net (2*m)) (U : Wires (2*m))
    (p : Proof [FiniteNetworkUpper.upper c R k U] [EmbeddedMaskCounting.upper R (k/ratio) (SeparatorMasks.bad m c) c (H.run U)])
    (q : Proof [FiniteNetworkUpper.upper c R k U] [EmbeddedMaskCounting.upper R (k/ratio)
      (EmbeddedMaskCounting.liftMask (SeparatorMasks.half m c) (SeparatorMasks.bad l c)) c (H.run U)]),
      H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
      (SeparatorMerge.half R m l ratio k hlm hq c (H.run U) p q).symbols≤p.symbols+q.symbols+C*(2^R)^d*K := by
  obtain ⟨C,d,hC,hB⟩ := merge_overhead D
  refine ⟨C,d,hC,?_⟩; intro R m l ratio k K hlm hq c H U p q hd hK hU
  have hSK : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^D*K :=
    Nat.le_trans (H.sizeSucc_bound U K hU i) (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd))
  have ht := SeparatorMerge.half_symbols R m l ratio k (2^D*K) hlm hq c (H.run U) p q hSK hOut
  have hΓ : ctxSize [FiniteNetworkUpper.upper c R k U]≤2^17*(2^R)^21*K := by
    simpa only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] using FiniteUpperMonotonicity.input_size c R k K U hK hU
  have he (S B X K : Nat) : (S*K)*B+5*(X*K)=(S*B+5*X)*K := by simp only [Nat.add_mul]; ac_rfl
  have hh : (2^D*K)*MaskPartitionUpper.budget R+5*ctxSize [FiniteNetworkUpper.upper c R k U]≤C*(2^R)^d*K := by
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hΓ) _)
    rw [he]
    exact Nat.mul_le_mul_right K (hB R)
  omega
theorem far_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀R m l ratio b k K (hlm : 2*l≤m) (hq : 1≤ratio) c
    (H : Net (2*m)) (U : Wires (2*m))
    (p : Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R (2*l) ratio b k c (H.run U)])
    (q : Proof [FiniteNetworkUpper.upper c R k U] [EmbeddedMaskCounting.upper R (k/ratio)
      (EmbeddedMaskCounting.liftMask (SeparatorMasks.far m l hlm c) (SeparatorMasks.bad l c)) c (H.run U)]),
      H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
      (SeparatorMerge.far R m l ratio b k hlm hq c (H.run U) p q).symbols≤p.symbols+q.symbols+C*(2^R)^d*K := by
  obtain ⟨C,d,hC,hB⟩ := merge_overhead D
  refine ⟨C,d,hC,?_⟩; intro R m l ratio b k K hlm hq c H U p q hd hK hU
  have hSK : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^D*K :=
    Nat.le_trans (H.sizeSucc_bound U K hU i) (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd))
  have ht := SeparatorMerge.far_symbols R m l ratio b k (2^D*K) hlm hq c (H.run U) p q hSK hOut
  have hΓ : ctxSize [FiniteNetworkUpper.upper c R k U]≤2^17*(2^R)^21*K := by
    simpa only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] using FiniteUpperMonotonicity.input_size c R k K U hK hU
  have he (S B X K : Nat) : (S*K)*B+5*(X*K)=(S*B+5*X)*K := by simp only [Nat.add_mul]; ac_rfl
  have hh : (2^D*K)*MaskPartitionUpper.budget R+5*ctxSize [FiniteNetworkUpper.upper c R k U]≤C*(2^R)^d*K := by
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hΓ) _)
    rw [he]
    exact Nat.mul_le_mul_right K (hB R)
  omega

theorem weaken_polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀R m l ratio b k K c (H : Net (2*m)) (U : Wires (2*m))
    (p : Proof [FiniteNetworkUpper.upper c R k U] [SeparatorMerge.error R l ratio b k c (H.run U)]),
      H.depth≤D → 1≤K → (∀i,(U i).size+1≤K) →
      (SeparatorFineCertificates.weaken R l ratio b k c (H.run U) p).symbols≤p.symbols+C*(2^R)^d*K := by
  let B := fun R => 4*(8*(2^30*(2^R)^24*2^D))+3*(2^17*(2^R)^21)
  have hp : DyadicGrowth.Bound (fun R _ => B R) := by dsimp only [B]; dyadic_growth
  obtain ⟨C,d,hC,hB⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro R m l ratio b k K c H U p hd hK hU
  have hSK : 1≤2^D*K := Nat.mul_pos (Nat.two_pow_pos _) hK
  have hOut (i) : (H.run U i).size+1≤2^D*K :=
    Nat.le_trans (H.sizeSucc_bound U K hU i) (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 1≤2) hd))
  let Q := FiniteUpperMonotonicity.prove R ((b*k)/ratio) (((b+1)*k)/ratio)
    (FiniteUpperMonotonicity.division_mono (Nat.mul_le_mul_right k (show b≤b+1 by omega)) ratio)
    (MaskedNetworkCounting.selected (SeparatorMasks.bad l c) c (H.run U))
  have hF := FiniteMaskPartition.selected_size (SeparatorMasks.bad l c) (FiniteNetworkUpper.labels c (H.run U)) (2^D*K) hSK
    (fun i => Nat.le_trans (FiniteNetworkUpper.labels_size c _ i) (hOut i))
  have hQ := FiniteUpperMonotonicity.prove_symbols R ((b*k)/ratio) (((b+1)*k)/ratio) (2^D*K)
    (FiniteUpperMonotonicity.division_mono (Nat.mul_le_mul_right k (show b≤b+1 by omega)) ratio)
    (MaskedNetworkCounting.selected (SeparatorMasks.bad l c) c (H.run U)) hSK hF
  change Q.symbols≤_ at hQ
  have ht := GlobalCounting.applyUnder_symbols_le Q p
  have hΓ : ctxSize [FiniteNetworkUpper.upper c R k U]≤2^17*(2^R)^21*K := by
    simpa only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] using FiniteUpperMonotonicity.input_size c R k K U hK hU
  have he (P Q X K : Nat) : 4*(8*(P*(X*K)))+3*(Q*K)=(4*(8*(P*X))+3*Q)*K := by simp only [Nat.add_mul]; ac_rfl
  have hh : 4*Q.symbols+3*ctxSize [FiniteNetworkUpper.upper c R k U]≤C*(2^R)^d*K := by
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 4 hQ) (Nat.mul_le_mul_left 3 hΓ))
    rw [he]
    exact Nat.mul_le_mul_right K (by simpa only [B,Nat.add_zero] using hB R 0)
  change (SeparatorFineCertificates.weaken R l ratio b k c (H.run U) p).symbols≤_ at ht
  omega
end MlkPsim.LK.SeparatorCompositionBounds
