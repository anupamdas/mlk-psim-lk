import MlkPsim.ChoppedHalverCountingSyntax

namespace MlkPsim.LK.ChoppedHalverCounting
open Network Network.Chop CarrySave BalancedCarrySave CountingEquality PermutationCounting BalancedCountingCertificates
variable {m half : Nat}

theorem family_eval_imp (r : Nat) {N : Nat} (F G : Fin N → Formula)
    (h : ∀j v,(F j).beval v=true → (G j).beval v=true) (i : Fin (2^r)) (v) :
    (FiniteRotationPadding.family r F i).beval v=true → (FiniteRotationPadding.family r G i).beval v=true := by
  unfold FiniteRotationPadding.family extend
  split
  · exact h _ v
  · exact id

def comparison (r : Nat) (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :=
  pairLe (1+2*r) (FinitePaddedCounting.counter r (laid q e c U)) (FinitePaddedCounting.counter r (large q e c U))
def atomicProof (r : Nat) (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) :
    Proof [] [comparison r q e c (NetworkChopCertificates.atoms m)] :=
  DAG.castProof rfl (by
    change [pairLe (1+2*r) (counter r (FiniteRotationPadding.family r (laid q e c (NetworkChopCertificates.atoms m))))
      (counter r (FiniteRotationPadding.family r (large q e c (NetworkChopCertificates.atoms m))))]=_
    rw [FiniteRotationPadding.counter_identity,FiniteRotationPadding.counter_identity]
    rfl)
    (SmallPointwiseCounting.prove r (FiniteRotationPadding.family r (laid q e c (NetworkChopCertificates.atoms m)))
      (FiniteRotationPadding.family r (large q e c (NetworkChopCertificates.atoms m)))
      (family_eval_imp r _ _ (pointwise_eval q e c (NetworkChopCertificates.atoms m))))

theorem atomicProof_symbols (r D : Nat) (q : Net (2*half)) (hd : q.depth≤D) (e : WireInclusion m (2*half)) (c : Bool) :
    (atomicProof r q e c).symbols≤SmallPointwiseCounting.budget r (sizeBudget D) := by
  obtain ⟨hL,hS⟩ := atom_sizes D q hd e c
  simp only [atomicProof,DAG.castProof_symbols]
  apply SmallPointwiseCounting.prove_symbols r (sizeBudget D) _ _ _ (sizeBudget_pos D)
  · intro i
    exact extend_bounded _ _ (sizeBudget_pos D)
      (InclusionCounterEquality.filled_size _ _ (sizeBudget D) (sizeBudget_pos D) hS) i.val
  · intro i
    exact extend_bounded _ _ (sizeBudget_pos D) hL i.val

def prove (r : Nat) (q : Net (2*half)) (e : WireInclusion m (2*half)) (c : Bool) (U : Wires m) :
    Proof [] [comparison r q e c U] :=
  DAG.castProof rfl (by
    simp only [List.map_cons,List.map_nil,comparison,pairLe_subst,FinitePartitionSyntax.finite_counter_subst,laid_subst,large_subst])
    ((atomicProof r q e c).subst (fun i => (NetworkChopCertificates.substitution U i).toLK))
theorem prove_symbols (r D K : Nat) (q : Net (2*half)) (hd : q.depth≤D) (e : WireInclusion m (2*half)) (c : Bool)
    (U : Wires m) (hK : 1≤K) (hU : ∀i,(U i).size≤K) :
    (prove r q e c U).symbols≤K*SmallPointwiseCounting.budget r (sizeBudget D) := by
  simp only [prove,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK (by
    intro i
    simp only [NetworkChopCertificates.substitution,Form.toLK_size]
    split
    · exact hU _
    · exact hK) _) (Nat.mul_le_mul_left K (atomicProof_symbols r D q hd e c))
theorem polynomial (D : Nat) : ∃C d : Nat, 1≤C ∧ ∀r m half K (q : Net (2*half)) (e : WireInclusion m (2*half)) c (U : Wires m),
    q.depth≤D → 1≤K → (∀i,(U i).size≤K) → (prove r q e c U).symbols≤C*(2^r)^d*K := by
  have hp : DyadicGrowth.Bound (fun r _ => SmallPointwiseCounting.budget r (sizeBudget D)) := by dyadic_growth
  obtain ⟨C,d,hC,hp⟩ := DyadicGrowth.polynomial hp
  refine ⟨C,d,hC,?_⟩; intro r m half K q e c U hd hK hU
  exact Nat.le_trans (prove_symbols r D K q hd e c U hK hU)
    (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (hp r 0))
end MlkPsim.LK.ChoppedHalverCounting
