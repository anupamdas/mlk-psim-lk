import MlkPsim.CounterPaddingCertificates
import MlkPsim.FiniteRotationPadding

namespace MlkPsim.LK.FiniteCounterPaddingCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m : Nat}

theorem family_extend (r : Nat) (F : Fin m → Formula) (hm : m≤2^r) : extend (FiniteRotationPadding.family r F)=extend F := by
  funext i
  by_cases hi : i<2^r
  · rw [extend_below _ i hi]
    rfl
  · have hf : ¬i<m := by omega
    simp only [extend,hi,hf,↓reduceDIte]
def formula (r R : Nat) (F : Fin m → Formula) :=
  pairEq (1+2*R) (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter R F)
def prove (r s : Nat) (hm : m≤2^r) (F : Fin m → Formula) : Proof [] [formula r (r+s) F] :=
  DAG.castProof rfl (by
    rw [CounterPaddingCertificates.formula,FiniteRotationPadding.counter_identity]
    simp only [PermutationCounting.counter,CounterPaddingStructure.padded_extend,family_extend r F hm]
    rfl) (CounterPaddingCertificates.prove r s (FiniteRotationPadding.family r F))
theorem prove_symbols (r s K : Nat) (hm : m≤2^r) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (prove r s hm F).symbols≤2^37*(2^(r+s))^56*K := by
  simpa only [prove,DAG.castProof_symbols] using CounterPaddingCertificates.prove_symbols r s (FiniteRotationPadding.family r F) K hK
    (fun i => extend_bounded F K hK hF i.val)
def toHeight (r R : Nat) (hR : r≤R) (hm : m≤2^r) (F : Fin m → Formula) : Proof [] [formula r R F] :=
  DAG.castProof rfl (by rw [show r+(R-r)=R by omega]) (prove r (R-r) hm F)
theorem toHeight_symbols (r R K : Nat) (hR : r≤R) (hm : m≤2^r) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (toHeight r R hR hm F).symbols≤2^37*(2^R)^56*K := by
  have h := prove_symbols r (R-r) K hm F hK hF
  simp only [toHeight,DAG.castProof_symbols]
  exact Nat.le_trans h (by rw [show r+(R-r)=R by omega]; exact Nat.le_refl _)
end MlkPsim.LK.FiniteCounterPaddingCertificates
