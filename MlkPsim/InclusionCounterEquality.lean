import MlkPsim.WireInclusionPermutation
import MlkPsim.FinitePermutationCounting

namespace MlkPsim.LK.InclusionCounterEquality
open Network CarrySave BalancedCarrySave CountingEquality PermutationCounting
variable {m n : Nat}
def filled (e : WireInclusion m n) (F : Fin m → Formula) (j : Fin n) : Formula :=
  match e.locate j with
  | some i => F i
  | none => .bot
theorem output_family (e : WireInclusion m n) (F : Fin m → Formula) :
    (fun j => filled e F ((WireInclusionPermutation.permutation e).toFun j))=(fun j : Fin n => extend F j.val) := by
  funext j
  by_cases hj : j.val<m
  · let i : Fin m := ⟨j.val,hj⟩
    have he : j=WireInclusionPermutation.prefixIndex e i := Fin.ext rfl
    rw [he,WireInclusionPermutation.permutation_prefix]
    simp only [filled,e.locate_forward,WireInclusionPermutation.prefixIndex,extend_below _ i.val i.isLt]
  · simp only [filled,WireInclusionPermutation.permutation_inactive e j (by omega),extend,hj,↓reduceDIte]
theorem prefix_extend (F : Fin m → Formula) (hm : m≤n) : extend (fun j : Fin n => extend F j.val)=extend F := by
  funext i
  by_cases hi : i<n
  · rw [extend_below _ i hi]
  · have hm' : ¬i<m := by omega
    simp only [extend,hi,hm',↓reduceDIte]
theorem prefix_counter (r : Nat) (F : Fin m → Formula) (hm : m≤n) :
    FinitePaddedCounting.counter r (fun j : Fin n => extend F j.val)=FinitePaddedCounting.counter r F := by
  simp only [FinitePaddedCounting.counter,prefix_extend F hm]
def formula (r : Nat) (e : WireInclusion m n) (F : Fin m → Formula) :=
  pairEq (1+2*r) (FinitePaddedCounting.counter r (filled e F)) (FinitePaddedCounting.counter r F)
def prove (r : Nat) (hn : n≤2^r) (e : WireInclusion m n) (F : Fin m → Formula) : Proof [] [formula r e F] :=
  DAG.castProof rfl (by
    simp only [FinitePermutationCounting.formula,output_family,prefix_counter r F (WireInclusionPermutation.capacity e)]
    rfl) (FinitePermutationCounting.prove r hn (WireInclusionPermutation.permutation e) (filled e F))
theorem filled_size (e : WireInclusion m n) (F : Fin m → Formula) (K : Nat) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (j) :
    (filled e F j).size≤K := by unfold filled; split; exact hF _; exact hK
theorem prove_symbols (r K : Nat) (hn : n≤2^r) (e : WireInclusion m n) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (prove r hn e F).symbols≤FinitePermutationCounting.budget r K := by
  simpa only [prove,DAG.castProof_symbols] using FinitePermutationCounting.prove_symbols r K hn
    (WireInclusionPermutation.permutation e) (filled e F) hK (filled_size e F K hK hF)
theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r m n (hn : n≤2^r) K (e : WireInclusion m n) (F : Fin m → Formula),
    1≤K → (∀i,(F i).size≤K) → (prove r hn e F).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := FinitePermutationCounting.polynomial
  refine ⟨C,d,hC,?_⟩; intro r m n hn K e F hK hF
  simpa only [prove,DAG.castProof_symbols] using h r n hn K (WireInclusionPermutation.permutation e) (filled e F) hK (filled_size e F K hK hF)
end MlkPsim.LK.InclusionCounterEquality
