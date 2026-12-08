import MlkPsim.CoverEmbeddingCertificates
import MlkPsim.FiniteRotationPadding

set_option maxRecDepth 8192
namespace MlkPsim.LK.FiniteCoverEmbeddingCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network
open PowerCoverNeighborhoodCertificates (embed copy)

def family (r : Nat) {n : Nat} (c : Bool) (F : Fin n → Formula) : Family (r+1) :=
  FiniteRotationPadding.family (r+1) (embed n c F)
theorem family_padded (r : Nat) {n : Nat} (hn : n≤2^r) (F : Fin n → Formula) :
    family r false F=CounterPaddingStructure.padded r 1 (FiniteRotationPadding.family r F) := by
  funext i
  have hp := Nat.two_pow_pos r
  have hib := i.isLt
  have hpow := Nat.pow_succ 2 r
  unfold family FiniteRotationPadding.family CounterPaddingStructure.padded extend embed
  by_cases hi : i.val<n
  · simp only [hi,show i.val<2^r by omega,show i.val<2*n by omega,↓reduceDIte,↓reduceIte]
  · by_cases hN : i.val<2^r
    · by_cases h2 : i.val<2*n
      · simp only [hN,h2,hi,↓reduceDIte,Bool.false_eq_true,↓reduceIte]
      · simp only [hN,h2,hi,↓reduceDIte]
    · by_cases h2 : i.val<2*n
      · simp only [hN,h2,hi,↓reduceDIte,Bool.false_eq_true,↓reduceIte]
      · simp only [hN,h2,hi,↓reduceDIte]
def flip (r n : Nat) (hn : n≤2^r) (i : Fin (2^(r+1))) : Fin (2^(r+1)) :=
  ⟨if i.val<n then n+i.val else if i.val<2*n then i.val-n else i.val,by
    have := i.isLt; have hpow := Nat.pow_succ 2 r; split <;> (try split) <;> omega⟩
theorem flip_flip (r n : Nat) (hn : n≤2^r) (i : Fin (2^(r+1))) : flip r n hn (flip r n hn i)=i := by
  apply Fin.ext
  have := i.isLt
  simp only [flip]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega
def permutation (r n : Nat) (hn : n≤2^r) : Perm (2^(r+1)) where
  toFun := flip r n hn
  invFun := flip r n hn
  left_inv := flip_flip r n hn
  right_inv := flip_flip r n hn
theorem family_flipped (r : Nat) {n : Nat} (hn : n≤2^r) (F : Fin n → Formula) :
    (fun i => family r true F (flip r n hn i))=family r false F := by
  funext i
  unfold family FiniteRotationPadding.family extend embed flip
  by_cases hi : i.val<n
  · simp only [hi,show i.val<2*n by omega,show n+i.val<2*n by omega,
      show ¬n+i.val<n by omega,↓reduceDIte,↓reduceIte,Nat.add_sub_cancel_left]
  · by_cases h2 : i.val<2*n
    · have hl : i.val-n<n := by omega
      have hl2 : i.val-n<2*n := by omega
      simp only [hi,h2,hl,hl2,↓reduceDIte,Bool.true_eq_false,Bool.false_eq_true,↓reduceIte]
    · simp only [hi,h2,↓reduceDIte,↓reduceIte]
def formula (r : Nat) {n : Nat} (c : Bool) (F : Fin n → Formula) :=
  pairEq (1+2*(r+1)) (FinitePaddedCounting.counter r F) (FinitePaddedCounting.counter (r+1) (embed n c F))
def falseProof (r : Nat) {n : Nat} (hn : n≤2^r) (F : Fin n → Formula) : Proof [] [formula r false F] :=
  DAG.castProof rfl (by
    rw [CounterPaddingCertificates.formula,←family_padded r hn F,FiniteRotationPadding.counter_identity,
      family,FiniteRotationPadding.counter_identity]
    rfl) (CounterPaddingCertificates.prove r 1 (FiniteRotationPadding.family r F))
def permutationProof (r : Nat) {n : Nat} (hn : n≤2^r) (F : Fin n → Formula) :
    Proof [] [PermutationCounting.formula (r+1) (family r true F) (family r false F)] :=
  DAG.castProof rfl (by
    rw [show (fun i => family r true F ((permutation r n hn).toFun i))=family r false F from family_flipped r hn F]) (PermutationCounting.permutation (r+1) (permutation r n hn) (family r true F))
def joinRule (r : Nat) {n : Nat} (F : Fin n → Formula) :
    Proof [formula r false F,PermutationCounting.formula (r+1) (family r true F) (family r false F)] [formula r true F] :=
  DAG.castProof (by simp only [formula,PermutationCounting.formula,family,FiniteRotationPadding.counter_identity])
    rfl (CountingEqualityJoin.joinRule (1+2*(r+1)) (FinitePaddedCounting.counter r F)
      (FinitePaddedCounting.counter (r+1) (embed n false F)) (FinitePaddedCounting.counter (r+1) (embed n true F))
      (CounterPaddingStructure.width_mono _ (by omega) (FinitePaddedCounting.counter_width _ _))
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _))
def trueProof (r : Nat) {n : Nat} (hn : n≤2^r) (F : Fin n → Formula) : Proof [] [formula r true F] :=
  (joinRule r F).applyClosedTwo (falseProof r hn F) (permutationProof r hn F)
def prove (r : Nat) {n : Nat} (hn : n≤2^r) (c : Bool) (F : Fin n → Formula) : Proof [] [formula r c F] :=
  match c with
  | false => falseProof r hn F
  | true => trueProof r hn F

theorem family_size (r K : Nat) {n : Nat} (c : Bool) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i) :
    (family r c F i).size≤K := by
  unfold family FiniteRotationPadding.family
  apply extend_bounded _ K hK
  intro j
  unfold embed
  split <;> split
  all_goals first | exact hF _ | exact hK

def budget := CoverEmbeddingCertificates.budget

theorem prove_symbols (r K : Nat) {n : Nat} (hn : n≤2^r) (c : Bool) (F : Fin n → Formula)
    (hK : 1≤K) (hF : ∀i,(F i).size≤K) : (prove r hn c F).symbols≤budget r K := by
  have h0 : (falseProof r hn F).symbols≤2^37*(2^(r+1))^56*K := by
    simp only [falseProof,DAG.castProof_symbols]
    exact CounterPaddingCertificates.prove_symbols r 1 _ K hK (fun i => extend_bounded F K hK hF i.val)
  cases c with
  | false => change (falseProof r hn F).symbols≤_; unfold budget CoverEmbeddingCertificates.budget; omega
  | true =>
    have h1 : (permutationProof r hn F).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+1))^86*K := by
      simp only [permutationProof,DAG.castProof_symbols]
      exact PermutationCounting.permutation_symbols_polynomial (r+1) _ _ K hK (family_size r K true F hK hF)
    let M := (2^(r+1))^10*K
    have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
    have hs := LazyCutCounterBridge.bounded r (r+1) K (FiniteRotationPadding.family r F) (by omega) hK
      (fun i => extend_bounded F K hK hF i.val)
    rw [FiniteRotationPadding.counter_identity] at hs
    have hf := FiniteCounting.counter_bounded_polynomial (r+1) (family r false F) K hK (family_size r K false F hK hF)
    have ht := FiniteCounting.counter_bounded_polynomial (r+1) (family r true F) K hK (family_size r K true F hK hF)
    simp only [family,FiniteRotationPadding.counter_identity] at hf ht
    have hj := CountingEqualityJoin.joinRule_symbols (1+2*(r+1)) M _ _ _ hM
      (CounterPaddingStructure.width_mono _ (by omega) (FinitePaddedCounting.counter_width r F))
      (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) hs hf ht
    have hj' : (joinRule r F).symbols≤M*CountingEquality.transBudget (1+2*(r+1)) := by
      simpa only [joinRule,DAG.castProof_symbols] using hj
    have hc := PermutationCounting.applyClosedTwo_symbols_le (joinRule r F) (falseProof r hn F) (permutationProof r hn F)
    have hm := Nat.mul_le_mul_left 6 hj'
    change (trueProof r hn F).symbols≤_ at hc
    change (trueProof r hn F).symbols≤_
    unfold budget CoverEmbeddingCertificates.budget
    dsimp only [M] at hm
    omega

theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r n (hn : n≤2^r) c K (F : Fin n → Formula),
    1≤K → (∀i,(F i).size≤K) → (prove r hn c F).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => budget r 1) := by unfold budget; dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩; intro r n hn c K F hK hF
  have hp := prove_symbols r K hn c F hK hF
  rw [budget,CoverEmbeddingCertificates.budget_scale r K] at hp
  exact Nat.le_trans hp (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (h r 0))
end MlkPsim.LK.FiniteCoverEmbeddingCertificates
