import MlkPsim.PowerCoverTransport
import MlkPsim.CounterPaddingCertificates
import MlkPsim.CountingEqualityJoin

set_option maxRecDepth 8192
namespace MlkPsim.LK.CoverEmbeddingCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander Network

def family (r : Nat) (c : Bool) (F : Family r) : Family (r+1) :=
  fun i => PowerCoverNeighborhoodCertificates.embed (2^r) c F (PowerCoverCounterEquality.index r i)
theorem family_padded (r : Nat) (F : Family r) : family r false F=CounterPaddingStructure.padded r 1 F := by
  funext i
  by_cases hi : i.val<2^r <;>
    simp [family,PowerCoverNeighborhoodCertificates.embed,PowerCoverCounterEquality.index,
      CounterPaddingStructure.padded,extend,hi]
def flip (r : Nat) (i : Fin (2^(r+1))) : Fin (2^(r+1)) :=
  ⟨if i.val<2^r then 2^r+i.val else i.val-2^r,by have := i.isLt; have hpow := Nat.pow_succ 2 r; split <;> omega⟩
theorem flip_flip (r : Nat) (i : Fin (2^(r+1))) : flip r (flip r i)=i := by
  apply Fin.ext
  have := i.isLt
  have hpow := Nat.pow_succ 2 r
  simp only [flip]
  split <;> split <;> omega
def permutation (r : Nat) : Perm (2^(r+1)) where
  toFun := flip r
  invFun := flip r
  left_inv := flip_flip r
  right_inv := flip_flip r
theorem family_flipped (r : Nat) (F : Family r) : (fun i => family r true F (flip r i))=family r false F := by
  funext i
  have := i.isLt
  have hpow := Nat.pow_succ 2 r
  unfold family PowerCoverNeighborhoodCertificates.embed PowerCoverCounterEquality.index flip
  simp only [Fin.coe_cast]
  by_cases hi : i.val<2^r
  · simp only [hi,↓reduceIte,show ¬2^r+i.val<2^r by omega,↓reduceDIte]
    congr 1
    apply Fin.ext
    simp only [Nat.add_sub_cancel_left]
  · have hl : i.val-2^r<2^r := by omega
    simp only [hi,↓reduceIte,hl,↓reduceDIte,Bool.true_eq_false,Bool.false_eq_true]

theorem selected_family (r : Nat) (c : Bool) (U : Fin (2*(2^r)) → Formula) :
    (fun i => NeighborhoodCounting.selected (Expander.RotationGraph.side (n:=2^r)) c U (PowerCoverCounterEquality.index r i))=
      family r c (PowerCoverTransport.input r c U) := by
  funext i
  have hpos := Nat.two_pow_pos r
  have hi := i.isLt
  have hpow := Nat.pow_succ 2 r
  unfold family PowerCoverNeighborhoodCertificates.embed PowerCoverTransport.input
    PowerCoverNeighborhoodCertificates.copy NeighborhoodCounting.selected PowerCoverCounterEquality.index
    Expander.RotationGraph.side
  simp only [Fin.coe_cast]
  by_cases h : i.val<2^r
  · cases c <;> simp [h,show ¬2^r≤i.val by omega,Expander.RotationGraph.left,Expander.RotationGraph.right] <;> rfl
  · have hh : 2^r≤i.val := by omega
    cases c <;> simp [h,hh,Expander.RotationGraph.left,Expander.RotationGraph.right] <;> rfl

def formula (r : Nat) (c : Bool) (F : Family r) :=
  pairEq (1+2*(r+1)) (counter r F) (counter (r+1) (family r c F))
def falseProof (r : Nat) (F : Family r) : Proof [] [formula r false F] :=
  DAG.castProof rfl (by rw [CounterPaddingCertificates.formula,←family_padded] <;> rfl) (CounterPaddingCertificates.prove r 1 F)
def permutationProof (r : Nat) (F : Family r) :
    Proof [] [PermutationCounting.formula (r+1) (family r true F) (family r false F)] :=
  DAG.castProof rfl (by rw [show (fun i => family r true F ((permutation r).toFun i))=family r false F from family_flipped r F] <;> rfl)
    (PermutationCounting.permutation (r+1) (permutation r) (family r true F))
def joinRule (r : Nat) (F : Family r) :
    Proof [formula r false F,PermutationCounting.formula (r+1) (family r true F) (family r false F)] [formula r true F] :=
  CountingEqualityJoin.joinRule (1+2*(r+1)) (counter r F) (counter (r+1) (family r false F)) (counter (r+1) (family r true F))
    (CounterPaddingStructure.width_mono _ (by omega) (counter_width _ _)) (counter_width _ _) (counter_width _ _)
def trueProof (r : Nat) (F : Family r) : Proof [] [formula r true F] :=
  (joinRule r F).applyClosedTwo (falseProof r F) (permutationProof r F)
def prove (r : Nat) (c : Bool) (F : Family r) : Proof [] [formula r c F] :=
  match c with
  | false => falseProof r F
  | true => trueProof r F

end MlkPsim.LK.CoverEmbeddingCertificates

namespace MlkPsim.LK.CoverEmbeddingCertificates
open CarrySave BalancedCarrySave CountingEquality PermutationCounting Expander
attribute [local irreducible] CountingSplit.splitLeafBudget

theorem family_size (r K : Nat) (c : Bool) (F : Family r) (hK : 1≤K) (hF : ∀i, (F i).size≤K) (i) :
    (family r c F i).size≤K := by
  unfold family PowerCoverNeighborhoodCertificates.embed
  split <;> split
  all_goals first | exact hF _ | exact hK

def budget (r K : Nat) := 2^37*(2^(r+1))^56*K+
  2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+1))^86*K+
  6*((2^(r+1))^10*K*CountingEquality.transBudget (1+2*(r+1)))
theorem falseProof_symbols (r K : Nat) (F : Family r) (hK : 1≤K) (hF : ∀i, (F i).size≤K) :
    (falseProof r F).symbols≤2^37*(2^(r+1))^56*K := by
  simp only [falseProof,DAG.castProof_symbols]
  exact CounterPaddingCertificates.prove_symbols r 1 F K hK hF
theorem permutationProof_symbols (r K : Nat) (F : Family r) (hK : 1≤K) (hF : ∀i, (F i).size≤K) :
    (permutationProof r F).symbols≤2^162*(CountingSplit.splitLeafBudget+1)*(2^(r+1))^86*K := by
  simp only [permutationProof,DAG.castProof_symbols]
  exact PermutationCounting.permutation_symbols_polynomial (r+1) _ _ K hK (family_size r K true F hK hF)
theorem prove_symbols (r K : Nat) (c : Bool) (F : Family r) (hK : 1≤K) (hF : ∀i, (F i).size≤K) :
    (prove r c F).symbols≤budget r K := by
  have h0 := falseProof_symbols r K F hK hF
  cases c with
  | false => change (falseProof r F).symbols≤_; unfold budget; omega
  | true =>
    let M := (2^(r+1))^10*K
    have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
    have h1 := permutationProof_symbols r K F hK hF
    have hs := LazyCutCounterBridge.bounded r (r+1) K F (by omega) hK hF
    have hf := FiniteCounting.counter_bounded_polynomial (r+1) (family r false F) K hK (family_size r K false F hK hF)
    have ht := FiniteCounting.counter_bounded_polynomial (r+1) (family r true F) K hK (family_size r K true F hK hF)
    have hj := CountingEqualityJoin.joinRule_symbols (1+2*(r+1)) M _ _ _ hM
      (CounterPaddingStructure.width_mono _ (by omega) (counter_width r F)) (counter_width _ _) (counter_width _ _) hs hf ht
    change (joinRule r F).symbols≤M*CountingEquality.transBudget (1+2*(r+1)) at hj
    have hc := PermutationCounting.applyClosedTwo_symbols_le (joinRule r F) (falseProof r F) (permutationProof r F)
    have hm := Nat.mul_le_mul_left 6 hj
    change (trueProof r F).symbols≤_ at hc
    change (trueProof r F).symbols≤_
    unfold budget
    dsimp only [M] at hm
    omega

theorem budget_scale (r K : Nat) : budget r K=K*budget r 1 := by
  have scale (A B C D K : Nat) : A*K+B*K+6*(C*K*D)=K*(A*1+B*1+6*(C*1*D)) := by
    simp only [Nat.mul_one,Nat.mul_add]
    ac_rfl
  unfold budget
  exact scale _ _ _ _ K

theorem polynomial : ∃C d : Nat, 1≤C ∧ ∀r c K (F : Family r),
    1≤K → (∀i, (F i).size≤K) → (prove r c F).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => budget r 1) := by dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩; intro r c K F hK hF
  have hp := prove_symbols r K c F hK hF
  rw [budget_scale r K] at hp
  exact Nat.le_trans hp (by simpa only [Nat.mul_comm K,Nat.add_zero] using Nat.mul_le_mul_left K (h r 0))

end MlkPsim.LK.CoverEmbeddingCertificates
