import MlkPsim.CountingSplit
import MlkPsim.GlobalConservationBounds
import MlkPsim.FinitePaddedCounting
import MlkPsim.CounterPaddingStructure

namespace MlkPsim.LK.FiniteMaskPartition
open CarrySave BalancedCarrySave BalancedSumCertificates PermutationCounting
variable {m : Nat}
attribute [local irreducible] CountingSplit.splitLeafBudget

def selected (mask : Fin m → Bool) (F : Fin m → Formula) (i : Fin m) := if mask i then F i else .bot
def remainder (mask : Fin m → Bool) (F : Fin m → Formula) := selected (fun i => !(mask i)) F
def zero (r : Nat) := build r (fun _ => Formula.bot)
def formula (r : Nat) (mask : Fin m → Bool) (F : Fin m → Formula) :=
  sumEq (1+2*r) (FinitePaddedCounting.counter r F) (zero r) (FinitePaddedCounting.counter r (selected mask F)) (FinitePaddedCounting.counter r (remainder mask F))
def localProof (mask : Fin m → Bool) (F : Fin m → Formula) (i : Nat) :
    Proof [] [GlobalSumConservation.leafEquation (extend F i) .bot (extend (selected mask F) i) (extend (remainder mask F) i)] :=
  if hi : i<m then DAG.castProof rfl (by
    cases hb : mask ⟨i,hi⟩ <;>
      simp [extend_below _ i hi,selected,remainder,CountingSplit.leafFormula,hb])
      (CountingSplit.leafProof (!(mask ⟨i,hi⟩)) (F ⟨i,hi⟩))
  else DAG.castProof rfl (by simp only [extend,hi,↓reduceDIte,CountingSplit.leafFormula,Bool.false_eq_true,↓reduceIte])
    (CountingSplit.leafProof false .bot)
def prove (r : Nat) (mask : Fin m → Bool) (F : Fin m → Formula) : Proof [] [formula r mask F] :=
  GlobalSumConservation.prove r (extend F) (fun _ => .bot) (extend (selected mask F)) (extend (remainder mask F)) (fun i _ => localProof mask F i)
theorem selected_size (mask : Fin m → Bool) (F : Fin m → Formula) (K : Nat) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i) :
    (selected mask F i).size≤K := by unfold selected; split; exact hF _; exact hK
theorem localProof_symbols (mask : Fin m → Bool) (F : Fin m → Formula) (K : Nat) (hK : 1≤K) (hF : ∀i,(F i).size≤K) (i) :
    (localProof mask F i).symbols≤K*CountingSplit.splitLeafBudget := by
  unfold localProof
  split
  · simpa only [DAG.castProof_symbols] using CountingSplit.leafProof_symbols _ _ K hK (hF _)
  · simpa only [DAG.castProof_symbols] using CountingSplit.leafProof_symbols false .bot K hK hK
theorem prove_symbols (r K : Nat) (mask : Fin m → Bool) (F : Fin m → Formula) (hK : 1≤K) (hF : ∀i,(F i).size≤K) :
    (prove r mask F).symbols≤2^152*(CountingSplit.splitLeafBudget+2)*(2^r)^85*K := by
  have h := GlobalConservationBounds.prove_symbols_polynomial r (extend F) (fun _ => .bot) (extend (selected mask F)) (extend (remainder mask F))
    (fun i _ => localProof mask F i) K (K*CountingSplit.splitLeafBudget) hK
    (fun i _ => extend_bounded F K hK hF i) (fun _ _ => hK)
    (fun i _ => extend_bounded _ K hK (selected_size mask F K hK hF) i)
    (fun i _ => extend_bounded _ K hK (selected_size _ F K hK hF) i)
    (fun i _ => localProof_symbols mask F K hK hF i)
  change (prove r mask F).symbols≤_ at h
  have inside (K L : Nat) (hK : 1≤K) : K+K*L+1≤K*(L+2) := by rw [Nat.mul_add]; omega
  have hm := Nat.mul_le_mul_left (2^152*(2^r)^85) (inside K CountingSplit.splitLeafBudget hK)
  have alg (A X L K : Nat) : A*X*(K*(L+2))=A*(L+2)*X*K := by ac_rfl
  rw [alg] at hm
  exact Nat.le_trans h hm

theorem formula_eval (r : Nat) (hm : m≤2^r) (mask : Fin m → Bool) (F : Fin m → Formula) (v) :
    (formula r mask F).beval v=true ↔ Network.Counting.count (fun i => (F i).beval v)=
      Network.Counting.count (fun i => (selected mask F i).beval v)+Network.Counting.count (fun i => (remainder mask F i).beval v) := by
  rw [formula,zero,sumEq_eval _ _ _ _ _ v (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _),
    FinitePaddedCounting.counter_value r hm,FinitePaddedCounting.counter_value r hm,FinitePaddedCounting.counter_value r hm,
    CounterPaddingStructure.zero_value,Nat.add_zero]
end MlkPsim.LK.FiniteMaskPartition
