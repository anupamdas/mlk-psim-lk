import MlkPsim.CountingEquality
import MlkPsim.CountingMasks
import MlkPsim.FinitePermutationSwaps
import MlkPsim.LKClosedComposition
import MlkPsim.ComparatorCounting
import MlkPsim.ComparatorCountingBounds

/-!
Ordinary-LK conservation under a constructed finite permutation. Finite arrays
are extended by falsity outside their domain; a sequence of transpositions is
composed with equality transitivity, using each supplied proof once.
-/
namespace MlkPsim.LK.PermutationCounting
open CarrySave BalancedCarrySave CountingEquality
open MlkPsim.Network.FinitePermutationSwaps

abbrev Family (r : Nat) := Fin (2^r) → Formula

def extend {m : Nat} (f : Fin m → Formula) (i : Nat) : Formula :=
  if hi : i<m then f ⟨i,hi⟩ else .bot

@[simp] theorem extend_below {m : Nat} (f : Fin m → Formula) (i : Nat) (hi : i<m) :
    extend f i=f ⟨i,hi⟩ := by simp [extend,hi]

theorem extend_bounded {m : Nat} (f : Fin m → Formula) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) (i : Nat) : (extend f i).size≤K := by
  unfold extend
  split
  · exact hf _
  · exact hK

theorem act_bounded {m : Nat} (s : Swap m) (f : Fin m → Formula) (K : Nat)
    (hf : ∀ i, (f i).size≤K) : ∀ i, (act s f i).size≤K :=
  fun i => hf (swapIndex s.1 s.2 i)

theorem run_bounded {m : Nat} (ss : List (Swap m)) (f : Fin m → Formula) (K : Nat)
    (hf : ∀ i, (f i).size≤K) : ∀ i, (run ss f i).size≤K := by
  induction ss generalizing f with
  | nil => exact hf
  | cons s ss ih => exact ih (act s f) (act_bounded s f K hf)

theorem extend_act {m : Nat} (s : Swap m) (f : Fin m → Formula) :
    extend (act s f)=CountingMasks.swap s.1.val s.2.val (extend f) := by
  funext k
  by_cases hk : k<m
  · have hi : (⟨k,hk⟩ : Fin m)=s.1 ↔ k=s.1.val := Fin.ext_iff
    have hj : (⟨k,hk⟩ : Fin m)=s.2 ↔ k=s.2.val := Fin.ext_iff
    by_cases hki : k=s.1.val <;> by_cases hkj : k=s.2.val <;>
      simp_all [extend,act,swapIndex,CountingMasks.swap,CountingMasks.patch,Fin.ext_iff]
    exact congrArg f (Fin.ext hki)
  · have hi : k≠s.1.val := by have h := s.1.isLt; omega
    have hj : k≠s.2.val := by have h := s.2.isLt; omega
    simp [extend,hk,CountingMasks.swap,CountingMasks.patch,hi,hj]

def counter (r : Nat) (f : Family r) : Pair := build r (extend f)

def formula (r : Nat) (f g : Family r) : Formula :=
  pairEq (1+2*r) (counter r f) (counter r g)

theorem counter_width (r : Nat) (f : Family r) : PairWidth (counter r f) (1+2*r) :=
  build_width r (extend f)

theorem formula_eval (r : Nat) (f g : Family r) (v : Nat → Bool) :
    (formula r f g).beval v=true ↔
      sumRange (2^r) (fun i => BinaryAdder.bit ((extend f i).beval v))=
      sumRange (2^r) (fun i => BinaryAdder.bit ((extend g i).beval v)) := by
  rw [formula,pairEq_eval _ _ _ v (counter_width r f) (counter_width r g)]
  simp only [counter,build_conservation]

theorem counter_bounded (r : Nat) (f : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) : PairBounded (counter r f) (625^r*K) :=
  build_bounded r (extend f) K hK (fun i _ => extend_bounded f K hK hf i)

theorem applyClosedTwo_symbols_le {A B C : Formula} (rule : Proof [A,B] [C])
    (p : Proof [] [A]) (q : Proof [] [B]) :
    (rule.applyClosedTwo p q).symbols≤p.symbols+q.symbols+6*rule.symbols := by
  have h : A.size+B.size+C.size+1≤rule.symbols := by
    cases rule <;> simp only [Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl] <;> omega
  rw [Proof.applyClosedTwo_symbols]
  omega

def baseBudget (r K : Nat) : Nat := (625^r*K)*reflBudget (1+2*r)

def reflProof (r : Nat) (f : Family r) : Proof [] [formula r f f] :=
  reflRule (1+2*r) (counter r f) (counter_width r f)

theorem reflProof_symbols (r : Nat) (f : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) : (reflProof r f).symbols≤baseBudget r K :=
  reflRule_symbols (1+2*r) (625^r*K) (counter r f)
    (Nat.mul_pos (Nat.pow_pos (by decide)) hK) (counter_width r f) (counter_bounded r f K hK hf)

def composeRule (r : Nat) (f g h : Family r) :
    Proof [formula r f g,formula r g h] [formula r f h] :=
  transRule (1+2*r) (counter r f) (counter r g) (counter r h)
    (counter_width r f) (counter_width r g) (counter_width r h)

theorem composeRule_symbols (r : Nat) (f g h : Family r) (K : Nat) (hK : 1≤K)
    (hf : ∀ i, (f i).size≤K) (hg : ∀ i, (g i).size≤K) (hh : ∀ i, (h i).size≤K) :
    (composeRule r f g h).symbols≤(625^r*K)*transBudget (1+2*r) :=
  transRule_symbols (1+2*r) (625^r*K) (counter r f) (counter r g) (counter r h)
    (Nat.mul_pos (Nat.pow_pos (by decide)) hK)
    (counter_width r f) (counter_width r g) (counter_width r h)
    (counter_bounded r f K hK hf) (counter_bounded r g K hK hg) (counter_bounded r h K hK hh)

def swapProof (r : Nat) (s : Swap (2^r)) (f : Family r) :
    Proof [] [formula r f (act s f)] :=
  DAG.castProof rfl (by rw [←extend_act]; rfl)
    (ComparatorCounting.swapProof r s.1.val s.2.val (extend f) s.1.isLt s.2.isLt)

theorem swapProof_symbols (r : Nat) (s : Swap (2^r)) (f : Family r)
    (K : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) :
    (swapProof r s f).symbols≤ComparatorCounting.operationBudget r K := by
  simp only [swapProof,DAG.castProof_symbols]
  exact ComparatorCounting.swapProof_symbols r s.1.val s.2.val (extend f) s.1.isLt s.2.isLt
    K hK (fun i _ => extend_bounded f K hK hf i)

def stepBudget (r K : Nat) : Nat := ComparatorCounting.operationBudget r K+
  6*((625^r*K)*transBudget (1+2*r))

/-- Each transposition and each preceding certificate occurs once in this tree. -/
def runProof (r : Nat) : (ss : List (Swap (2^r))) → (f : Family r) →
    Proof [] [formula r f (run ss f)]
  | [], f => reflProof r f
  | s::ss, f =>
      (composeRule r f (act s f) (run ss (act s f))).applyClosedTwo
        (swapProof r s f) (runProof r ss (act s f))

theorem runProof_symbols (r : Nat) (ss : List (Swap (2^r))) (f : Family r)
    (K : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) :
    (runProof r ss f).symbols≤baseBudget r K+ss.length*stepBudget r K := by
  induction ss generalizing f with
  | nil => simpa only [runProof,List.length_nil,Nat.zero_mul,Nat.add_zero] using
      reflProof_symbols r f K hK hf
  | cons s ss ih =>
    have hact := act_bounded s f K hf
    have hrun := run_bounded ss (act s f) K hact
    have hs := swapProof_symbols r s f K hK hf
    have ht := ih (act s f) hact
    have hr := composeRule_symbols r f (act s f) (run ss (act s f)) K hK hf hact hrun
    have hc := applyClosedTwo_symbols_le
      (composeRule r f (act s f) (run ss (act s f))) (swapProof r s f) (runProof r ss (act s f))
    have hmul := Nat.mul_le_mul_left 6 hr
    change (runProof r (s::ss) f).symbols≤_ at hc
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,stepBudget] at ⊢
    simp only [stepBudget] at ht
    omega

/-- Conservation for every finite permutation, using the constructed short list. -/
def permutation (r : Nat) (p : MlkPsim.Network.Perm (2^r)) (f : Family r) :
    Proof [] [formula r f (fun i => f (p.toFun i))] :=
  DAG.castProof rfl (by rw [run_swaps]) (runProof r (swaps p) f)

theorem permutation_symbols (r : Nat) (p : MlkPsim.Network.Perm (2^r)) (f : Family r)
    (K : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) :
    (permutation r p f).symbols≤baseBudget r K+2^r*stepBudget r K := by
  simp only [permutation,DAG.castProof_symbols]
  exact Nat.le_trans (runProof_symbols r (swaps p) f K hK hf)
    (Nat.add_le_add_left (Nat.mul_le_mul_right (stepBudget r K) (swaps_length p)) _)

/-- Explicit polynomial size for the constructed arbitrary-permutation proof. -/
theorem permutation_symbols_polynomial (r : Nat) (p : MlkPsim.Network.Perm (2^r))
    (f : Family r) (K : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) :
    (permutation r p f).symbols≤
      2^162*(CountingSplit.splitLeafBudget+1)*(2^r)^86*K :=
  Nat.le_trans (permutation_symbols r p f K hK hf)
    (ComparatorCountingBounds.permutation_budget_polynomial r K hK)

end MlkPsim.LK.PermutationCounting
