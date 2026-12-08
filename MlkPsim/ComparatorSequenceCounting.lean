import MlkPsim.LayerComparatorSequence
import MlkPsim.PermutationCounting

/-! Actual ordinary-LK count conservation along finite comparator sequences.
The bound is additive in the number of comparisons when all prefix formulas
have a common size bound. Each preceding proof tree is used exactly once. -/
namespace MlkPsim.LK.ComparatorSequenceCounting
open BalancedCarrySave CountingEquality PermutationCounting
open LayerComparatorSequence

theorem extend_act {m : Nat} (s : Step m) (f : Fin m → Formula) (hne : s.1≠s.2) :
    extend (act s f)=CountingMasks.compare s.1.val s.2.val (extend f) := by
  funext k
  by_cases hk : k<m
  · have hi : (⟨k,hk⟩ : Fin m)=s.1 ↔ k=s.1.val := Fin.ext_iff
    have hj : (⟨k,hk⟩ : Fin m)=s.2 ↔ k=s.2.val := Fin.ext_iff
    by_cases hki : k=s.1.val <;> by_cases hkj : k=s.2.val <;>
      simp_all [extend,act,CountingMasks.compare,CountingMasks.patch,Fin.ext_iff]
  · have hi : k≠s.1.val := by have h := s.1.isLt; omega
    have hj : k≠s.2.val := by have h := s.2.isLt; omega
    simp [extend,hk,CountingMasks.compare,CountingMasks.patch,hi,hj]

/-- A diagonal comparison is represented by an identity, not a duplicated gate. -/
def stepProof (r : Nat) (s : Step (2^r)) (f : Family r) :
    Proof [] [formula r f (act s f)] :=
  if h : s.1=s.2 then
    DAG.castProof rfl
      (by
        have he : act s f=f := by funext k; simp [act,h]
        simp only [ComparatorCounting.formula,CountingMasks.swap,CountingMasks.patch_original,
          formula,counter,he])
      (ComparatorCounting.swapProof r s.1.val s.1.val (extend f) s.1.isLt s.1.isLt)
  else
    DAG.castProof rfl (by rw [←extend_act s f h]; rfl)
      (ComparatorCounting.comparatorProof r s.1.val s.2.val (extend f) s.1.isLt s.2.isLt
        (fun he => h (Fin.ext he)))

theorem stepProof_symbols (r : Nat) (s : Step (2^r)) (f : Family r)
    (K : Nat) (hK : 1≤K) (hf : ∀ i, (f i).size≤K) :
    (stepProof r s f).symbols≤ComparatorCounting.operationBudget r K := by
  unfold stepProof
  split
  · simp only [DAG.castProof_symbols]
    exact ComparatorCounting.swapProof_symbols r s.1.val s.1.val (extend f)
      s.1.isLt s.1.isLt K hK (fun i _ => extend_bounded f K hK hf i)
  · rename_i h
    simp only [DAG.castProof_symbols]
    exact ComparatorCounting.comparatorProof_symbols r s.1.val s.2.val (extend f)
      s.1.isLt s.2.isLt (fun he => h (Fin.ext he)) K hK
      (fun i _ => extend_bounded f K hK hf i)

def PrefixBounded {m : Nat} (ss : List (Step m)) (f : Fin m → Formula) (K : Nat) : Prop :=
  ∀ k i, (prefixRun ss k f i).size≤K

theorem PrefixBounded.initial {m : Nat} {ss : List (Step m)} {f : Fin m → Formula} {K : Nat}
    (h : PrefixBounded ss f K) : ∀ i, (f i).size≤K := by
  intro i
  simpa only [prefixRun,List.take_zero,run] using h 0 i

theorem PrefixBounded.tail {m : Nat} {s : Step m} {ss : List (Step m)}
    {f : Fin m → Formula} {K : Nat} (h : PrefixBounded (s::ss) f K) :
    PrefixBounded ss (act s f) K := by
  intro k i
  simpa only [prefixRun,List.take_succ_cons,run] using h (k+1) i

theorem PrefixBounded.output {m : Nat} {ss : List (Step m)} {f : Fin m → Formula} {K : Nat}
    (h : PrefixBounded ss f K) : ∀ i, (run ss f i).size≤K := by
  intro i
  simpa only [prefixRun,List.take_length] using h ss.length i

def runProof (r : Nat) : (ss : List (Step (2^r))) → (f : Family r) →
    Proof [] [formula r f (run ss f)]
  | [], f => reflProof r f
  | s::ss, f =>
      (composeRule r f (act s f) (run ss (act s f))).applyClosedTwo
        (stepProof r s f) (runProof r ss (act s f))

theorem runProof_symbols (r : Nat) (ss : List (Step (2^r))) (f : Family r)
    (K : Nat) (hK : 1≤K) (hf : PrefixBounded ss f K) :
    (runProof r ss f).symbols≤baseBudget r K+ss.length*stepBudget r K := by
  induction ss generalizing f with
  | nil => simpa only [runProof,List.length_nil,Nat.zero_mul,Nat.add_zero] using
      reflProof_symbols r f K hK hf.initial
  | cons s ss ih =>
    have htail := hf.tail
    have hs := stepProof_symbols r s f K hK hf.initial
    have ht := ih (act s f) htail
    have hr := composeRule_symbols r f (act s f) (run ss (act s f)) K hK
      hf.initial htail.initial htail.output
    have hc := applyClosedTwo_symbols_le
      (composeRule r f (act s f) (run ss (act s f))) (stepProof r s f) (runProof r ss (act s f))
    have hmul := Nat.mul_le_mul_left 6 hr
    change (runProof r (s::ss) f).symbols≤_ at hc
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,stepBudget] at ⊢
    simp only [stepBudget] at ht
    omega

end MlkPsim.LK.ComparatorSequenceCounting
