import MlkPsim.LKCompleteness
import MlkPsim.LKSubstitution

/-!
Closed ordinary-LK certificates for the threshold relations of a three-input
full adder: a+b+c = sum + 2*carry. The one-or-more and all-three relations
are supplied in both directions; the at-least-two relation is carryBit by
its definition. Fixed finite proof search is used only for these four closed
templates. Arbitrary formula instances use proof-preserving substitution
with a checked linear symbol bound. This is not a growing-width counter.
-/
namespace MlkPsim.LK.BinaryAdder

def xor (a b : Formula) : Formula :=
  .disj (.conj a (.neg b)) (.conj (.neg a) b)
def sumBit (a b c : Formula) : Formula := xor (xor a b) c
def carryBit (a b c : Formula) : Formula :=
  .disj (.conj a b) (.disj (.conj a c) (.conj b c))
def anyBit (a b c : Formula) : Formula := .disj a (.disj b c)
def allBits (a b c : Formula) : Formula := .conj a (.conj b c)

private def x : Formula := .atom 0
private def y : Formula := .atom 1
private def z : Formula := .atom 2

theorem any_forward_valid :
    Valid [anyBit x y z] [.disj (sumBit x y z) (carryBit x y z)] := by
  classical
  intro v hv
  refine ⟨.disj (sumBit x y z) (carryBit x y z), by simp, ?_⟩
  have h := hv (anyBit x y z) (by simp)
  by_cases h0 : v 0 <;> by_cases h1 : v 1 <;> by_cases h2 : v 2 <;>
    simp_all [x,y,z,anyBit,sumBit,carryBit,xor,Formula.eval]

theorem any_reverse_valid :
    Valid [.disj (sumBit x y z) (carryBit x y z)] [anyBit x y z] := by
  classical
  intro v hv
  refine ⟨anyBit x y z, by simp, ?_⟩
  have h := hv (.disj (sumBit x y z) (carryBit x y z)) (by simp)
  by_cases h0 : v 0 <;> by_cases h1 : v 1 <;> by_cases h2 : v 2 <;>
    simp_all [x,y,z,anyBit,sumBit,carryBit,xor,Formula.eval]

theorem all_forward_valid :
    Valid [allBits x y z] [.conj (sumBit x y z) (carryBit x y z)] := by
  classical
  intro v hv
  refine ⟨.conj (sumBit x y z) (carryBit x y z), by simp, ?_⟩
  have h := hv (allBits x y z) (by simp)
  by_cases h0 : v 0 <;> by_cases h1 : v 1 <;> by_cases h2 : v 2 <;>
    simp_all [x,y,z,allBits,sumBit,carryBit,xor,Formula.eval]

theorem all_reverse_valid :
    Valid [.conj (sumBit x y z) (carryBit x y z)] [allBits x y z] := by
  classical
  intro v hv
  refine ⟨allBits x y z, by simp, ?_⟩
  have h := hv (.conj (sumBit x y z) (carryBit x y z)) (by simp)
  by_cases h0 : v 0 <;> by_cases h1 : v 1 <;> by_cases h2 : v 2 <;>
    simp_all [x,y,z,allBits,sumBit,carryBit,xor,Formula.eval]

def anyForwardTemplate := Completeness.prove _ _ any_forward_valid
def anyReverseTemplate := Completeness.prove _ _ any_reverse_valid
def allForwardTemplate := Completeness.prove _ _ all_forward_valid
def allReverseTemplate := Completeness.prove _ _ all_reverse_valid

/-- A fixed natural constant: the sizes of four actual, closed proof trees. -/
def templateBudget : Nat := anyForwardTemplate.symbols + anyReverseTemplate.symbols +
  allForwardTemplate.symbols + allReverseTemplate.symbols

def assign (a b c : Formula) : Nat → Formula
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => .bot

theorem assign_size (a b c : Formula) (K : Nat) (hK : 1 ≤ K)
    (ha : a.size ≤ K) (hb : b.size ≤ K) (hc : c.size ≤ K) :
    ∀ i, (assign a b c i).size ≤ K := by
  intro i
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | n+3 => exact hK

def anyForward (a b c : Formula) :
    Proof [anyBit a b c] [.disj (sumBit a b c) (carryBit a b c)] :=
  anyForwardTemplate.subst (assign a b c)

def anyReverse (a b c : Formula) :
    Proof [.disj (sumBit a b c) (carryBit a b c)] [anyBit a b c] :=
  anyReverseTemplate.subst (assign a b c)

def allForward (a b c : Formula) :
    Proof [allBits a b c] [.conj (sumBit a b c) (carryBit a b c)] :=
  allForwardTemplate.subst (assign a b c)

def allReverse (a b c : Formula) :
    Proof [.conj (sumBit a b c) (carryBit a b c)] [allBits a b c] :=
  allReverseTemplate.subst (assign a b c)

theorem anyForward_symbols (a b c : Formula) (K : Nat) (hK : 1 ≤ K)
    (ha : a.size ≤ K) (hb : b.size ≤ K) (hc : c.size ≤ K) :
    (anyForward a b c).symbols ≤ templateBudget*K := by
  have h := anyForwardTemplate.subst_symbols_le (assign a b c) K hK
    (assign_size a b c K hK ha hb hc)
  have ht : anyForwardTemplate.symbols ≤ templateBudget := by
    unfold templateBudget
    omega
  have hb := Nat.le_trans h (Nat.mul_le_mul_left K ht)
  simpa only [anyForward, Nat.mul_comm] using hb

theorem anyReverse_symbols (a b c : Formula) (K : Nat) (hK : 1 ≤ K)
    (ha : a.size ≤ K) (hb : b.size ≤ K) (hc : c.size ≤ K) :
    (anyReverse a b c).symbols ≤ templateBudget*K := by
  have h := anyReverseTemplate.subst_symbols_le (assign a b c) K hK
    (assign_size a b c K hK ha hb hc)
  have ht : anyReverseTemplate.symbols ≤ templateBudget := by
    unfold templateBudget
    omega
  have hb := Nat.le_trans h (Nat.mul_le_mul_left K ht)
  simpa only [anyReverse, Nat.mul_comm] using hb

theorem allForward_symbols (a b c : Formula) (K : Nat) (hK : 1 ≤ K)
    (ha : a.size ≤ K) (hb : b.size ≤ K) (hc : c.size ≤ K) :
    (allForward a b c).symbols ≤ templateBudget*K := by
  have h := allForwardTemplate.subst_symbols_le (assign a b c) K hK
    (assign_size a b c K hK ha hb hc)
  have ht : allForwardTemplate.symbols ≤ templateBudget := by
    unfold templateBudget
    omega
  have hb := Nat.le_trans h (Nat.mul_le_mul_left K ht)
  simpa only [allForward, Nat.mul_comm] using hb

theorem allReverse_symbols (a b c : Formula) (K : Nat) (hK : 1 ≤ K)
    (ha : a.size ≤ K) (hb : b.size ≤ K) (hc : c.size ≤ K) :
    (allReverse a b c).symbols ≤ templateBudget*K := by
  have h := allReverseTemplate.subst_symbols_le (assign a b c) K hK
    (assign_size a b c K hK ha hb hc)
  have ht : allReverseTemplate.symbols ≤ templateBudget := by
    unfold templateBudget
    omega
  have hb := Nat.le_trans h (Nat.mul_le_mul_left K ht)
  simpa only [allReverse, Nat.mul_comm] using hb

def bit (b : Bool) : Nat := if b then 1 else 0

/-- The same full-adder's numerical conservation law, checked for all inputs. -/
theorem fullAdder_conservation (a b c : Bool) :
    bit a + bit b + bit c =
      bit (Bool.xor (Bool.xor a b) c) +
        2*bit ((a && b) || ((a && c) || (b && c))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem sumBit_size (a b c : Formula) :
    (sumBit a b c).size = 4*a.size + 4*b.size + 2*c.size + 15 := by
  simp only [sumBit,xor,Formula.size]
  omega

theorem carryBit_size (a b c : Formula) :
    (carryBit a b c).size = 2*a.size + 2*b.size + 2*c.size + 5 := by
  simp only [carryBit,Formula.size]
  omega

end MlkPsim.LK.BinaryAdder
