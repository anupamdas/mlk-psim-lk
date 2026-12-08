import MlkPsim.LK

/-!
Aggregate an arbitrary finite list of closed ordinary-LK certificates into
one actual derivation of their conjunction. Every supplied proof occurs once.
The explicit total-symbol bound includes all repeated conjunction contexts.
-/
namespace MlkPsim.LK.CertificateBatch

structure Certificate where
  formula : Formula
  proof : Proof [] [formula]

theorem Certificate.formula_le_symbols (c : Certificate) :
    c.formula.size ≤ c.proof.symbols := by
  have h := c.proof.endSize_le_symbols
  simpa only [ctxSize,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,
    Nat.zero_add,Nat.add_zero] using Nat.le_trans (Nat.le_add_right _ 1) h

def packed : List Certificate → Formula
  | [] => .top
  | c::cs => .conj c.formula (packed cs)

def prove : (cs : List Certificate) → Proof [] [packed cs]
  | [] => .topR (by simp [packed])
  | c::cs => .andR c.formula (packed cs) c.proof (prove cs)

def proofCost : List Certificate → Nat
  | [] => 0
  | c::cs => c.proof.symbols + proofCost cs

def formulaCost : List Certificate → Nat
  | [] => 0
  | c::cs => c.formula.size + formulaCost cs

theorem packed_size (cs : List Certificate) :
    (packed cs).size = formulaCost cs + cs.length + 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [packed,Formula.size,formulaCost,List.length_cons,ih]; omega

theorem prove_symbols (cs : List Certificate) :
    (prove cs).symbols ≤ proofCost cs +
      (cs.length+1)*(formulaCost cs+cs.length+2) := by
  induction cs with
  | nil => simp [prove,Proof.symbols,ctxSize,packed,Formula.size,proofCost,formulaCost]
  | cons c cs ih =>
    have hm := Nat.mul_le_mul_left (cs.length+1)
      (show formulaCost cs+cs.length+2 ≤ c.formula.size+formulaCost cs+cs.length+3 by omega)
    simp only [prove,Proof.symbols,ctxSize,List.map_nil,List.map_cons,
      List.sum_nil,List.sum_cons,Formula.size,packed_size,proofCost,
      formulaCost,List.length_cons,Nat.zero_add,Nat.add_zero]
    rw [show c.formula.size+formulaCost cs+(cs.length+1)+2 =
      c.formula.size+formulaCost cs+cs.length+3 by omega, Nat.add_mul, Nat.one_mul]
    omega

theorem proofCost_le (cs : List Certificate) (B : Nat)
    (h : ∀ c, c∈cs → c.proof.symbols ≤ B) : proofCost cs ≤ cs.length*B := by
  induction cs with
  | nil => simp [proofCost]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    simp only [proofCost,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem formulaCost_le (cs : List Certificate) (K : Nat)
    (h : ∀ c, c∈cs → c.formula.size ≤ K) : formulaCost cs ≤ cs.length*K := by
  induction cs with
  | nil => simp [formulaCost]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    simp only [formulaCost,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Polynomial symbol overhead for a list of actual closed certificates. -/
theorem prove_symbols_bounded (cs : List Certificate) (B K : Nat)
    (hp : ∀ c, c∈cs → c.proof.symbols ≤ B)
    (hf : ∀ c, c∈cs → c.formula.size ≤ K) :
    (prove cs).symbols ≤ cs.length*B +
      (cs.length+1)*(cs.length*K+cs.length+2) := by
  have h := prove_symbols cs
  have hB := proofCost_le cs B hp
  have hK := formulaCost_le cs K hf
  exact Nat.le_trans h (Nat.add_le_add hB
    (Nat.mul_le_mul_left _ (by omega)))

end MlkPsim.LK.CertificateBatch
