import MlkPsim.CarrySave
/-!
Logarithmic iteration and polynomial unfolded-formula bounds for the actual
carry-save compressor. No numeric recurrence is assumed in the final counter
theorems; all estimates are linked to CarrySave.round.
-/
namespace MlkPsim.LK.CarrySave

def rowStep (n : Nat) : Nat := 2*(n/3)+n%3

theorem rowStep_le (n : Nat) : rowStep n ≤ n := by unfold rowStep; omega

theorem rowStep_two_excess (n : Nat) :
    2*(rowStep (rowStep n)-2) ≤ n-2 := by
  unfold rowStep
  omega

def rowIter : Nat → Nat → Nat
  | 0,n => n
  | t+1,n => rowIter t (rowStep n)

theorem rowIter_add (a b n : Nat) : rowIter (a+b) n = rowIter b (rowIter a n) := by
  induction a generalizing n with
  | zero => simp [rowIter]
  | succ a ih => simpa [rowIter, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (rowStep n)

theorem rowIter_scaled_excess (t n : Nat) :
    2^t * (rowIter (2*t) n-2) ≤ n-2 := by
  induction t generalizing n with
  | zero => simp [rowIter]
  | succ t ih =>
    have hi := ih (rowStep (rowStep n))
    have hh := Nat.mul_le_mul_left 2 hi
    have he : rowIter (2*(t+1)) n = rowIter (2*t) (rowStep (rowStep n)) := by
      rw [show 2*(t+1)=2*t+2 by omega]
      rw [show 2*t+2=2+(2*t) by omega,rowIter_add]
      rfl
    rw [he, Nat.pow_succ]
    have hc := rowStep_two_excess n
    have hx : 2 ^ t * 2 * (rowIter (2 * t) (rowStep (rowStep n)) - 2) =
        2 * (2 ^ t * (rowIter (2 * t) (rowStep (rowStep n)) - 2)) := by ac_rfl
    rw [hx]
    exact Nat.le_trans hh hc

def rounds (n : Nat) : Nat := 2*(Nat.log2 (n+1)+1)

theorem rowIter_rounds (n : Nat) : rowIter (rounds n) n ≤ 2 := by
  have h := rowIter_scaled_excess (Nat.log2 (n+1)+1) n
  have hn : n+1 < 2^(Nat.log2 (n+1)+1) := Nat.lt_log2_self
  by_cases hf : rowIter (rounds n) n ≤ 2
  · exact hf
  apply False.elim
  have hpos : 1 ≤ rowIter (rounds n) n-2 := by omega
  have hmul := Nat.mul_le_mul_left (2^(Nat.log2 (n+1)+1)) hpos
  simp only [Nat.mul_one] at hmul
  unfold rounds at hpos hmul
  omega

theorem growth_polynomial (n : Nat) : 25^(rounds n) ≤ 1024*(n+1)^10 := by
  have hfirst := Nat.pow_le_pow_left (show 25≤32 by decide) (rounds n)
  have he : 32^(rounds n) = 1024*(2^(Nat.log2 (n+1)))^10 := by
    change (2^5)^(2*(Nat.log2 (n+1)+1)) = 2^10*(2^(Nat.log2 (n+1)))^10
    simp only [←Nat.pow_mul]
    rw [show 5*(2*(Nat.log2 (n+1)+1)) = 10+Nat.log2 (n+1)*10 by omega,Nat.pow_add]
  have hp : 2^(Nat.log2 (n+1)) ≤ n+1 := Nat.log2_self_le (by omega)
  rw [he] at hfirst
  exact Nat.le_trans hfirst (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hp 10))
/-- Repeated parallel compression; the full formula syntax is retained. -/
def iterate : Nat → List Word → List Word
  | 0, rows => rows
  | t+1, rows => iterate t (round rows)

theorem iterate_length (t : Nat) (rows : List Word) :
    (iterate t rows).length = rowIter t rows.length := by
  induction t generalizing rows with
  | zero => rfl
  | succ t ih =>
    simp only [iterate, ih, round_length, rowIter, rowStep]

theorem iterate_conservation (t : Nat) (rows : List Word) (v : Nat → Bool) :
    total v (iterate t rows) = total v rows := by
  induction t generalizing rows with
  | zero => rfl
  | succ t ih => exact (ih (round rows)).trans (round_conservation rows v)

theorem iterate_width (t : Nat) (rows : List Word) (W : Nat)
    (h : ∀ a, a∈rows → a.length≤W) :
    ∀ a, a∈iterate t rows → a.length≤W+t := by
  induction t generalizing rows W with
  | zero => simpa [iterate] using h
  | succ t ih =>
    have hi := ih (round rows) (W+1) (round_width rows W h)
    simpa only [iterate, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hi

theorem iterate_bounded (t : Nat) (rows : List Word) (K : Nat) (hK : 1≤K)
    (h : ∀ a, a∈rows → Bounded a K) :
    ∀ a, a∈iterate t rows → Bounded a (25^t*K) := by
  induction t generalizing rows K with
  | zero => simpa [iterate] using h
  | succ t ih =>
    have hi := ih (round rows) (25*K) (by omega) (round_bounded rows K hK h)
    simpa only [iterate, Nat.pow_succ, Nat.mul_assoc] using hi

/-- Start each input formula in its own one-bit row. -/
def singletonRows (xs : List Formula) : List Word := xs.map (fun a => [a])

def counter (xs : List Formula) : List Word := iterate (rounds xs.length) (singletonRows xs)

def inputValue (v : Nat → Bool) (xs : List Formula) : Nat :=
  (xs.map (fun a => BinaryAdder.bit (a.beval v))).sum

theorem singletonRows_length (xs : List Formula) : (singletonRows xs).length=xs.length := by
  simp [singletonRows]

theorem singletonRows_value (xs : List Formula) (v : Nat → Bool) :
    total v (singletonRows xs) = inputValue v xs := by
  simp [singletonRows,total,inputValue,List.map_map,Function.comp_def,value]

theorem counter_length (xs : List Formula) : (counter xs).length≤2 := by
  rw [counter,iterate_length,singletonRows_length]
  exact rowIter_rounds xs.length

theorem counter_conservation (xs : List Formula) (v : Nat → Bool) :
    total v (counter xs) = inputValue v xs :=
  (iterate_conservation _ _ v).trans (singletonRows_value xs v)

theorem counter_width (xs : List Formula) :
    ∀ a, a∈counter xs → a.length≤1+rounds xs.length := by
  apply iterate_width
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simp

theorem counter_bounded (xs : List Formula) (K : Nat) (hK : 1≤K)
    (h : ∀ a, a∈xs → a.size≤K) :
    ∀ a, a∈counter xs → Bounded a (1024*(xs.length+1)^10*K) := by
  have hi := iterate_bounded (rounds xs.length) (singletonRows xs) K hK (by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    intro F hF
    have he : F=b := by simpa using hF
    subst F
    exact h b hb)
  intro a ha F hF
  have hh := hi a ha F hF
  exact Nat.le_trans hh (Nat.mul_le_mul_right K (growth_polynomial xs.length))

/-- Total syntax size of all output formula occurrences, without sharing. -/
def symbols (rows : List Word) : Nat := (rows.map ctxSize).sum

theorem word_symbols_bound (a : Word) (K : Nat) (h : Bounded a K) :
    ctxSize a≤a.length*K := by
  induction a with
  | nil => simp [ctxSize]
  | cons F a ih =>
    have hF := h F (by simp)
    have ht := ih (by intro G hG; exact h G (List.mem_cons_of_mem _ hG))
    simp only [ctxSize_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem symbols_bound (rows : List Word) (W K : Nat)
    (hw : ∀ a, a∈rows → a.length≤W)
    (hs : ∀ a, a∈rows → Bounded a K) :
    symbols rows≤rows.length*W*K := by
  induction rows with
  | nil => simp [symbols]
  | cons a rows ih =>
    have ha := Nat.le_trans (word_symbols_bound a K (hs a (by simp)))
      (Nat.mul_le_mul_right K (hw a (by simp)))
    have ht := ih (by intro b hb; exact hw b (List.mem_cons_of_mem _ hb))
      (by intro b hb; exact hs b (List.mem_cons_of_mem _ hb))
    simp only [symbols,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    simp only [symbols] at ht
    omega

/-- The whole two-row representation has polynomial unfolded syntax size. -/
theorem counter_symbols (xs : List Formula) (K : Nat) (hK : 1≤K)
    (h : ∀ a, a∈xs → a.size≤K) :
    symbols (counter xs)≤10240*(xs.length+1)^11*K := by
  have hs := symbols_bound (counter xs) (1+rounds xs.length)
    (1024*(xs.length+1)^10*K) (counter_width xs) (counter_bounded xs K hK h)
  have hn := counter_length xs
  have hl := Nat.log2_le_self (xs.length+1)
  have hw : 1+rounds xs.length≤5*(xs.length+1) := by unfold rounds; omega
  have hp := Nat.mul_le_mul hn hw
  have ht := Nat.mul_le_mul_right (1024*(xs.length+1)^10*K) hp
  have he : (2*(5*(xs.length+1)))*(1024*(xs.length+1)^10*K) =
      10240*(xs.length+1)^11*K := by
    rw [show (xs.length+1)^11 = (xs.length+1)^10*(xs.length+1) from Nat.pow_succ _ _]
    change (2*(5*(xs.length+1)))*(1024*(xs.length+1)^10*K) =
      (2*5*1024)*((xs.length+1)^10*(xs.length+1))*K
    ac_rfl
  rw [he] at ht
  exact Nat.le_trans hs ht

theorem round_allAtoms (P : Nat → Prop) (rows : List Word)
    (h : ∀ a, a∈rows → AllAtoms P a) :
    ∀ a, a∈round rows → AllAtoms P a := by
  induction rows using round.induct with
  | case1 a b c rest ih =>
    obtain ⟨hs,ht⟩ := compress3_allAtoms P a b c
      (h a (by simp)) (h b (by simp)) (h c (by simp))
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hs
    rcases List.mem_cons.mp he with rfl | he
    · exact ht
    · exact ih (fun e he => h e (by simp [he])) e he
  | case2 rest hs =>
    have he : round rest = rest := by
      cases rest with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest =>
          cases rest with
          | nil => rfl
          | cons c rest => exact False.elim (hs a b c rest rfl)
    rw [he]
    exact h

theorem iterate_allAtoms (P : Nat → Prop) (t : Nat) (rows : List Word)
    (h : ∀ a, a∈rows → AllAtoms P a) :
    ∀ a, a∈iterate t rows → AllAtoms P a := by
  induction t generalizing rows with
  | zero => exact h
  | succ t ih => exact ih (round rows) (round_allAtoms P rows h)

/-- The compressor introduces no auxiliary atoms. -/
theorem counter_allAtoms (P : Nat → Prop) (xs : List Formula)
    (h : ∀ F, F∈xs → F.AllAtoms P) :
    ∀ a, a∈counter xs → AllAtoms P a := by
  apply iterate_allAtoms
  intro a ha
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp ha
  intro G hG
  have he : G=F := by simpa using hG
  subst G
  exact h F hF

end MlkPsim.LK.CarrySave

namespace MlkPsim.LK

/-- Ordinary Boolean gate depth of the fully unfolded formula tree. -/
def Formula.gateDepth : Formula → Nat
  | .atom _ | .bot | .top => 0
  | .conj a b | .disj a b => max a.gateDepth b.gateDepth + 1
  | .neg a => a.gateDepth + 1

namespace CarrySave
open BinaryAdder

def DepthBounded (a : Word) (d : Nat) : Prop := ∀ F, F∈a → F.gateDepth≤d

theorem sumBit_depth (a b c : Formula) (d : Nat)
    (ha : a.gateDepth≤d) (hb : b.gateDepth≤d) (hc : c.gateDepth≤d) :
    (sumBit a b c).gateDepth≤d+6 := by
  simp only [sumBit,BinaryAdder.xor,Formula.gateDepth]
  omega

theorem carryBit_depth (a b c : Formula) (d : Nat)
    (ha : a.gateDepth≤d) (hb : b.gateDepth≤d) (hc : c.gateDepth≤d) :
    (carryBit a b c).gateDepth≤d+3 := by
  simp only [carryBit,Formula.gateDepth]
  omega

theorem head_depth (a : Word) (d : Nat) (ha : DepthBounded a d) :
    (head a).gateDepth≤d := by
  cases a with
  | nil => exact Nat.zero_le _
  | cons a as => exact ha a (by simp)

theorem depthBounded_tail (a : Word) (d : Nat) (ha : DepthBounded a d) :
    DepthBounded a.tail d := by
  intro F hF
  exact ha F (List.mem_of_mem_tail hF)

theorem columns_depth (n : Nat) (a b c : Word) (d : Nat)
    (ha : DepthBounded a d) (hb : DepthBounded b d) (hc : DepthBounded c d) :
    DepthBounded (columns n a b c).1 (d+6) ∧
    DepthBounded (columns n a b c).2 (d+6) := by
  induction n generalizing a b c with
  | zero => constructor <;> intro F hF <;> simp [columns] at hF
  | succ n ih =>
    obtain ⟨hs,ht⟩ := ih a.tail b.tail c.tail
      (depthBounded_tail a d ha) (depthBounded_tail b d hb) (depthBounded_tail c d hc)
    have h1 := head_depth a d ha
    have h2 := head_depth b d hb
    have h3 := head_depth c d hc
    constructor
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hF
      · exact sumBit_depth _ _ _ d h1 h2 h3
      · exact hs F hF
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hF
      · have hh := carryBit_depth _ _ _ d h1 h2 h3
        omega
      · exact ht F hF

theorem compress3_depth (a b c : Word) (d : Nat)
    (ha : DepthBounded a d) (hb : DepthBounded b d) (hc : DepthBounded c d) :
    DepthBounded (compress3 a b c).1 (d+6) ∧
    DepthBounded (compress3 a b c).2 (d+6) := by
  obtain ⟨hs,ht⟩ := columns_depth (width a b c) a b c d ha hb hc
  refine ⟨hs,?_⟩
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · exact Nat.zero_le _
  · exact ht F hF

theorem round_depth (rows : List Word) (d : Nat)
    (h : ∀ a, a∈rows → DepthBounded a d) :
    ∀ a, a∈round rows → DepthBounded a (d+6) := by
  induction rows using round.induct with
  | case1 a b c rest ih =>
    obtain ⟨hs,ht⟩ := compress3_depth a b c d
      (h a (by simp)) (h b (by simp)) (h c (by simp))
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hs
    rcases List.mem_cons.mp he with rfl | he
    · exact ht
    · exact ih (fun e he => h e (by simp [he])) e he
  | case2 rest hs =>
    have he : round rest = rest := by
      cases rest with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest =>
          cases rest with
          | nil => rfl
          | cons c rest => exact False.elim (hs a b c rest rfl)
    rw [he]
    intro a ha F hF
    have hh := h a ha F hF
    omega

theorem iterate_depth (t : Nat) (rows : List Word) (d : Nat)
    (h : ∀ a, a∈rows → DepthBounded a d) :
    ∀ a, a∈iterate t rows → DepthBounded a (d+6*t) := by
  induction t generalizing rows d with
  | zero => simpa [iterate] using h
  | succ t ih =>
    have hi := ih (round rows) (d+6) (round_depth rows d h)
    simpa only [iterate,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using hi

/-- The actual output formula trees have logarithmic additional gate depth. -/
theorem counter_depth (xs : List Formula) (d : Nat)
    (h : ∀ F, F∈xs → F.gateDepth≤d) :
    ∀ a, a∈counter xs → DepthBounded a (d+12*(Nat.log2 (xs.length+1)+1)) := by
  have hi := iterate_depth (rounds xs.length) (singletonRows xs) d (by
    intro a ha
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp ha
    intro G hG
    have he : G=F := by simpa using hG
    subst G
    exact h F hF)
  have he : d+6*rounds xs.length=d+12*(Nat.log2 (xs.length+1)+1) := by
    unfold rounds
    omega
  rw [he] at hi
  exact hi

end CarrySave
end MlkPsim.LK
