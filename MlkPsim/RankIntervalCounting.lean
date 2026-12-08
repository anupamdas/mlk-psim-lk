import MlkPsim.RankIntervalConservation
import MlkPsim.RankIntervalNumeric

namespace MlkPsim.LK.RankIntervalCounting
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant
open RankIntervalConservation (cut family)
open RankCutNetworkCertificates (auxiliaryCapacity)
variable {n : Nat}

def countsProof (r a b : Nat) (hn : n≤2^r) (hab : a≤b) (hb : b≤n) (H : Net n) (F : FormulaWires n) :
    Proof [] [RankIntervalNumeric.counts (1+2*(r+2)) n a b
      (FinitePaddedCounting.counter (r+2) (cut r b H F)) (FinitePaddedCounting.counter (r+2) (cut r a H F))
      (FiniteMaskPartition.zero (r+2))] :=
  .andR _ _ (RankCutNetworkCounting.prove r a hn (Nat.le_trans hab hb) H F)
    (.andR _ _ (RankCutNetworkCounting.prove r b hn hb H F) (ConstantCounterCanonical.zeroProof (r+2)))

def formula (r a b : Nat) (H : Net n) (F : FormulaWires n) :=
  pairEq (1+2*(r+2)) (FinitePaddedCounting.counter (r+2) (family r a b H F)) (natPair (1+2*(r+2)) (b-a))

def numericRule (r a b : Nat) (hn : n≤2^r) (hab : a≤b) (hb : b≤n) (H : Net n) (F : FormulaWires n) :
    Proof [RankIntervalConservation.formula r a b H F,RankIntervalNumeric.counts (1+2*(r+2)) n a b
      (FinitePaddedCounting.counter (r+2) (cut r b H F)) (FinitePaddedCounting.counter (r+2) (cut r a H F))
      (FiniteMaskPartition.zero (r+2))] [formula r a b H F] :=
  RankIntervalNumeric.rule (1+2*(r+2)) n a b hab hb
    (ConstantCounterCanonical.capacity (r+2) n (auxiliaryCapacity r hn))
    (FinitePaddedCounting.counter (r+2) (family r a b H F))
    (FinitePaddedCounting.counter (r+2) (cut r b H F)) (FinitePaddedCounting.counter (r+2) (cut r a H F))
    (FiniteMaskPartition.zero (r+2)) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (build_width _ _)

def prove (r a b : Nat) (hn : n≤2^r) (hab : a≤b) (hb : b≤n) (H : Net n) (F : FormulaWires n) :
    Proof [] [formula r a b H F] :=
  (numericRule r a b hn hab hb H F).applyClosedTwo
    (RankIntervalConservation.prove r a b hab H F) (countsProof r a b hn hab hb H F)

theorem countsProof_symbols (r a b : Nat) (hn : n≤2^r) (hab : a≤b) (hb : b≤n) (H : Net n) (F : FormulaWires n) :
    (countsProof r a b hn hab hb H F).symbols≤2*(RankCutNetworkCounting.prove r a hn (Nat.le_trans hab hb) H F).symbols+
      4*(RankCutNetworkCounting.prove r b hn hb H F).symbols+4*ConstantCounterCanonical.proofBudget (r+2) := by
  have h1 := RankCutLowerCase.conjoin_symbols (RankCutNetworkCounting.prove r b hn hb H F) (ConstantCounterCanonical.zeroProof (r+2))
  have h2 := RankCutLowerCase.conjoin_symbols (RankCutNetworkCounting.prove r a hn (Nat.le_trans hab hb) H F)
    (Proof.andR _ _ (RankCutNetworkCounting.prove r b hn hb H F) (ConstantCounterCanonical.zeroProof (r+2)))
  have h0 := ConstantCounterCanonical.zeroProof_symbols (r+2)
  change (countsProof r a b hn hab hb H F).symbols≤_ at h2
  omega

theorem numericRule_symbols (r a b : Nat) (hn : n≤2^r) (hab : a≤b) (hb : b≤n) (H : Net n) (F : FormulaWires n)
    (P : Nat) (hP : 1≤P) (hp : ∀i,(RankCutNetworkCertificates.nesting r a b hab H F i).symbols≤P) :
    (numericRule r a b hn hab hb H F).symbols≤((2^(r+2))^10*(4*P))*RankIntervalNumeric.proofBudget (1+2*(r+2)) := by
  have hInput : 1≤4*P := by omega
  have hA (i : Fin n) : (cut r a H F i).size≤4*P := by have h := (RankIntervalConservation.cut_sizes r a b hab H F P hp i).1; omega
  have hB (i : Fin n) : (cut r b H F i).size≤4*P := by have h := (RankIntervalConservation.cut_sizes r a b hab H F P hp i).2; omega
  have hI (i : Fin n) : (family r a b H F i).size≤4*P := by
    have h := RankIntervalConservation.cut_sizes r a b hab H F P hp i
    simp only [family,RankIntervalLeaf.inside,Formula.size]
    omega
  exact RankIntervalNumeric.rule_symbols (1+2*(r+2)) n a b ((2^(r+2))^10*(4*P)) hab hb
    (ConstantCounterCanonical.capacity (r+2) n (auxiliaryCapacity r hn))
    (FinitePaddedCounting.counter (r+2) (family r a b H F))
    (FinitePaddedCounting.counter (r+2) (cut r b H F)) (FinitePaddedCounting.counter (r+2) (cut r a H F))
    (FiniteMaskPartition.zero (r+2)) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (build_width _ _)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hInput)
    (FiniteNetworkCounting.counter_bounded (r+2) (4*P) _ hInput hI)
    (FiniteNetworkCounting.counter_bounded (r+2) (4*P) _ hInput hB)
    (FiniteNetworkCounting.counter_bounded (r+2) (4*P) _ hInput hA)
    (build_bounded_polynomial (r+2) (fun _ => .bot) (4*P) hInput (fun _ _ => hInput))

theorem polynomial (D : Nat) : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) a b (hab : a≤b) (hb : b≤n) K
    (H : Net n) (F : FormulaWires n),1≤K → (∀i,(F i).size≤K) → H.depth≤D*(r+1) →
    (prove r a b hn hab hb H F).symbols≤C*(2^r)^d*K := by
  obtain ⟨CG,dG,_hCG,hG⟩ := RankIntervalConservation.polynomial D
  obtain ⟨CC,dC,_hCC,hC⟩ := RankCutNetworkCounting.polynomial D
  obtain ⟨CN,dN,hCN,hN⟩ := RankCutNetworkCertificates.nesting_polynomial D
  obtain ⟨CW,dW,_hCW,hW⟩ := RankIntervalNumeric.budget_polynomial
  obtain ⟨CZ,dZ,_hCZ,hZ⟩ := ConstantCounterCanonical.budget_polynomial
  have hg : DyadicGrowth.Bound (fun r _ => CG*(2^r)^dG+6*CC*(2^r)^dC+4*CZ*(2^(r+2))^dZ+
      24*(2^(r+2))^10*CN*(2^r)^dN*CW*(2^(r+2))^dW) := by dyadic_growth
  obtain ⟨C,d,hConst,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hConst,?_⟩
  intro r n hn a b hab hb K H F hK hF hd
  let P := CN*(2^r)^dN*K
  have hP : 1≤P := Nat.mul_pos (Nat.mul_pos hCN (Nat.pow_pos (Nat.two_pow_pos _))) hK
  have hNest := hN r n a b hab K H F hd hK hF
  have hRule := numericRule_symbols r a b hn hab hb H F P hP hNest
  have hWord := Nat.mul_le_mul_left ((2^(r+2))^10*(4*P)) (hW (r+2))
  have hNum := Nat.le_trans hRule hWord
  have hCount := countsProof_symbols r a b hn hab hb H F
  have hA := hC r n hn a (Nat.le_trans hab hb) K H F hK hF hd
  have hB := hC r n hn b hb K H F hK hF hd
  have hZero : ConstantCounterCanonical.proofBudget (r+2)≤CZ*(2^(r+2))^dZ*K := by
    have h := Nat.mul_le_mul_left (CZ*(2^(r+2))^dZ) hK
    simp only [Nat.mul_one] at h
    exact Nat.le_trans (hZ (r+2)) h
  have hGlobal := hG r n a b hab K H F hK hF hd
  have hs := PermutationCounting.applyClosedTwo_symbols_le (numericRule r a b hn hab hb H F)
    (RankIntervalConservation.prove r a b hab H F) (countsProof r a b hn hab hb H F)
  change (prove r a b hn hab hb H F).symbols≤_ at hs
  have he : 6*(((2^(r+2))^10*(4*P))*(CW*(2^(r+2))^dW))=
      (24*(2^(r+2))^10*CN*(2^r)^dN*CW*(2^(r+2))^dW)*K := by
    dsimp only [P]
    have h24 : (24:Nat)=6*4 := rfl
    rw [h24]
    ac_rfl
  have h6 := Nat.mul_le_mul_left 6 hNum
  rw [he] at h6
  have hc2 := Nat.mul_le_mul_left 2 hA
  have hc4 := Nat.mul_le_mul_left 4 hB
  have hz4 := Nat.mul_le_mul_left 4 hZero
  have hbnd : (prove r a b hn hab hb H F).symbols≤
      (CG*(2^r)^dG+6*CC*(2^r)^dC+4*CZ*(2^(r+2))^dZ+
        24*(2^(r+2))^10*CN*(2^r)^dN*CW*(2^(r+2))^dW)*K := by
    simp only [Nat.add_mul,Nat.mul_assoc] at hGlobal hCount hs hc2 hc4 hz4 h6 ⊢
    omega
  exact Nat.le_trans hbnd (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg r 0))
end MlkPsim.LK.RankIntervalCounting
