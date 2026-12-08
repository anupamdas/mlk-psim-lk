import MlkPsim.HalverOverflowSumsBounds

namespace MlkPsim.LK.HalverOverflowLocal
open Network CarrySave BalancedCarrySave CountingEquality BalancedUpperCertificates NetworkFormulaUpper
open HalverOverflowSums (X Y L right Z)

theorem coarseProof_polynomial (p q : Nat) (hq : 1≤q) : ∃C d : Nat,1≤C ∧
    ∀R m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hR : GlobalHalverCertificates.localHeight m≤R)
      (hN : 2*m≤2^R) K (F : FormulaWires (2*m)),1≤K → (∀i,(F i).size≤K) →
      (coarseProof p R m l q hl hlm hm hR hN hq F).symbols≤C*(2^R)^d*K := by
  obtain ⟨C,d,hC,h⟩ := CommonCounterSeparator.coarse_polynomial p q hq
  refine ⟨24*C,d,by omega,?_⟩
  intro R m l hl hlm hm hR hN K F hK hF
  have h0 := h R m l hl hlm hm hR hN m (Nat.le_refl _) K false F hK hF
  have h1 := h R m l hl hlm hm hR hN m (Nat.le_refl _) K true F hK hF
  have hc0 := GlobalCounting.closeImplication_symbols_le (CommonCounterSeparator.coarse p R m l q hl hlm hm hR hN hq m (Nat.le_refl _) false F)
  have hc1 := GlobalCounting.closeImplication_symbols_le (CommonCounterSeparator.coarse p R m l q hl hlm hm hR hN hq m (Nat.le_refl _) true F)
  have hs := RankCutLowerCase.conjoin_symbols
    (CommonCounterSeparator.coarse p R m l q hl hlm hm hR hN hq m (Nat.le_refl _) false F).closeImplication
    (CommonCounterSeparator.coarse p R m l q hl hlm hm hR hN hq m (Nat.le_refl _) true F).closeImplication
  change (coarseProof p R m l q hl hlm hm hR hN hq F).symbols≤_ at hs
  simp only [Nat.mul_assoc] at *
  omega

theorem numericRule_symbols (p R m l q k S : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l)
    (hN : 2*m≤2^R) (F : FormulaWires (2*m)) (hS : 1≤S) (hF : ∀i,(F i).size+1≤S)
    (hOut : ∀i,((network p m l q hl hlm hm).runFormula F i).size+1≤S) :
    (numericRule p R m l q k hl hlm hm hN F).symbols≤((2^R)^10*S)*HalverOverflowCertificates.proofBudget (1+2*R) := by
  have hF0 (i) : (F i).size≤S := by have h := hF i; omega
  have hO0 (i) : ((network p m l q hl hlm hm).runFormula F i).size≤S := by have h := hOut i; omega
  have hNF (i) : (ComplementCounting.complement F i).size≤S := hF i
  have hNO (i) : (ComplementCounting.complement ((network p m l q hl hlm hm).runFormula F) i).size≤S := hOut i
  exact HalverOverflowCertificates.rule_symbols (1+2*R) m q k ((2^R)^10*S)
    (ConstantCounterCanonical.capacity R (2*m) hN)
    (X R F) (Y R F) (L R (network p m l q hl hlm hm) F)
    (right R (network p m l q hl hlm hm) F) (Z R (network p m l q hl hlm hm) F)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos R)) hS)
    (FiniteNetworkCounting.counter_bounded R S F hS hF0)
    (FiniteNetworkCounting.counter_bounded R S _ hS hNF)
    (FiniteNetworkCounting.counter_bounded R S _ hS (FiniteMaskPartition.selected_size _ _ S hS hO0))
    (FiniteNetworkCounting.counter_bounded R S _ hS (FiniteMaskPartition.selected_size _ _ S hS hO0))
    (FiniteNetworkCounting.counter_bounded R S _ hS (FiniteMaskPartition.selected_size _ _ S hS hNO))

theorem numericRule_polynomial (p q : Nat) : ∃C d : Nat,1≤C ∧
    ∀R m l k (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hN : 2*m≤2^R) K (F : FormulaWires (2*m)),
      1≤K → (∀i,(F i).size≤K) → (numericRule p R m l q k hl hlm hm hN F).symbols≤C*(2^R)^d*K := by
  let D := SeparatorNetwork.depthBound p q
  obtain ⟨C,d,hC,h⟩ := HalverOverflowCertificates.budget_polynomial
  refine ⟨(2^D*2)*C,10+d,Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos D) (by decide)) hC,?_⟩
  intro R m l k hl hlm hm hN K F hK hF
  let S := 2^D*(2*K)
  have hS : 1≤S := Nat.mul_pos (Nat.two_pow_pos D) (by omega)
  have hInput (i) : (F i).size+1≤S := by
    have hh := hF i
    have hh' := Nat.mul_le_mul_right (2*K) (Nat.two_pow_pos D : 1≤2^D)
    dsimp only [S]
    omega
  have hOut (i) : ((network p m l q hl hlm hm).runFormula F i).size+1≤S := by
    have hh := (network p m l q hl hlm hm).runFormula_sizeSucc_bound F (2*K) (by intro j; have hj := hF j; omega) i
    exact Nat.le_trans hh (Nat.mul_le_mul_right (2*K) (Nat.pow_le_pow_right (by decide : 1≤2) (ClosedSeparator.net_depth p m l q hl hlm hm)))
  have hs := numericRule_symbols p R m l q k S hl hlm hm hN F hS hInput hOut
  have hm := Nat.mul_le_mul_left ((2^R)^10*S) (h R)
  have he : ((2^R)^10*S)*(C*(2^R)^d)=((2^D*2)*C)*(2^R)^(10+d)*K := by
    dsimp only [S]
    rw [Nat.pow_add]
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans hs hm

theorem polynomial (p q : Nat) (hq : 1≤q) : ∃C d : Nat,1≤C ∧
    ∀R m l k (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hR : GlobalHalverCertificates.localHeight m≤R)
      (hN : 2*m≤2^R) K (F : FormulaWires (2*m)),1≤K → (∀i,(F i).size≤K) →
      (prove p R m l q k hl hlm hm hR hN hq F).symbols≤C*(2^R)^d*K := by
  obtain ⟨CS,dS,_hCS,hS⟩ := HalverOverflowSums.polynomial (SeparatorNetwork.depthBound p q)
  obtain ⟨CC,dC,_hCC,hC⟩ := coarseProof_polynomial p q hq
  obtain ⟨CN,dN,hCN,hN⟩ := numericRule_polynomial p q
  have hg : DyadicGrowth.Bound (fun R _ => 2*CS*(2^R)^dS+2*CC*(2^R)^dC+25*CN*(2^R)^dN) := by dyadic_growth
  obtain ⟨C,d,hConst,hg⟩ := DyadicGrowth.polynomial hg
  refine ⟨C,d,hConst,?_⟩
  intro R m l k hl hlm hm hR hCapacity K F hK hF
  let E := upper false R k F
  let S := HalverOverflowSums.prove R hCapacity (network p m l q hl hlm hm) F
  let Q := coarseProof p R m l q hl hlm hm hR hCapacity hq F
  let T := numericRule p R m l q k hl hlm hm hCapacity F
  have hSum := hS R m hCapacity K (network p m l q hl hlm hm) F hK hF (ClosedSeparator.net_depth p m l q hl hlm hm)
  have hCoarse := hC R m l hl hlm hm hR hCapacity K F hK hF
  have hNumeric := hN R m l k hl hlm hm hCapacity K F hK hF
  have hBound : 1≤CN*(2^R)^dN*K := Nat.mul_pos (Nat.mul_pos hCN (Nat.pow_pos (Nat.two_pow_pos R))) hK
  have he := T.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at he
  have hE : E.size≤CN*(2^R)^dN*K := by
    change T.symbols≤_ at hNumeric
    change _+(_+(E.size+0))+_+0+1≤T.symbols at he
    omega
  have hSU := RankCutLowerCase.under_symbols E S
  have hQU := RankCutLowerCase.under_symbols E Q
  have hId := RankCutMonotonicity.identity_symbols E
  have hs := Proof.applyUnderThree_symbols_le T (RankCutLowerCase.under E S) (RankCutLowerCase.under E Q) (RankCutMonotonicity.identity E)
  change (prove p R m l q k hl hlm hm hR hCapacity hq F).symbols≤_ at hs
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hs
  have hb : (prove p R m l q k hl hlm hm hR hCapacity hq F).symbols≤
      (2*CS*(2^R)^dS+2*CC*(2^R)^dC+25*CN*(2^R)^dN)*K := by
    change S.symbols≤_ at hSum
    change Q.symbols≤_ at hCoarse
    change T.symbols≤_ at hNumeric
    simp only [Nat.add_mul,Nat.mul_assoc]
    simp only [Nat.mul_assoc] at hSum hCoarse hNumeric hBound hE
    omega
  exact Nat.le_trans hb (Nat.mul_le_mul_right K (by simpa only [Nat.add_zero] using hg R 0))
end MlkPsim.LK.HalverOverflowLocal
