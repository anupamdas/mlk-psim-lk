import MlkPsim.HalverOverflowSums

namespace MlkPsim.LK.HalverOverflowLocal
open Network CarrySave BalancedCarrySave CountingEquality BalancedUpperCertificates NetworkFormulaUpper
open HalverOverflowSums (X Y L right Z)

def network (p m l q : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) := ClosedSeparator.net p m l q hl hlm hm

def coarseProof (p R m l q : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l)
    (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤q) (F : FormulaWires (2*m)) :
    Proof [] [HalverOverflowNumeric.coarse (1+2*R) m q (X R F) (Y R F)
      (L R (network p m l q hl hlm hm) F) (Z R (network p m l q hl hlm hm) F)] :=
  .andR _ _ (CommonCounterSeparator.coarse p R m l q hl hlm hm hR hN hq m (Nat.le_refl _) false F).closeImplication
    (CommonCounterSeparator.coarse p R m l q hl hlm hm hR hN hq m (Nat.le_refl _) true F).closeImplication

def numericRule (p R m l q k : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l)
    (hN : 2*m≤2^R) (F : FormulaWires (2*m)) :=
  HalverOverflowCertificates.rule (1+2*R) m q k (ConstantCounterCanonical.capacity R (2*m) hN)
    (X R F) (Y R F) (L R (network p m l q hl hlm hm) F)
    (right R (network p m l q hl hlm hm) F) (Z R (network p m l q hl hlm hm) F)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)

def prove (p R m l q k : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l)
    (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤q) (F : FormulaWires (2*m)) :
    Proof [upper false R k F] [maskedUpper false R (k-m+m/q) (SeparatorMasks.bad m false)
      ((network p m l q hl hlm hm).runFormula F)] :=
  (numericRule p R m l q k hl hlm hm hN F).applyUnderThree
    (RankCutLowerCase.under (upper false R k F) (HalverOverflowSums.prove R hN (network p m l q hl hlm hm) F))
    (RankCutLowerCase.under (upper false R k F) (coarseProof p R m l q hl hlm hm hR hN hq F))
    (RankCutMonotonicity.identity (upper false R k F))
end MlkPsim.LK.HalverOverflowLocal
