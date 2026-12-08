import MlkPsim.MirroredHalverOverflowCertificates
import MlkPsim.HalverOverflowLocalBounds

namespace MlkPsim.LK.MirroredHalverOverflowLocal
open Network CarrySave BalancedCarrySave CountingEquality BalancedUpperCertificates NetworkFormulaUpper
open HalverOverflowSums (X Y L right Z)
open HalverOverflowLocal (network coarseProof)

def numericRule (p R m l q k : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l)
    (hN : 2*m≤2^R) (F : FormulaWires (2*m)) :=
  MirroredHalverOverflowCertificates.rule (1+2*R) m q k (ConstantCounterCanonical.capacity R (2*m) hN)
    (X R F) (Y R F) (L R (network p m l q hl hlm hm) F)
    (right R (network p m l q hl hlm hm) F) (Z R (network p m l q hl hlm hm) F)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)
    (FinitePaddedCounting.counter_width _ _) (FinitePaddedCounting.counter_width _ _)

def prove (p R m l q k : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l)
    (hR : GlobalHalverCertificates.localHeight m≤R) (hN : 2*m≤2^R) (hq : 1≤q) (F : FormulaWires (2*m)) :
    Proof [upper true R k F] [maskedUpper true R (k-m+m/q) (SeparatorMasks.bad m true)
      ((network p m l q hl hlm hm).runFormula F)] :=
  (numericRule p R m l q k hl hlm hm hN F).applyUnderThree
    (RankCutLowerCase.under (upper true R k F) (HalverOverflowSums.prove R hN (network p m l q hl hlm hm) F))
    (RankCutLowerCase.under (upper true R k F) (coarseProof p R m l q hl hlm hm hR hN hq F))
    (RankCutMonotonicity.identity (upper true R k F))
end MlkPsim.LK.MirroredHalverOverflowLocal
