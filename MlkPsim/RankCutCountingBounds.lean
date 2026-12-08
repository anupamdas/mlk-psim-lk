import MlkPsim.RankCutCounting

namespace MlkPsim.LK.RankCutCounting
open Network CarrySave BalancedCarrySave CountingEquality BalancedSumCertificates OccurrenceTailInvariant

theorem coefficient_polynomial : ∃C d : Nat,1≤C ∧ ∀r,coefficient r≤C*(2^r)^d := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [
      coefficient,caseCoefficient,batchCoefficient,summaryCoefficient,
      exhaustionCoefficient,RankCutExhaustion.proofBudget,RankCutExhaustion.formulaBudget,RankCutLowerCase.coefficient,
      RankCutLowerCase.countTailCoefficient,RankCutLowerCase.complementCoefficient,RankCutLowerCase.partitionCoefficient,RankCutLowerCase.numericCoefficient,
      RankCutLowerCase.wordFactor,RankCutLowerCase.commonInputFactor,RankCutSyntax.coefficient,RankCutSyntax.zeroCoefficient,
      RankCutSyntax.oneCoefficient,RankCutLowerCounting.coefficient,RankCutLowerCounting.inputCoefficient,RankCutLowerCounting.pointCoefficient,
      RankCutLowerCounting.conditionCoefficient,OccurrenceTailCertificates.coefficient,OccurrenceTailCertificates.initialBudget,OccurrenceTailCertificates.stepCoefficient,
      OccurrenceTailCertificates.counterFactor,OccurrenceTailCertificates.familyFactor,PrefixCounterUpdate.coefficient,SingletonCounterCertificates.coefficient,
      RankCutLowerNumericCertificates.proofBudget,RankCutLowerNumericCertificates.formulaBudget,RankCutLowerRow.proofBudget,RankCutLowerRow.formulaBudget,
      RankCutRow.rowBudget,RankCutRow.sumThresholdBudget,ConstantCounterCanonical.proofBudget,ConstantCounterCanonical.formulaBudget,
      ConstantCounterCanonical.bitBound,OccurrenceTailStepCertificates.proofBudget,OccurrenceTailStepCertificates.formulaBudget,SumEqualitySubstitution.proofBudget,
      SumEqualitySubstitution.formulaBudget,invariantBudget,thresholdBudget,transBudget,
      transFormulaBudget,sumBudget,eqBudget,truthBudget,
      GlobalSumConservation.leafSize,RankCutUpperCase.coefficient,RankCutUpperCase.countTailCoefficient,RankCutLowerCase.complementCoefficient,
      RankCutUpperCase.numericCoefficient,RankCutUpperCounting.coefficient,RankCutUpperCounting.inputCoefficient,RankCutUpperCounting.pointCoefficient,
      RankCutUpperCounting.prefixCoefficient,RankCutUpperNumericCertificates.proofBudget,RankCutUpperNumericCertificates.formulaBudget,RankCutUpperRow.proofBudget,
      RankCutUpperRow.formulaBudget]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  exact ⟨C,d,hC,fun r => by simpa only [Nat.add_zero] using h r 0⟩

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n (hn : n≤2^r) k (hk : k≤n) K (F : Fin n → Formula),
    1≤K → (∀i,(F i).size≤K) → (prove r hn k hk F).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := coefficient_polynomial
  exact ⟨C,d,hC,fun r _ hn k hk K F hK hF => Nat.le_trans (prove_symbols r k K hn hk F hK hF) (Nat.mul_le_mul_right K (h r))⟩
end MlkPsim.LK.RankCutCounting
