import MlkPsim.PatersonRootBagMembership

namespace MlkPsim.LK.ConjunctionContext

theorem firstUnder_bound {Γ : Context} {A B : Formula} (p : Proof Γ [.conj A B]) :
    ((first A B).applyUnder p).symbols≤30*p.symbols := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp
  have hr := first_symbols A B
  have hs := GlobalCounting.applyUnder_symbols_le (first A B) p
  omega

theorem secondUnder_bound {Γ : Context} {A B : Formula} (p : Proof Γ [.conj A B]) :
    ((second A B).applyUnder p).symbols≤30*p.symbols := by
  have hp := p.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp
  have hr := second_symbols A B
  have hs := GlobalCounting.applyUnder_symbols_le (second A B) p
  omega
end MlkPsim.LK.ConjunctionContext

namespace MlkPsim.LK

def doubleNegIntro {Γ : Context} {A : Formula} (p : Proof Γ [A]) : Proof Γ [.neg (.neg A)] := .negR _ (.negL _ p)

theorem doubleNegIntro_symbols {Γ : Context} {A : Formula} (p : Proof Γ [A]) : (doubleNegIntro p).symbols≤5*p.symbols := by
  have hp := p.endSize_le_symbols
  have hA := DAG.formula_size_pos A
  simp only [ctxSize_cons,show ctxSize []=0 from rfl,Nat.add_zero] at hp
  simp only [doubleNegIntro,Proof.symbols,ctxSize_cons,show ctxSize []=0 from rfl,Formula.size]
  omega
end MlkPsim.LK

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel NetworkFormulaUpper

theorem rootBagPoint_symbols (r : Nat) (hr : 8≤r) (t : Nat) (ht : t≤meetingTime r) (d : Nat)
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) (F : FormulaWires (2^r)) (c : Bool)
    (j : Fin (stageWidths r t (tagIndex r t (bagTag r t d ha p)))) :
    (rootBagPoint r hr t ht d ha hRoot p F c j).symbols≤200*(rootBagPairProof r hr t ht d ha hRoot p F j).symbols := by
  let q := rootBagPairProof r hr t ht d ha hRoot p F j
  cases c
  · have hs := ConjunctionContext.secondUnder_bound q
    change (rootBagPoint r hr t ht d ha hRoot p F false j).symbols≤_ at hs
    dsimp only [q] at hs
    omega
  · have hs := ConjunctionContext.firstUnder_bound q
    have hd := doubleNegIntro_symbols ((ConjunctionContext.first _ _).applyUnder q)
    change (rootBagPoint r hr t ht d ha hRoot p F true j).symbols≤_ at hd
    dsimp only [q] at hs hd
    omega

theorem rootBagPoint_polynomial : ∃C a : Nat,1≤C ∧ ∀r (hr : 8≤r) t (ht : t≤meetingTime r) d
    (ha : active r t d) (hRoot : d=root r t) (p : Fin (2^d)) K (F : FormulaWires (2^r)),
    1≤K → (∀i,(F i).size≤K) → ∀c j,(rootBagPoint r hr t ht d ha hRoot p F c j).symbols≤C*(2^r)^a*K := by
  obtain ⟨C,a,hC,h⟩ := treeProjection_polynomial
  refine ⟨200*C,a,by omega,?_⟩
  intro r hr t ht d ha hRoot p K F hK hInput c j
  have hp : (rootBagPairProof r hr t ht d ha hRoot p F j).symbols≤C*(2^r)^a*K := by
    simpa only [rootBagPairProof,DAG.castProof_symbols] using h r hr t ht K F hK hInput _
  have hm := Nat.mul_le_mul_left 200 hp
  exact Nat.le_trans (rootBagPoint_symbols r hr t ht d ha hRoot p F c j) (by simpa only [Nat.mul_assoc] using hm)
end MlkPsim.LK.PatersonRankInvariant
