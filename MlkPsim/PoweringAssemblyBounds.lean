import MlkPsim.PoweringAssemblyRule

set_option maxHeartbeats 1600000

namespace MlkPsim.LK.PoweringAssemblySyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramSummaryPacking

def sourceBudget (U : Nat) := 7*2^(14*U)*26^(U+1)
def formulaBudget (a U : Nat) := (checks a+1)*(sourceBudget U+1)+4*sourceBudget U+2
def proofBudget (a U : Nat) := truthBudget (2*count a*U) (formulaBudget a U)+12*formulaBudget a U

theorem source_size (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair)
    (hH : H≤U) (hA : A≤U) (hD : ∀t, t<steps a → D t≤U) (hr : 1+2*r≤U)
    (k : Nat) (hk : k<checks a) :
    (source r s a H A D (HistogramPairProxy.proxy U p) k).size≤sourceBudget U := by
  let z := HistogramPairProxy.proxy U p
  let B := 26^(U+1)
  have hB : 1≤B := Nat.pow_pos (by decide)
  have hb (j) : PairBounded (z j) B :=
    ⟨bounded_mono _ hB (HistogramPairProxy.bounded U p j).1,bounded_mono _ hB (HistogramPairProxy.bounded U p j).2⟩
  have hs (W N : Nat) (b : Nat → Word) (f : List Bool → Bool) (hL : N*W≤14*U) (hh : ∀j, j<N → Bounded (b j) B) :
      (ShortSummaryCertificates.formula (N*W) (pack W N b) f).size≤sourceBudget U := by
    have h := BoundedMultiplication.select_size (pad (N*W) (pack W N b)) f B hB
      (pad_bounded _ _ _ hB (pack_bounded _ _ _ _ hB hh))
    simp only [pad_length] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide) hL)))
  change (source r s a H A D z k).size≤_
  unfold source
  split
  · apply hs H 2 _ _ (by omega)
    intro j _
    unfold initialWords
    split
    · exact (hb _).1
    · have h := add_bounded (1+2*r) (z 0).1 (z 0).2 1 (by decide) (HistogramPairProxy.bounded U p 0).1 (HistogramPairProxy.bounded U p 0).2
      exact bounded_mono _ (by simpa only [Nat.mul_one] using Nat.pow_le_pow_right (by decide : 1≤26) (by omega : 1+2*r+1≤U+1)) h
  · split
    · apply hs A 14 _ _ (by omega)
      intro j _
      have h (i) : PairBounded (terminalPairs (steps a) z i) B := by
        unfold terminalPairs; split
        · exact hb _
        · exact ⟨(by intro f hf; cases hf),(by intro f hf; cases hf)⟩
      unfold HistogramPairProxy.inputs; split
      · exact (h _).1
      · exact (h _).2
    · split
      · apply hs H 3 _ _ (by omega)
        intro j _; exact (hb _).1
      · have ht : k-(2+steps a)<steps a := by unfold checks at hk; omega
        apply hs (D (k-(2+steps a))) 8 _ _ (by have := hD _ ht; omega)
        intro j _
        cases j with
        | zero => exact constantWord_bounded _ _ _ hB
        | succ j => cases j with
          | zero => exact (hb _).1
          | succ j => cases j with
            | zero => exact (hb _).1
            | succ j => cases j with
              | zero => exact (hb _).1
              | succ j => cases j with
                | zero => exact (hb _).1
                | succ j => cases j with
                  | zero => exact (hb _).1
                  | succ j => cases j with
                    | zero => exact (hb _).1
                    | succ j => cases j with
                      | zero => exact (hb _).1
                      | succ j => intro f hf; cases hf

theorem target_size (r s a U : Nat) (p : Nat → Pair)
    (hW : 1+2*(r+(s+1)*(steps a+steps a))≤U) :
    (target r s a (HistogramPairProxy.proxy U p)).size≤4*sourceBudget U := by
  let z := HistogramPairProxy.proxy U p
  let B := 26^(U+1)
  have hB : 1≤B := Nat.pow_pos (by decide)
  have hb (W j : Nat) (hW : W≤U) : Bounded (add W (z j).1 (z j).2) B := by
    have h := add_bounded W _ _ 1 (by decide) (HistogramPairProxy.bounded U p j).1 (HistogramPairProxy.bounded U p j).2
    exact bounded_mono _ (by simpa only [Nat.mul_one] using Nat.pow_le_pow_right (by decide : 1≤26) (by omega : W+1≤U+1)) h
  have h := EdgeExpansionEncoding.compareWords_size (2^r) (2^((s+1)*(steps a+steps a))) 4 B
    (add (1+2*r) (z 0).1 (z 0).2) (add (1+2*(r+(s+1)*(steps a+steps a))) (z 1).1 (z 1).2) hB
    (hb _ 0 (by omega)) (hb _ 1 hW)
  simp only [add,ripple_length] at h
  have he : 2^((1+2*r+1)+(1+2*(r+(s+1)*(steps a+steps a))+1))≤2^(14*U+2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hh := Nat.le_trans h (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 7 he))
  have hx : 7*2^(14*U+2)*B=4*sourceBudget U := by unfold sourceBudget; rw [Nat.pow_add]; dsimp [B]; ac_rfl
  rw [hx] at hh
  exact hh

theorem template_size (r s a H A U : Nat) (D : Nat → Nat) (p : Nat → Pair)
    (hH : H≤U) (hA : A≤U) (hD : ∀t, t<steps a → D t≤U)
    (hW : 1+2*(r+(s+1)*(steps a+steps a))≤U) :
    (template r s a H A U D p).size≤formulaBudget a U := by
  have hs := SummaryConjunctionCertificates.conjunction_size _ (List.range (checks a)) (sourceBudget U)
    (fun k hk => source_size r s a H A U D p hH hA hD (by omega) k (List.mem_range.mp hk))
  have ht := target_size r s a U p hW
  simp only [List.length_range] at hs
  change (antecedent r s a H A D (HistogramPairProxy.proxy U p)).size≤_ at hs
  simp only [template,implies,Formula.size,formulaBudget]
  omega

theorem rule_symbols (r s a H A U K : Nat) (D : Nat → Nat) (p : Nat → Pair) (hp : Widths r s a H A U D p) (ha : 1≤a)
    (hH : H≤U) (hA : A≤U) (hD : ∀t, t<steps a → D t≤U)
    (hW : 1+2*(r+(s+1)*(steps a+steps a))≤U) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r s a H A U D p hp ha).symbols≤proofBudget a U*K := by
  have hs := template_size r s a H A U D p hH hA hD hW
  have ht := tautology_symbols _ _ _ (template_atoms r s a H A U D p hp) (template_valid r s a H A U D p hp ha) hs
  have hu := useImp_symbols _ _ (templateProof r s a H A U D p hp ha)
  change (templateProof r s a H A U D p hp ha).symbols≤_ at ht
  change (templateRule r s a H A U D p hp ha).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hs
  have hh : (templateRule r s a H A U D p hp ha).symbols≤proofBudget a U := by unfold proofBudget; omega
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded U K p hK hb) _)
    (Nat.mul_le_mul_left K hh)
  simpa only [Nat.mul_comm] using h

def polyBase (a : Nat) := 6*count a+checks a+40
def polyCoefficient (a : Nat) := 2^(2*count a+2*polyBase a+7)
def polyDegree (a : Nat) := 4*count a+76

theorem sourceBudget_polynomial (R : Nat) :
    sourceBudget (1+2*R)≤2^28*(2^R)^38 := by
  have h := GlobalConservationBounds.pow26_affine R 2 2
  rw [show 2*R+2=(1+2*R)+1 by omega] at h
  have hh := Nat.mul_le_mul_left (7*2^(14*(1+2*R))) h
  rw [GlobalConservationBounds.branches_affine] at hh
  have he : 7*(2^14*(2^R)^28)*(2^10*(2^R)^10)=(7*2^24)*(2^R)^38 := by
    rw [show (38:Nat)=28+10 from rfl, show (24:Nat)=14+10 from rfl]
    simp only [Nat.pow_add]
    ac_rfl
  rw [he] at hh
  rw [←GlobalConservationBounds.branches_affine] at hh
  exact Nat.le_trans hh (Nat.mul_le_mul_right _ (by decide : 7*2^24≤2^28))

theorem formulaBudget_polynomial (a R : Nat) :
    formulaBudget a (1+2*R)≤2^(polyBase a)*(2^R)^38 := by
  let P := (2^R)^38
  have hp : 1≤P := Nat.pow_pos (Nat.two_pow_pos R)
  have hs := sourceBudget_polynomial R
  have hb : sourceBudget (1+2*R)+1≤2^29*P := by dsimp [P]; omega
  have hf : formulaBudget a (1+2*R)≤(checks a+7)*(sourceBudget (1+2*R)+1) := by
    unfold formulaBudget
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  have hn : checks a+7≤2^(checks a+7) := Nat.le_of_lt (Nat.lt_two_pow_self (n := checks a+7))
  have hm := Nat.le_trans hf (Nat.mul_le_mul hn hb)
  have he : 2^(checks a+7)*(2^29*P)=2^(checks a+36)*P := by
    rw [show checks a+36=(checks a+7)+29 by omega]
    simp only [Nat.pow_add]
    ac_rfl
  rw [he] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by decide) (by unfold polyBase; omega)))

theorem proofBudget_polynomial (a R : Nat) :
    proofBudget a (1+2*R)≤polyCoefficient a*(2^R)^(polyDegree a) := by
  have hV : 3*(2*count a)+2≤2^(polyBase a) := Nat.le_trans
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := 3*(2*count a)+2)))
    (Nat.pow_le_pow_right (by decide) (by unfold polyBase; omega))
  have ht := GlobalConservationBounds.truthCost_polynomial (2*count a*(1+2*R)) (formulaBudget a (1+2*R))
    (2^R) (2*count a) (2*(2*count a)) (polyBase a) 38 (Nat.pow_pos (Nat.two_pow_pos R))
    (Nat.le_of_eq (GlobalConservationBounds.branches_affine R (2*count a))) (formulaBudget_polynomial a R)
    (GlobalConservationBounds.widthVariables_bound R (2*count a) (polyBase a) 38 hV (by decide))
  let C := 2^(2*count a+2*polyBase a+3)
  let P := (2^R)^(polyDegree a)
  have ht' : truthBudget (2*count a*(1+2*R)) (formulaBudget a (1+2*R))≤C*P := by
    simpa only [GlobalConservationBounds.truthCost,truthBudget,C,P,polyDegree,
      show 2*count a+polyBase a+polyBase a+3=2*count a+2*polyBase a+3 by omega,
      show 2*(2*count a)+38+38=4*count a+76 by omega] using ht
  have hf : formulaBudget a (1+2*R)≤C*P := Nat.le_trans (formulaBudget_polynomial a R)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega : polyBase a≤2*count a+2*polyBase a+3))
      (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by unfold polyDegree; omega)))
  have he : polyCoefficient a*(2^R)^(polyDegree a)=16*(C*P) := by
    unfold polyCoefficient C P
    rw [show 2*count a+2*polyBase a+7=(2*count a+2*polyBase a+3)+4 by omega]
    rw [Nat.pow_add 2 (2*count a+2*polyBase a+3) 4]
    rw [Nat.mul_assoc]
    exact Nat.mul_left_comm _ _ _
  rw [he]
  unfold proofBudget
  omega

theorem proveFromSources_symbols (r s a H A R K M : Nat) (D : Nat → Nat) (p : Nat → Pair)
    (hp : Widths r s a H A (1+2*R) D p) (ha : 1≤a)
    (e : ∀k, k∈List.range (checks a) → Proof [] [source r s a H A D p k])
    (hH : H≤1+2*R) (hA : A≤1+2*R) (hD : ∀t, t<steps a → D t≤1+2*R)
    (hW : 1+2*(r+(s+1)*(steps a+steps a))≤1+2*R)
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) (he : ∀k hk, (e k hk).symbols≤M) :
    (proveFromSources r s a H A (1+2*R) D p hp ha e).symbols≤
      (checks a+1)^2*(M+2)+3*(polyCoefficient a*(2^R)^(polyDegree a)*K) := by
  have hr := Nat.le_trans (rule_symbols r s a H A (1+2*R) K D p hp ha hH hA hD hW hK hb)
    (Nat.mul_le_mul_right K (proofBudget_polynomial a R))
  have hc := ClosedConjunction.prove_symbols _ (List.range (checks a)) e M he
  simp only [List.length_range] at hc
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule r s a H A (1+2*R) D p hp ha)
    (ClosedConjunction.prove _ (List.range (checks a)) e)
  exact Nat.le_trans hh (Nat.add_le_add hc (Nat.mul_le_mul_left 3 hr))

end MlkPsim.LK.PoweringAssemblySyntax
