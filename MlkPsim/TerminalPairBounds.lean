import MlkPsim.TerminalPairAssembly

namespace MlkPsim.LK.TerminalPairAssembly
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramSummaryPacking

def sourceBudget (U : Nat) := (sumBudget U+eqBudget U+7*2^(4*U))*(2^U)^10
def formulaBudget (U : Nat) := 6*(sourceBudget U+1)+7*2^(14*U)+2
def proofBudget (U : Nat) := truthBudget (14*U) (formulaBudget U)+12*formulaBudget U

theorem source_size (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p)
    (hE : E≤U) (hF : F≤U) (hH : H≤U) (k : Nat) :
    (source r q E F H U (HistogramPairProxy.proxy U p) (proxy_widths r q E F H U p hp) k).size≤sourceBudget U := by
  let z := HistogramPairProxy.proxy U p
  let hz := proxy_widths r q E F H U p hp
  let D := (2^U)^10
  have hD : 1≤D := Nat.pow_pos (Nat.two_pow_pos U)
  have hb (j) : PairBounded (z j) D :=
    ⟨bounded_mono _ hD (HistogramPairProxy.bounded U p j).1,bounded_mono _ hD (HistogramPairProxy.bounded U p j).2⟩
  have he (j) : PairBounded ((z j).1,[]) D := ⟨(hb j).1,by intro f hf; cases hf⟩
  have hq : q≤U := by have := hp.zero; omega
  have hr : (r+q)+q≤U := by have := hp.zero; omega
  have hrep (a : Nat) (b : Pair) (hw : PairWidth b (1+2*a)) (hb : PairBounded b 1) :
      PairBounded (PortReplicationCertificates.repeated a q b hw) D := by
    have hh := PortReplicationCertificates.repeated_bounded a q 1 b hw (by decide) hb
    have hd : (2^q)^10≤D := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hq) 10
    exact ⟨bounded_mono _ (by simpa using hd) hh.1,bounded_mono _ (by simpa using hd) hh.2⟩
  have hz0 : PairBounded (zero r q) D := by
    have hh := build_bounded_polynomial ((r+q)+q) (fun _ => Formula.bot) 1 (by decide) (by intro i hi; exact Nat.le_refl 1)
    have hd : (2^((r+q)+q))^10≤D := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hr) 10
    exact ⟨bounded_mono _ (by simpa using hd) hh.1,bounded_mono _ (by simpa using hd) hh.2⟩
  have heq (V : Nat) (hV : V≤U) (a b : Pair) (ha : PairBounded a D) (hb : PairBounded b D) :
      (pairEq V a b).size≤eqBudget U*D := by
    have hh := pairEq_size V D a b hD ha hb
    have hm := Nat.mul_le_mul (show 10*(V+1)+1≤10*(U+1)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : V+1≤U+1))
    exact Nat.le_trans (by simpa only [eqBudget,Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hm)
  have hs : (BalancedSumCertificates.sumEq E (z 1) ((z 3).1,[]) (z 5) (zero r q)).size≤sumBudget U*D := by
    have hh := BalancedSumCertificates.sumEq_size E D _ _ _ _ hD (hb 1) (he 3) (hb 5) hz0
    have hm := Nat.mul_le_mul (show 10*(E+2)+1≤10*(U+2)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : 2*E+3≤2*U+3))
    exact Nat.le_trans (by simpa only [sumBudget,Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hm)
  have hv : (variance r H z).size≤7*2^(4*U)*D := by
    have hbv (j) : Bounded (varianceWords r H z j) D := by
      cases j with
      | zero => exact constantWord_bounded _ _ _ hD
      | succ j => cases j with
        | zero => exact (hb 2).1
        | succ j => cases j with
          | zero => exact (hb 3).1
          | succ j => exact (hb 4).1
    have hh := BoundedMultiplication.select_size (pad (4*H) (pack H 4 (varianceWords r H z))) (MomentVarianceCertificates.post H) D hD
      (pad_bounded _ _ _ hD (pack_bounded _ _ _ _ hD (fun j _ => hbv j)))
    simp only [pad_length] at hh
    exact Nat.le_trans hh (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide) (by omega : 4*H≤4*U))))
  change (source r q E F H U z hz k).size≤_
  unfold source
  split
  · unfold sourceBudget; rw [Nat.add_mul,Nat.add_mul]; dsimp only [D] at *; omega
  · split
    · have hh := heq F hF _ _ (he 2) (hrep r (z 0) hz.base (HistogramPairProxy.bounded U p 0))
      unfold sourceBudget; rw [Nat.add_mul,Nat.add_mul]; dsimp only [D] at *; omega
    · split
      · unfold sourceBudget; rw [Nat.add_mul,Nat.add_mul]; dsimp only [D] at *; omega
      · split
        · have hh := heq (1+2*(r+q)) (by have := hp.rep; omega) _ _ (hb 6) (hrep r (z 0) hz.base (HistogramPairProxy.bounded U p 0))
          unfold sourceBudget; rw [Nat.add_mul,Nat.add_mul]; dsimp only [D] at *; omega
        · have hh := heq (1+2*((r+q)+q)) (by have := hp.zero; omega) _ _ (hb 5) (hrep (r+q) (z 6) hz.middle (HistogramPairProxy.bounded U p 6))
          unfold sourceBudget; rw [Nat.add_mul,Nat.add_mul]; dsimp only [D] at *; omega

theorem template_size (r q E F H U : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p)
    (hE : E≤U) (hF : F≤U) (hH : H≤U) : (template r q E F H U p hp).size≤formulaBudget U := by
  let z := HistogramPairProxy.proxy U p
  let hz := proxy_widths r q E F H U p hp
  have hs := SummaryConjunctionCertificates.conjunction_size (source r q E F H U z hz) (List.range 5) (sourceBudget U)
    (fun k _ => source_size r q E F H U p hp hE hF hH k)
  have hb (k) : Bounded (HistogramPairProxy.inputs z k) 1 := by
    unfold HistogramPairProxy.inputs; split
    · exact (HistogramPairProxy.bounded U p _).1
    · exact (HistogramPairProxy.bounded U p _).2
  have ht := BoundedMultiplication.select_size (pad (14*U) (pack U 14 (HistogramPairProxy.inputs z))) (post r q U) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (pack_bounded _ _ _ _ (by decide) (fun k _ => hb k)))
  simp only [pad_length,Nat.mul_one,List.length_range] at ht hs
  change (antecedent r q E F H U z hz).size≤_ at hs
  change (target r q U z).size≤_ at ht
  dsimp only [z,hz] at hs ht
  simp only [template,implies,Formula.size]
  unfold formulaBudget
  omega

theorem rule_symbols (r q E F H U K : Nat) (p : Nat → Pair) (hp : Widths r q E F H U p)
    (hE : E≤U) (hF : F≤U) (hH : H≤U) (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) :
    (rule r q E F H U p hp).symbols≤proofBudget U*K := by
  have hs := template_size r q E F H U p hp hE hF hH
  have ht := tautology_symbols _ _ _ (template_atoms r q E F H U p hp) (template_valid r q E F H U p hp) hs
  have hu := useImp_symbols _ _ (templateProof r q E F H U p hp)
  change (templateProof r q E F H U p hp).symbols≤_ at ht
  change (templateRule r q E F H U p hp).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hs
  have hh : (templateRule r q E F H U p hp).symbols≤proofBudget U := by unfold proofBudget; omega
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded U K p hK hb) _)
    (Nat.mul_le_mul_left K hh)
  simpa only [Nat.mul_comm] using h

theorem sourceBudget_polynomial (R : Nat) : sourceBudget (1+2*R)≤2^43*(2^R)^41 := by
  let n := 2^R
  have hn : 1≤n := Nat.two_pow_pos R
  have hs := GlobalConservationBounds.sumBudget_polynomial R
  have he := Nat.le_trans (GlobalConservationBounds.eqBudget_polynomial R)
    (Nat.mul_le_mul_left (2^16) (Nat.pow_le_pow_right hn (by decide : 11≤21)))
  have hp : 2^(4*(1+2*R))=2^4*n^8 := GlobalConservationBounds.branches_affine R 4
  have h8 : n^8≤n^21 := Nat.pow_le_pow_right hn (by decide)
  have hbase : sumBudget (1+2*R)+eqBudget (1+2*R)+7*2^(4*(1+2*R))≤2^33*n^21 := by
    rw [hp]
    change sumBudget (1+2*R)≤2^31*n^21 at hs
    change eqBudget (1+2*R)≤2^16*n^21 at he
    omega
  have hd : (2^(1+2*R))^10=2^10*n^20 := by
    rw [←Nat.pow_mul,show (1+2*R)*10=10+R*20 by omega,Nat.pow_add,Nat.pow_mul]
  have h := Nat.mul_le_mul_right ((2^(1+2*R))^10) hbase
  rw [hd] at h
  have hx : (2^33*n^21)*(2^10*n^20)=2^43*n^41 := by
    rw [show (2^43:Nat)=2^33*2^10 by decide,show n^41=n^21*n^20 by rw [←Nat.pow_add]]
    ac_rfl
  rw [hx] at h
  simpa only [sourceBudget,hd] using h

theorem formulaBudget_polynomial (R : Nat) : formulaBudget (1+2*R)≤2^48*(2^R)^41 := by
  have hs := sourceBudget_polynomial R
  have hp := GlobalConservationBounds.branches_affine R 14
  have hn := Nat.pow_pos (Nat.two_pow_pos R) (n:=41)
  have hm : (2^R)^28≤(2^R)^41 := Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide)
  unfold formulaBudget
  rw [hp]
  simp only [show (2*14:Nat)=28 from rfl]
  omega

theorem proofBudget_polynomial (R : Nat) : proofBudget (1+2*R)≤2^117*(2^R)^110 := by
  have ht := GlobalConservationBounds.truthCost_polynomial (14*(1+2*R)) (formulaBudget (1+2*R))
    (2^R) 14 28 48 41 (Nat.pow_pos (Nat.two_pow_pos R))
    (Nat.le_of_eq (GlobalConservationBounds.branches_affine R 14)) (formulaBudget_polynomial R)
    (GlobalConservationBounds.widthVariables_bound R 14 48 41 (by decide) (by decide))
  have hf := Nat.le_trans (formulaBudget_polynomial R)
    (Nat.mul_le_mul_left (2^48) (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 41≤110)))
  change truthBudget (14*(1+2*R)) (formulaBudget (1+2*R))≤2^113*(2^R)^110 at ht
  unfold proofBudget
  omega

theorem proveFromSources_symbols (r q E F H R K M : Nat) (p : Nat → Pair) (hp : Widths r q E F H (1+2*R) p)
    (hs : ∀k, k∈List.range 5 → Proof [] [source r q E F H (1+2*R) p hp k])
    (hE : E≤1+2*R) (hF : F≤1+2*R) (hH : H≤1+2*R) (hK : 1≤K)
    (hb : ∀k, PairBounded (p k) K) (hM : ∀k hk, (hs k hk).symbols≤M) :
    (proveFromSources r q E F H (1+2*R) p hp hs).symbols≤36*(M+2)+3*(2^117*(2^R)^110*K) := by
  have hr := Nat.le_trans (rule_symbols r q E F H (1+2*R) K p hp hE hF hH hK hb)
    (Nat.mul_le_mul_right K (proofBudget_polynomial R))
  have hc := ClosedConjunction.prove_symbols _ (List.range 5) hs M hM
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule r q E F H (1+2*R) p hp) (ClosedConjunction.prove _ _ hs)
  simp only [List.length_range] at hc
  change (proveFromSources r q E F H (1+2*R) p hp hs).symbols≤_ at hh
  omega

end MlkPsim.LK.TerminalPairAssembly
