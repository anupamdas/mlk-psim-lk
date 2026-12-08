import MlkPsim.TensorMassRule

namespace MlkPsim.LK.TensorMassSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality BalancedCountingCertificates
open HistogramSummaryPacking

def expansionBudget (W : Nat) := 7*2^(2*W+2)*26^(W+1)
def sourceBudget (W : Nat) := (sumBudget W+eqBudget W+expansionBudget W)*(2*(2^W)^10)
def formulaBudget (W : Nat) := 11*(sourceBudget W+1)+7*2^(22*W)+2
def proofBudget (W : Nat) := truthBudget (22*W) (formulaBudget W)+12*formulaBudget W

theorem source_size (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) (k : Nat) :
    (source r u s a (HistogramPairProxy.proxy (U r u s) p) (proxy_widths r u s p hp) k).size≤sourceBudget (U r u s) := by
  let W := U r u s
  let z := HistogramPairProxy.proxy W p
  let hz := proxy_widths r u s p hp
  let D := 2*(2^W)^10
  have hD : 1≤D := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos W))
  have hb (j) : PairBounded (z j) D :=
    ⟨bounded_mono _ hD (HistogramPairProxy.bounded W p j).1,bounded_mono _ hD (HistogramPairProxy.bounded W p j).2⟩
  have hru : r+u≤W := by dsimp [W,U,R]; omega
  have hr : r≤W := by omega
  have hu : u≤W := by omega
  have hbase : 1+2*r≤W := by dsimp [W,U,R]; omega
  have hbig : 1+2*(r+u)≤W := by dsimp [W,U,R]; omega
  have hboundary : 1+2*(r+s)≤W := by dsimp [W,U,R]; omega
  have hc (t : Nat) (ht : t≤W) (F : Formula) (hF : F.size≤2) : PairBounded (constant t F) D := by
    have hh := FiniteCounting.counter_bounded_polynomial t (fun _ => F) 2 (by decide) (fun _ => hF)
    have hm := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) ht) 10)
    exact ⟨bounded_mono _ (by simpa only [D,Nat.mul_comm] using hm) hh.1,
      bounded_mono _ (by simpa only [D,Nat.mul_comm] using hm) hh.2⟩
  have hrep (j : Nat) (hw : PairWidth (z j) (1+2*r)) : PairBounded (PortReplicationCertificates.repeated r u (z j) hw) D := by
    have hh := PortReplicationCertificates.repeated_bounded r u 1 (z j) hw (by decide) (HistogramPairProxy.bounded W p j)
    have hm : (2^u)^10*1≤D := by
      have hh := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1≤2) hu) 10
      dsimp only [D]; omega
    exact ⟨bounded_mono _ hm hh.1,bounded_mono _ hm hh.2⟩
  have heq (V : Nat) (hV : V≤W) (x y : Pair) (hx : PairBounded x D) (hy : PairBounded y D) :
      (pairEq V x y).size≤eqBudget W*D := by
    have hh := pairEq_size V D x y hD hx hy
    have hm := Nat.mul_le_mul (show 10*(V+1)+1≤10*(W+1)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : V+1≤W+1))
    exact Nat.le_trans (by simpa only [eqBudget,Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hm)
  have hsum (V : Nat) (hV : V≤W) (x y q b : Pair)
      (hx : PairBounded x D) (hy : PairBounded y D) (hq : PairBounded q D) (hb : PairBounded b D) :
      (BalancedSumCertificates.sumEq V x y q b).size≤sumBudget W*D := by
    have hh := BalancedSumCertificates.sumEq_size V D x y q b hD hx hy hq hb
    have hm := Nat.mul_le_mul (show 10*(V+2)+1≤10*(W+2)+1 by omega)
      (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : 2*V+3≤2*W+3))
    exact Nat.le_trans (by simpa only [sumBudget,Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hm)
  have hexp (V T : Nat) (hV : V≤W) (hT : T≤W) (x y : Pair) (hx : PairBounded x D) (hy : PairBounded y D) :
      (EdgeExpansionEncoding.pairComparison V T (2^r) (2^s) a x y).size≤expansionBudget W*D := by
    have hmV := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : V+1≤W+1))
    have hmT := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 1≤26) (by omega : T+1≤W+1))
    have hh := EdgeExpansionEncoding.compareWords_size (2^r) (2^s) a (26^(W+1)*D)
      (add V x.1 x.2) (add T y.1 y.2) (Nat.mul_pos (Nat.pow_pos (by decide)) hD)
      (bounded_mono _ hmV (add_bounded V x.1 x.2 D hD hx.1 hx.2))
      (bounded_mono _ hmT (add_bounded T y.1 y.2 D hD hy.1 hy.2))
    simp only [add,ripple_length] at hh
    have hm := Nat.mul_le_mul_right (26^(W+1)*D) (Nat.mul_le_mul_left 7
      (Nat.pow_le_pow_right (by decide : 1≤2) (show V+1+(T+1)≤2*W+2 by omega)))
    exact Nat.le_trans hh (by simpa only [expansionBudget,Nat.mul_assoc] using hm)
  have e0 : eqBudget W*D≤sourceBudget W := by unfold sourceBudget; rw [Nat.add_mul,Nat.add_mul]; dsimp only [D]; omega
  have e1 : sumBudget W*D≤sourceBudget W := by unfold sourceBudget; rw [Nat.add_mul,Nat.add_mul]; dsimp only [D]; omega
  have e2 : expansionBudget W*D≤sourceBudget W := by unfold sourceBudget; rw [Nat.add_mul,Nat.add_mul]; dsimp only [D]; omega
  change (source r u s a z hz k).size≤sourceBudget W
  unfold source
  split
  · exact Nat.le_trans (hexp _ _ hbase hboundary _ _ (hb 2) (hb 4)) e2
  · split
    · exact Nat.le_trans (hexp _ _ hbase hboundary _ _ (hb 3) (hb 5)) e2
    · split
      · exact Nat.le_trans (heq _ hboundary _ _ (hb 4) (hb 5)) e0
      · split
        · exact Nat.le_trans (hsum _ hbase _ _ _ _ (hb 2) (hb 3) (hc r hr _ (by decide)) (hc r hr _ (by decide))) e1
        · split
          · exact Nat.le_trans (hsum _ hbig _ _ _ _ (hb 0) (hb 1) (hc (r+u) hru _ (by decide)) (hc (r+u) hru _ (by decide))) e1
          · split
            · exact Nat.le_trans (heq _ hbig _ _ (hb 6) (hrep 2 (hz 2))) e0
            · split
              · exact Nat.le_trans (heq _ hbig _ _ (hb 7) (hrep 3 (hz 3))) e0
              · split
                · exact Nat.le_trans (hsum _ hbig _ _ _ _ (hb 0) (hb 9) (hb 6) (hb 10)) e1
                · split
                  · exact Nat.le_trans (hsum _ hbig _ _ _ _ (hb 1) (hb 10) (hb 7) (hb 9)) e1
                  · exact Nat.le_trans (hsum _ hbig _ _ _ _ (hb 9) (hb 10) (hb 8) (hc (r+u) hru _ (by decide))) e1

theorem template_size (r u s a : Nat) (p : Nat → Pair) (hp : Widths r u s p) :
    (template r u s a p hp).size≤formulaBudget (U r u s) := by
  let z := HistogramPairProxy.proxy (U r u s) p
  let hz := proxy_widths r u s p hp
  have hs := SummaryConjunctionCertificates.conjunction_size (source r u s a z hz) (List.range 10) (sourceBudget (U r u s))
    (fun k _ => source_size r u s a p hp k)
  have hb (k) : Bounded (HistogramPairProxy.inputs z k) 1 := by
    unfold HistogramPairProxy.inputs; split
    · exact (HistogramPairProxy.bounded (U r u s) p _).1
    · exact (HistogramPairProxy.bounded (U r u s) p _).2
  have ht := BoundedMultiplication.select_size (pad (22*U r u s) (pack (U r u s) 22 (HistogramPairProxy.inputs z))) (post r u s a) 1 (by decide)
    (pad_bounded _ _ _ (by decide) (pack_bounded _ _ _ _ (by decide) (fun k _ => hb k)))
  simp only [pad_length,Nat.mul_one,List.length_range] at ht hs
  change (antecedent r u s a z hz).size≤_ at hs
  change (target r u s a z).size≤_ at ht
  dsimp only [z,hz] at hs ht
  simp only [template,implies,Formula.size]
  unfold formulaBudget
  omega

theorem rule_symbols (r u s a K : Nat) (p : Nat → Pair) (hp : Widths r u s p)
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) : (rule r u s a p hp).symbols≤proofBudget (U r u s)*K := by
  have hs := template_size r u s a p hp
  have ht := tautology_symbols _ _ _ (template_atoms r u s a p hp) (template_valid r u s a p hp) hs
  have hu := useImp_symbols _ _ (templateProof r u s a p hp)
  change (templateProof r u s a p hp).symbols≤_ at ht
  change (templateRule r u s a p hp).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hs
  have hh : (templateRule r u s a p hp).symbols≤proofBudget (U r u s) := by unfold proofBudget; omega
  simp only [rule,DAG.castProof_symbols]
  have h := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded (U r u s) K p hK hb) _)
    (Nat.mul_le_mul_left K hh)
  simpa only [Nat.mul_comm] using h

theorem sourceBudget_polynomial (t : Nat) : sourceBudget (1+2*t)≤2^45*(2^t)^41 := by
  let n := 2^t
  have hn : 1≤n := Nat.two_pow_pos t
  have hs := GlobalConservationBounds.sumBudget_polynomial t
  have he := Nat.le_trans (GlobalConservationBounds.eqBudget_polynomial t)
    (Nat.mul_le_mul_left (2^16) (Nat.pow_le_pow_right hn (by decide : 11≤21)))
  have hp : 2^(2*(1+2*t)+2)=2^4*n^4 := by
    rw [show 2*(1+2*t)+2=4+t*4 by omega,Nat.pow_add,Nat.pow_mul]
  have h26 : 26^((1+2*t)+1)≤2^10*n^10 := by
    simpa only [show (1+2*t)+1=2*t+2 by omega] using GlobalConservationBounds.pow26_affine t 2 2
  have hexp := Nat.mul_le_mul_left (7*2^(2*(1+2*t)+2)) h26
  rw [hp] at hexp
  have hx : 7*(2^4*n^4)*(2^10*n^10)=(7*2^14)*n^14 := by
    rw [show (2^14:Nat)=2^4*2^10 by decide,show n^14=n^4*n^10 by rw [←Nat.pow_add]]; ac_rfl
  rw [hx,←hp] at hexp
  have hm : n^14≤n^21 := Nat.pow_le_pow_right hn (by decide)
  have hbase : sumBudget (1+2*t)+eqBudget (1+2*t)+expansionBudget (1+2*t)≤2^34*n^21 := by
    change sumBudget (1+2*t)≤2^31*n^21 at hs
    change eqBudget (1+2*t)≤2^16*n^21 at he
    change expansionBudget (1+2*t)≤(7*2^14)*n^14 at hexp
    omega
  have hd : 2*(2^(1+2*t))^10=2^11*n^20 := by
    rw [←Nat.pow_mul,show (1+2*t)*10=10+t*20 by omega,Nat.pow_add,Nat.pow_mul]
    rw [show (2^11:Nat)=2*2^10 by decide]; dsimp only [n]; ac_rfl
  have h := Nat.mul_le_mul_right (2*(2^(1+2*t))^10) hbase
  rw [hd] at h
  have hf : (2^34*n^21)*(2^11*n^20)=2^45*n^41 := by
    rw [show (2^45:Nat)=2^34*2^11 by decide,show n^41=n^21*n^20 by rw [←Nat.pow_add]]; ac_rfl
  rw [hf] at h
  simpa only [sourceBudget,hd] using h

theorem formulaBudget_polynomial (t : Nat) : formulaBudget (1+2*t)≤2^50*(2^t)^44 := by
  have hs := Nat.le_trans (sourceBudget_polynomial t)
    (Nat.mul_le_mul_left (2^45) (Nat.pow_le_pow_right (Nat.two_pow_pos t) (by decide : 41≤44)))
  have hp := GlobalConservationBounds.branches_affine t 22
  have hn := Nat.pow_pos (Nat.two_pow_pos t) (n:=44)
  unfold formulaBudget
  rw [hp]
  simp only [show 2*22=44 from rfl]
  omega

theorem proofBudget_polynomial (t : Nat) : proofBudget (1+2*t)≤2^130*(2^t)^132 := by
  have ht := GlobalConservationBounds.truthCost_polynomial (22*(1+2*t)) (formulaBudget (1+2*t))
    (2^t) 22 44 50 44 (Nat.pow_pos (Nat.two_pow_pos t))
    (Nat.le_of_eq (GlobalConservationBounds.branches_affine t 22)) (formulaBudget_polynomial t)
    (GlobalConservationBounds.widthVariables_bound t 22 50 44 (by decide) (by decide))
  have hf := Nat.le_trans (formulaBudget_polynomial t)
    (Nat.mul_le_mul_left (2^50) (Nat.pow_le_pow_right (Nat.two_pow_pos t) (by decide : 44≤132)))
  change truthBudget (22*(1+2*t)) (formulaBudget (1+2*t))≤2^125*(2^t)^132 at ht
  unfold proofBudget
  omega

theorem proveFromSources_symbols (r u s a K M : Nat) (p : Nat → Pair) (hp : Widths r u s p)
    (hs : ∀k, k∈List.range 10 → Proof [] [source r u s a p hp k])
    (hK : 1≤K) (hb : ∀k, PairBounded (p k) K) (hM : ∀k hk, (hs k hk).symbols≤M) :
    (proveFromSources r u s a p hp hs).symbols≤121*(M+2)+3*(2^130*(2^R r u s)^132*K) := by
  have hr := Nat.le_trans (rule_symbols r u s a K p hp hK hb)
    (Nat.mul_le_mul_right K (proofBudget_polynomial (R r u s)))
  have hc := ClosedConjunction.prove_symbols _ (List.range 10) hs M hM
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule r u s a p hp) (ClosedConjunction.prove _ _ hs)
  simp only [List.length_range] at hc
  change (proveFromSources r u s a p hp hs).symbols≤_ at hh
  omega

end MlkPsim.LK.TensorMassSyntax
