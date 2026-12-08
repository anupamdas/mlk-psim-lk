import MlkPsim.TensorExpansionRule

set_option maxRecDepth 4096
namespace MlkPsim.LK.TensorExpansionSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open BalancedCountingCertificates HistogramSummaryPacking
open BoundaryRoundingLayout (four four_bounded zero)

private theorem promote (R c d : Nat) (hc : c≤80) (hd : d≤80) :
    2^c*(2^R)^d≤2^80*(2^R)^80 :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) (Nat.pow_le_pow_right (Nat.two_pow_pos R) hd)
def bitBudget (R : Nat) := 625^2*(2^R)^10
theorem bitBudget_pos (R : Nat) : 1≤bitBudget R := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
theorem proxy_bounds (r u s t : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    let z := HistogramPairProxy.proxy (W r u s t) p
    let hz := proxy_widths r u s t p hp
    (∀k, PairBounded (z k) (bitBudget (R r u s t))) ∧
    PairBounded (outer r u s t z hz) (bitBudget (R r u s t)) ∧
    PairBounded (four (1+2*(r+u+s)) (z 12) (discrepancy r u s t z hz) (discrepancy r u s t z hz) (zero (r+u) s)) (bitBudget (R r u s t)) ∧
    PairBounded (inner r u s t z hz) (bitBudget (R r u s t)) ∧
    PairBounded (column r u s t z hz) (bitBudget (R r u s t)) := by
  let N := 2^R r u s t
  let T := N^10
  let z := HistogramPairProxy.proxy (W r u s t) p
  let hz := proxy_widths r u s t p hp
  have hT : 1≤T := Nat.pow_pos (Nat.two_pow_pos _)
  have lift (x : Pair) (A B : Nat) (hAB : A≤B) (hx : PairBounded x A) : PairBounded x B :=
    ⟨bounded_mono _ hAB hx.1,bounded_mono _ hAB hx.2⟩
  have hzT (k) : PairBounded (z k) T := lift _ 1 T hT (HistogramPairProxy.bounded (W r u s t) p k)
  have rep (a j k : Nat) (hj : j≤R r u s t) (hw : PairWidth (z k) (1+2*a)) :
      PairBounded (PortReplicationCertificates.repeated a j (z k) hw) T := by
    have hh := PortReplicationCertificates.repeated_bounded a j 1 (z k) hw (by decide) (HistogramPairProxy.bounded _ _ _)
    exact lift _ _ T (by simpa only [Nat.mul_one] using Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hj) 10) hh
  have hu : u≤R r u s t := by unfold R LazyTensorBoundaryCertificates.height; omega
  have hs : s≤R r u s t := by unfold R LazyTensorBoundaryCertificates.height; omega
  have ht : t≤R r u s t := by unfold R LazyTensorBoundaryCertificates.height; omega
  have hzero : PairBounded (zero (r+u) s) T := by
    have hh := build_bounded_polynomial (r+u+s) (fun _ => Formula.bot) 1 (by decide) (fun _ _ => Nat.le_refl _)
    apply lift _ _ T _ hh
    simpa only [Nat.mul_one] using Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (show r+u+s≤R r u s t by unfold R LazyTensorBoundaryCertificates.height; omega)) 10
  have hd : PairBounded (discrepancy r u s t z hz) T := rep (r+u) s 8 hs (hz 8)
  have hTM : T≤bitBudget (R r u s t) := Nat.le_mul_of_pos_left T (by decide)
  exact ⟨fun k => lift _ T _ hTM (hzT k),lift _ T _ hTM (rep (r+s) u 4 hu (hz 4)),
    four_bounded _ T _ _ _ _ hT (hzT 12) hd hd hzero,
    lift _ T _ hTM (rep (r+(u+t)) s 11 hs (hz 11)),lift _ T _ hTM (rep (r+(u+s)) t 12 ht (hz 12))⟩

theorem pair_child_size (R n : Nat) (hn : n≤1+2*R) (p q : Pair)
    (hp : PairBounded p (bitBudget R)) (hq : PairBounded q (bitBudget R)) :
    (pairEq n p q).size≤2^80*(2^R)^80 ∧ (pairLe n p q).size≤2^80*(2^R)^80 := by
  have hD : bitBudget R≤2^20*(2^R)^10 := Nat.mul_le_mul_right _ (by decide)
  have he := pairEq_size n (bitBudget R) p q (bitBudget_pos R) hp hq
  have hl := pairLe_size n (bitBudget R) p q (bitBudget_pos R) hp hq
  have ec : (10*(n+1)+1)*26^(n+1)≤InnerMismatchSyntax.leBudget (1+2*R) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have lc : (15*(n+1)+1)*26^(n+1)≤InnerMismatchSyntax.leBudget (1+2*R) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := Nat.mul_le_mul (InnerMismatchSyntax.leBudget_polynomial R) hD
  have heq : (2^17*(2^R)^11)*(2^20*(2^R)^10)=2^37*(2^R)^21 := by
    rw [show (2^37:Nat)=2^17*2^20 by decide,show (2^R)^21=(2^R)^11*(2^R)^10 by rw [←Nat.pow_add]]; ac_rfl
  rw [heq] at hc
  constructor
  · exact Nat.le_trans (Nat.le_trans (by simpa only [Nat.mul_assoc] using he) (Nat.le_trans (Nat.mul_le_mul_right _ ec) hc)) (promote R 37 21 (by decide) (by decide))
  · exact Nat.le_trans (Nat.le_trans (by simpa only [Nat.mul_assoc] using hl) (Nat.le_trans (Nat.mul_le_mul_right _ lc) hc)) (promote R 37 21 (by decide) (by decide))

theorem select_child_size (R A B : Nat) (hA : A≤1+2*R) (hB : B≤1+2*R) (p q : Pair)
    (hp : PairBounded p (bitBudget R)) (hq : PairBounded q (bitBudget R)) (f : List Bool → Bool) :
    (BoundedMultiplication.select (add A p.1 p.2++add B q.1 q.2) f).size≤2^80*(2^R)^80 := by
  let D := bitBudget R
  let U := 1+2*R
  have hD : 1≤D := bitBudget_pos R
  have ha := add_bounded A p.1 p.2 D hD hp.1 hp.2
  have hb := add_bounded B q.1 q.2 D hD hq.1 hq.2
  have ha' : Bounded (add A p.1 p.2) (26^(U+1)*D) :=
    bounded_mono ha (Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb' : Bounded (add B q.1 q.2) (26^(U+1)*D) :=
    bounded_mono hb (Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) (by omega)))
  have hh := BoundedMultiplication.select_size (add A p.1 p.2++add B q.1 q.2) f (26^(U+1)*D)
    (Nat.mul_pos (Nat.pow_pos (by decide)) hD) (by intro F hF; rcases List.mem_append.mp hF with h | h; exact ha' F h; exact hb' F h)
  simp only [List.length_append,add,ripple_length] at hh
  have hpow : 2^((A+1)+(B+1))≤26^(3*U+2) := Nat.le_trans
    (Nat.pow_le_pow_left (by decide : 2≤26) _) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm := Nat.mul_le_mul_right (26^(U+1)*D) (Nat.mul_le_mul_left 7 hpow)
  have he : 7*26^(3*U+2)*(26^(U+1)*D)=7*26^(4*U+3)*D := by
    calc
      _ = 7*(26^(3*U+2)*26^(U+1))*D := by ac_rfl
      _ = _ := by rw [←Nat.pow_add,show 3*U+2+(U+1)=4*U+3 by omega]
  rw [he] at hm
  have h26 : 26^(4*U+3)≤2^35*(2^R)^40 := by
    simpa only [U,show 4*(1+2*R)+3=8*R+7 by omega] using GlobalConservationBounds.pow26_affine R 8 7
  have hbit : D≤2^20*(2^R)^10 := Nat.mul_le_mul_right _ (by decide)
  have hc := Nat.mul_le_mul (Nat.mul_le_mul_left 7 h26) hbit
  have hc' : (7*(2^35*(2^R)^40))*(2^20*(2^R)^10)≤2^58*(2^R)^50 := by
    rw [show (2^R)^50=(2^R)^40*(2^R)^10 by rw [←Nat.pow_add]]
    have heq : (7*(2^35*(2^R)^40))*(2^20*(2^R)^10)=(7*2^35*2^20)*((2^R)^40*(2^R)^10) := by ac_rfl
    rw [heq]; exact Nat.mul_le_mul_right _ (by decide)
  exact Nat.le_trans (Nat.le_trans hh hm) (Nat.le_trans hc (Nat.le_trans hc' (promote R 58 50 (by decide) (by decide))))

theorem template_size (r u s t a b : Nat) (p : Nat → Pair) (hp : Widths r u s t p) :
    (template r u s t a b p hp).size≤2^85*(2^R r u s t)^80 := by
  let z := HistogramPairProxy.proxy (W r u s t) p
  let hz := proxy_widths r u s t p hp
  let D := bitBudget (R r u s t)
  let C := 2^80*(2^R r u s t)^80
  rcases proxy_bounds r u s t p hp with ⟨h0,h1,h2,h3,h4⟩
  have hW : W r u s t=1+2*R r u s t := rfl
  have hnv : 1+2*(r+u)≤W r u s t := by unfold W R LazyTensorBoundaryCertificates.height; omega
  have hcol : 1+2*(r+u+s+2)≤W r u s t := by unfold W R LazyTensorBoundaryCertificates.height; omega
  have hinner : 1+2*(u+t+r)≤W r u s t := by unfold W R LazyTensorBoundaryCertificates.height; omega
  have hm : (TensorMassSyntax.target r u s a (mass z)).size≤C := by
    have hbits (k) : Bounded (HistogramPairProxy.inputs (mass z) k) 1 := by
      have hz1 (j) : PairBounded (mass z j) 1 := by
        unfold mass; split; exact HistogramPairProxy.bounded _ _ _; exact ⟨by simp [Bounded],by simp [Bounded]⟩
      unfold HistogramPairProxy.inputs; split; exact (hz1 _).1; exact (hz1 _).2
    have hh := BoundedMultiplication.select_size
      (pad (22*TensorMassSyntax.U r u s) (pack (TensorMassSyntax.U r u s) 22 (HistogramPairProxy.inputs (mass z))))
      (TensorMassSyntax.post r u s a) 1 (by decide)
      (pad_bounded _ _ _ (by decide) (pack_bounded (TensorMassSyntax.U r u s) 22 1 _ (by decide) (fun k _ => hbits k)))
    change (TensorMassSyntax.target r u s a (mass z)).size≤_ at hh
    simp only [pad_length,Nat.mul_one] at hh
    have hU : TensorMassSyntax.U r u s≤W r u s t := by unfold TensorMassSyntax.U TensorMassSyntax.R W R LazyTensorBoundaryCertificates.height; omega
    have hpw := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.mul_le_mul_left 22 hU))
    have he : 2^(22*W r u s t)=2^22*(2^R r u s t)^44 := GlobalConservationBounds.branches_affine _ 22
    rw [he] at hpw
    have hc : 7*(2^22*(2^R r u s t)^44)≤2^25*(2^R r u s t)^44 := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((2^R r u s t)^44) (by decide : 7*2^22≤2^25)
    exact Nat.le_trans hh (Nat.le_trans hpw (Nat.le_trans hc (promote _ 25 44 (by decide) (by decide))))
  have hsum : (CountingSumInequality.sumLe (W r u s t) (z 14) (z 15) (z 13)).size≤C := by
    have hh := CountingSumInequality.sumLe_size (W r u s t) D _ _ _ (bitBudget_pos _) (h0 14) (h0 15) (h0 13)
    have hc : (15*(W r u s t+2)+1)*26^(2*W r u s t+3)≤2*sumBudget (W r u s t) := by
      unfold sumBudget
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (26^(2*W r u s t+3)) (show 15*(W r u s t+2)+1≤2*(10*(W r u s t+2)+1) by omega)
    have hg := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (GlobalConservationBounds.sumBudget_polynomial (R r u s t)))
      (show D≤2^20*(2^R r u s t)^10 from Nat.mul_le_mul_right _ (by decide))
    have he : (2*(2^31*(2^R r u s t)^21))*(2^20*(2^R r u s t)^10)=2^52*(2^R r u s t)^31 := by
      rw [show (2^52:Nat)=2*2^31*2^20 by decide,show (2^R r u s t)^31=(2^R r u s t)^21*(2^R r u s t)^10 by rw [←Nat.pow_add]]; ac_rfl
    rw [he] at hg
    exact Nat.le_trans (Nat.le_trans (by simpa only [Nat.mul_assoc] using hh) (Nat.mul_le_mul_right D hc))
      (Nat.le_trans hg (promote _ 52 31 (by decide) (by decide)))
  have hs (k) : (source r u s t a b z hz k).size≤C := by
    unfold source
    split
    · exact hm
    · split
      · exact (pair_child_size _ _ hcol _ _ h1 h2).2
      · split
        · exact select_child_size _ _ _ (by simpa only [Nat.add_comm] using hnv) hinner _ _ (h0 8) (h0 11) _
        · split
          · exact hsum
          · split
            · exact (pair_child_size _ _ (Nat.le_refl _) _ _ (h0 14) h3).1
            · exact (pair_child_size _ _ (Nat.le_refl _) _ _ (h0 15) h4).1
  have ht : (target r u s t a b z).size≤C := select_child_size _ _ _ hnv (Nat.le_refl _) _ _ (h0 0) (h0 13) _
  have hc := SummaryConjunctionCertificates.conjunction_size (source r u s t a b z hz) (List.range 6) C (fun k _ => hs k)
  change (antecedent r u s t a b z hz).size≤_ at hc
  simp only [List.length_range] at hc
  have hN : 1≤(2^R r u s t)^80 := Nat.pow_pos (Nat.two_pow_pos _)
  change (implies (antecedent r u s t a b z hz) (target r u s t a b z)).size≤_
  simp only [implies,Formula.size]
  dsimp only [C] at hc ht
  omega

theorem templateRule_symbols (r u s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p) :
    (templateRule r u s t a b ha hb p hp).symbols≤2^250*(2^R r u s t)^224 := by
  let T := R r u s t
  have ht := tautology_symbols _ _ _ (template_atoms r u s t a b p hp) (template_valid r u s t a b ha hb p hp) (template_size r u s t a b p hp)
  have hc := GlobalConservationBounds.truthCost_polynomial (32*(1+2*T)) (2^85*(2^T)^80) (2^T) 32 64 85 80
    (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.le_of_eq (GlobalConservationBounds.branches_affine T 32)) (Nat.le_refl _)
    (GlobalConservationBounds.widthVariables_bound T 32 85 80 (by decide) (by decide))
  have hproof : (templateProof r u s t a b ha hb p hp).symbols≤2^205*(2^T)^224 := Nat.le_trans ht hc
  have hu := useImp_symbols _ _ (templateProof r u s t a b ha hb p hp)
  have hf := template_size r u s t a b p hp
  have hg := Nat.mul_le_mul_left (2^85) (Nat.pow_le_pow_right (Nat.two_pow_pos T) (by decide : 80≤224))
  change (templateRule r u s t a b ha hb p hp).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hf
  change _+1+_+1≤2^85*(2^T)^80 at hf
  change (templateRule r u s t a b ha hb p hp).symbols≤2^250*(2^T)^224
  change 2^85*(2^T)^80≤2^85*(2^T)^224 at hg
  omega
theorem rule_symbols (r u s t a b K : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p)
    (hK : 1≤K) (hB : ∀k, PairBounded (p k) K) :
    (rule r u s t a b ha hb p hp).symbols≤2^250*(2^R r u s t)^224*K := by
  simp only [rule,DAG.castProof_symbols]
  have hh := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded (W r u s t) K p hK hB) _)
    (Nat.mul_le_mul_left K (templateRule_symbols r u s t a b ha hb p hp))
  simpa only [Nat.mul_comm] using hh
theorem proveFromSources_symbols (r u s t a b K M : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r u s t p)
    (hs : ∀k, k∈List.range 6 → Proof [] [source r u s t a b p hp k]) (hK : 1≤K)
    (hB : ∀k, PairBounded (p k) K) (hM : ∀k hk, (hs k hk).symbols≤M) :
    (proveFromSources r u s t a b ha hb p hp hs).symbols≤49*(M+2)+3*(2^250*(2^R r u s t)^224*K) := by
  have hr := rule_symbols r u s t a b K ha hb p hp hK hB
  have hc := ClosedConjunction.prove_symbols _ (List.range 6) hs M hM
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule r u s t a b ha hb p hp) (ClosedConjunction.prove _ _ hs)
  simp only [List.length_range] at hc
  change (proveFromSources r u s t a b ha hb p hp hs).symbols≤_ at hh
  omega
end MlkPsim.LK.TensorExpansionSyntax
