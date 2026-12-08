import MlkPsim.ReplacementExpansionRule

set_option maxRecDepth 4096
namespace MlkPsim.LK.ReplacementExpansionSyntax
open CarrySave WordArithmetic BalancedCarrySave CountingEquality PermutationCounting
open BalancedCountingCertificates HistogramSummaryPacking
open BoundaryRoundingLayout (four four_bounded zero)

private theorem promote (R c d : Nat) (hc : c≤80) (hd : d≤80) :
    2^c*(2^R)^d≤2^80*(2^R)^80 :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) (Nat.pow_le_pow_right (Nat.two_pow_pos R) hd)
abbrev bitBudget := TensorExpansionSyntax.bitBudget
theorem proxy_bounds (r s t : Nat) (p : Nat → Pair) (hp : Widths r s t p) :
    let z := HistogramPairProxy.proxy (W r s t) p
    let hz := proxy_widths r s t p hp
    (∀k, PairBounded (z k) (bitBudget (R r s t))) ∧
    PairBounded (four (1+2*(r+s)) (z 12) (z 8) (z 8) (zero (r+s) 0)) (bitBudget (R r s t)) ∧
    PairBounded (merged r s t z) (bitBudget (R r s t)) ∧
    PairBounded (repeated r s t z hz) (bitBudget (R r s t)) := by
  let T := (2^R r s t)^10
  let z := HistogramPairProxy.proxy (W r s t) p
  let hz := proxy_widths r s t p hp
  have hT : 1≤T := Nat.pow_pos (Nat.two_pow_pos _)
  have lift (x : Pair) (A B : Nat) (hAB : A≤B) (hx : PairBounded x A) : PairBounded x B :=
    ⟨bounded_mono _ hAB hx.1,bounded_mono _ hAB hx.2⟩
  have hzT (k) : PairBounded (z k) T := lift _ 1 T hT (HistogramPairProxy.bounded (W r s t) p k)
  have hzero : PairBounded (zero (r+s) 0) T := by
    have hh := build_bounded_polynomial (r+s) (fun _ => Formula.bot) 1 (by decide) (fun _ _ => Nat.le_refl _)
    exact lift _ _ T (by simpa only [Nat.mul_one] using Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (show r+s≤R r s t by unfold R; omega)) 10) hh
  have hr : PairBounded (repeated r s t z hz) T := by
    have hh := PortReplicationCertificates.repeated_bounded (r+s) t 1 (z 12) (hz 12) (by decide) (HistogramPairProxy.bounded _ _ _)
    exact lift _ _ T (by simpa only [Nat.mul_one] using Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (show t≤R r s t by unfold R; omega)) 10) hh
  have hTM : T≤bitBudget (R r s t) := Nat.le_mul_of_pos_left T (by decide)
  have hm := merge_bounded (1+2*(r+s+t)) (z 11) (z 14) T hT (hzT 11) (hzT 14)
  exact ⟨fun k => lift _ T _ hTM (hzT k),four_bounded _ T _ _ _ _ hT (hzT 12) (hzT 8) (hzT 8) hzero,
    lift _ _ _ (Nat.mul_le_mul_right T (by decide : 625≤625^2)) hm,lift _ T _ hTM hr⟩

theorem template_size (r s t a b : Nat) (p : Nat → Pair) (hp : Widths r s t p) :
    (template r s t a b p hp).size≤2^85*(2^R r s t)^80 := by
  let z := HistogramPairProxy.proxy (W r s t) p
  let hz := proxy_widths r s t p hp
  let C := 2^80*(2^R r s t)^80
  rcases proxy_bounds r s t p hp with ⟨h0,h1,h2,h3⟩
  have hnv : 1+2*(r+s)≤W r s t := by dsimp only [W,R]; omega
  have hbig : 1+2*(r+s+t+1)≤W r s t := by dsimp only [W,R]; omega
  have hport : 1+2*(r+s+t)≤W r s t := by dsimp only [W,R]; omega
  have hm : (TensorMassSyntax.target r s s a (mass z)).size≤C := by
    have hbits (k) : Bounded (HistogramPairProxy.inputs (mass z) k) 1 := by
      have hz1 (j) : PairBounded (mass z j) 1 := by
        unfold mass TensorExpansionSyntax.mass
        split
        · exact HistogramPairProxy.bounded _ _ _
        · exact ⟨by simp [Bounded],by simp [Bounded]⟩
      unfold HistogramPairProxy.inputs
      split
      · exact (hz1 _).1
      · exact (hz1 _).2
    have hh := BoundedMultiplication.select_size
      (pad (22*TensorMassSyntax.U r s s) (pack (TensorMassSyntax.U r s s) 22 (HistogramPairProxy.inputs (mass z))))
      (TensorMassSyntax.post r s s a) 1 (by decide)
      (pad_bounded _ _ _ (by decide) (pack_bounded (TensorMassSyntax.U r s s) 22 1 _ (by decide) (fun k _ => hbits k)))
    change (TensorMassSyntax.target r s s a (mass z)).size≤_ at hh
    simp only [pad_length,Nat.mul_one] at hh
    have hU : TensorMassSyntax.U r s s≤W r s t := by unfold TensorMassSyntax.U TensorMassSyntax.R W R; omega
    have hpw := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.mul_le_mul_left 22 hU))
    rw [show 2^(22*W r s t)=2^22*(2^R r s t)^44 from GlobalConservationBounds.branches_affine _ 22] at hpw
    have hc : 7*(2^22*(2^R r s t)^44)≤2^25*(2^R r s t)^44 := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((2^R r s t)^44) (by decide : 7*2^22≤2^25)
    exact Nat.le_trans hh (Nat.le_trans hpw (Nat.le_trans hc (promote _ 25 44 (by decide) (by decide))))
  have hs (k) : (source r s t a b z hz k).size≤C := by
    unfold source
    split
    · exact hm
    · split
      · exact (TensorExpansionSyntax.pair_child_size _ _ (by dsimp only [W,R]; omega) _ _ (h0 4) h1).2
      · split
        · exact TensorExpansionSyntax.select_child_size _ _ _ (by dsimp only [W,R]; omega) (by dsimp only [W,R]; omega) _ _ (h0 8) (h0 11) _
        · split
          · exact (TensorExpansionSyntax.pair_child_size _ _ hbig _ _ (h0 13) h2).1
          · exact (TensorExpansionSyntax.pair_child_size _ _ hport _ _ (h0 14) h3).1
  have ht : (target r s t a b z).size≤C := TensorExpansionSyntax.select_child_size _ _ _ hnv hbig _ _ (h0 0) (h0 13) _
  have hc := SummaryConjunctionCertificates.conjunction_size (source r s t a b z hz) (List.range 5) C (fun k _ => hs k)
  change (antecedent r s t a b z hz).size≤_ at hc
  simp only [List.length_range] at hc
  have hn : 1≤(2^R r s t)^80 := Nat.pow_pos (Nat.two_pow_pos _)
  change (implies (antecedent r s t a b z hz) (target r s t a b z)).size≤_
  simp only [implies,Formula.size]
  dsimp only [C] at hc ht
  omega

theorem templateRule_symbols (r s t a b : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p) :
    (templateRule r s t a b ha hb p hp).symbols≤2^250*(2^R r s t)^224 := by
  let T := R r s t
  have ht := tautology_symbols _ _ _ (template_atoms r s t a b p hp) (template_valid r s t a b ha hb p hp) (template_size r s t a b p hp)
  have hc := GlobalConservationBounds.truthCost_polynomial (32*(1+2*T)) (2^85*(2^T)^80) (2^T) 32 64 85 80
    (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.le_of_eq (GlobalConservationBounds.branches_affine T 32)) (Nat.le_refl _)
    (GlobalConservationBounds.widthVariables_bound T 32 85 80 (by decide) (by decide))
  have hproof : (templateProof r s t a b ha hb p hp).symbols≤2^205*(2^T)^224 := Nat.le_trans ht hc
  have hu := useImp_symbols _ _ (templateProof r s t a b ha hb p hp)
  have hf := template_size r s t a b p hp
  have hg := Nat.mul_le_mul_left (2^85) (Nat.pow_le_pow_right (Nat.two_pow_pos T) (by decide : 80≤224))
  change (templateRule r s t a b ha hb p hp).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hf
  change _+1+_+1≤2^85*(2^T)^80 at hf
  change (templateRule r s t a b ha hb p hp).symbols≤2^250*(2^T)^224
  omega
theorem rule_symbols (r s t a b K : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p)
    (hK : 1≤K) (hB : ∀k, PairBounded (p k) K) : (rule r s t a b ha hb p hp).symbols≤2^250*(2^R r s t)^224*K := by
  simp only [rule,DAG.castProof_symbols]
  have hh := Nat.le_trans (Proof.subst_symbols_le _ K hK (HistogramPairProxy.substitution_bounded (W r s t) K p hK hB) _)
    (Nat.mul_le_mul_left K (templateRule_symbols r s t a b ha hb p hp))
  simpa only [Nat.mul_comm] using hh
theorem proveFromSources_symbols (r s t a b K M : Nat) (ha : 1≤a) (hb : 1≤b) (p : Nat → Pair) (hp : Widths r s t p)
    (hs : ∀k, k∈List.range 5 → Proof [] [source r s t a b p hp k]) (hK : 1≤K) (hB : ∀k, PairBounded (p k) K)
    (hM : ∀k hk, (hs k hk).symbols≤M) :
    (proveFromSources r s t a b ha hb p hp hs).symbols≤36*(M+2)+3*(2^250*(2^R r s t)^224*K) := by
  have hr := rule_symbols r s t a b K ha hb p hp hK hB
  have hc := ClosedConjunction.prove_symbols _ (List.range 5) hs M hM
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule r s t a b ha hb p hp) (ClosedConjunction.prove _ _ hs)
  simp only [List.length_range] at hc
  change (proveFromSources r s t a b ha hb p hp hs).symbols≤_ at hh
  omega
end MlkPsim.LK.ReplacementExpansionSyntax
