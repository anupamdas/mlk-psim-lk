import MlkPsim.BoundaryPerturbationRule
import MlkPsim.InnerMismatchPolynomial

namespace MlkPsim.LK.BoundaryPerturbationRule
open CarrySave BalancedCarrySave CountingEquality BalancedCountingCertificates
open BoundaryRoundingLayout (four_bounded zero)

def bitBudget (r s : Nat) := 625^2*(2^(r+s+2))^10
def childBudget (r s : Nat) := 2^37*(2^(r+s+2))^21

theorem bitBudget_pos (r s : Nat) : 1≤bitBudget r s := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))
theorem proxy_bounded (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (∀k, PairBounded (HistogramPairProxy.proxy (W r s) p k) (bitBudget r s)) ∧
    PairBounded (packed r s (HistogramPairProxy.proxy (W r s) p)) (bitBudget r s) ∧
    PairBounded (rep r s (HistogramPairProxy.proxy (W r s) p) (proxy_widths r s p hp)) (bitBudget r s) ∧
    PairBounded (rebuilt r s (HistogramPairProxy.proxy (W r s) p) (proxy_widths r s p hp)) (bitBudget r s) := by
  let T := (2^(r+s+2))^10
  have hT : 1≤T := Nat.pow_pos (Nat.two_pow_pos _)
  have lift (x : Pair) (B C : Nat) (hBC : B≤C) (hx : PairBounded x B) : PairBounded x C :=
    ⟨bounded_mono _ hBC hx.1,bounded_mono _ hBC hx.2⟩
  have hz (k) := lift _ 1 T hT (HistogramPairProxy.bounded (W r s) p k)
  have hzero : PairBounded (zero r s) T := by
    have h := build_bounded_polynomial (r+s) (fun _ => Formula.bot) 1 (by decide) (fun _ _ => Nat.le_refl _)
    simp only [Nat.mul_one] at h
    exact lift _ _ T (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 10) h
  have hr : PairBounded (rep r s (HistogramPairProxy.proxy (W r s) p) (proxy_widths r s p hp)) T := by
    have h := PortReplicationCertificates.repeated_bounded r s 1 _ (proxy_widths r s p hp 6)
      (by decide) (HistogramPairProxy.bounded _ _ _)
    simp only [Nat.mul_one] at h
    exact lift _ _ T (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 10) h
  have hTM : T≤bitBudget r s := Nat.le_mul_of_pos_left T (by decide)
  exact ⟨fun k => lift _ T _ hTM (hz k),four_bounded _ T _ _ _ _ hT (hz 3) (hz 4) (hz 5) hzero,
    lift _ T _ hTM hr,four_bounded _ T _ _ _ _ hT (hz 3) hr hr hzero⟩

theorem child_size (r s n : Nat) (hn : n≤W r s) (p q : Pair)
    (hp : PairBounded p (bitBudget r s)) (hq : PairBounded q (bitBudget r s)) :
    (pairEq n p q).size≤childBudget r s ∧ (pairLe n p q).size≤childBudget r s := by
  let R := r+s+2
  have hb : bitBudget r s≤2^20*(2^R)^10 := Nat.mul_le_mul_right _ (by decide)
  have he := pairEq_size n (bitBudget r s) p q (bitBudget_pos r s) hp hq
  have hl := pairLe_size n (bitBudget r s) p q (bitBudget_pos r s) hp hq
  have ec : (10*(n+1)+1)*26^(n+1)≤InnerMismatchSyntax.leBudget (W r s) := by
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have lc : (15*(n+1)+1)*26^(n+1)≤InnerMismatchSyntax.leBudget (W r s) := by
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := Nat.mul_le_mul (InnerMismatchSyntax.leBudget_polynomial R) hb
  have hprod : (2^17*(2^R)^11)*(2^20*(2^R)^10)=2^37*(2^R)^21 := by
    rw [show (2^37:Nat)=2^17*2^20 by decide,show (2^R)^21=(2^R)^11*(2^R)^10 by rw [←Nat.pow_add]]; ac_rfl
  rw [hprod] at hc
  constructor
  · exact Nat.le_trans (by simpa only [Nat.mul_assoc] using he) (Nat.le_trans (Nat.mul_le_mul_right _ ec) hc)
  · exact Nat.le_trans (by simpa only [Nat.mul_assoc] using hl) (Nat.le_trans (Nat.mul_le_mul_right _ lc) hc)

theorem template_size (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (template r s p hp).size≤2^41*(2^(r+s+2))^21 := by
  let z := HistogramPairProxy.proxy (W r s) p
  let hz := proxy_widths r s p hp
  rcases proxy_bounded r s p hp with ⟨h0,h1,h2,h3⟩
  have hs (k) : (source r s z hz k).size≤childBudget r s := by
    unfold source
    split
    · exact (child_size r s _ (Nat.le_refl _) _ _ (h0 0) (h0 1)).2
    · split
      · exact (child_size r s _ (Nat.le_refl _) _ _ (h0 2) (h0 0)).1
      · split
        · exact (child_size r s _ (Nat.le_refl _) _ _ (h0 1) h1).1
        · split
          · exact (child_size r s _ (by unfold V W; omega) _ _ (h0 4) (h0 5)).1
          · exact (child_size r s _ (by unfold V W; omega) _ _ (h0 4) h2).1
  have ht : (target r s z hz).size≤childBudget r s := (child_size r s _ (Nat.le_refl _) _ _ (h0 2) h3).2
  have hc := SummaryConjunctionCertificates.conjunction_size (source r s z hz) (List.range 5) (childBudget r s) (fun k _ => hs k)
  change (antecedent r s z hz).size≤_ at hc
  simp only [List.length_range] at hc
  have hn : 1≤(2^(r+s+2))^21 := Nat.pow_pos (Nat.two_pow_pos _)
  change (implies (antecedent r s z hz) (target r s z hz)).size≤_
  simp only [implies,Formula.size]
  unfold childBudget at *
  omega

theorem templateRule_symbols (r s : Nat) (p : Nat → Pair) (hp : Widths r s p) :
    (templateRule r s p hp).symbols≤2^106*(2^(r+s+2))^70 := by
  let R := r+s+2
  have ht := tautology_symbols _ _ _ (template_atoms r s p hp) (template_valid r s p hp) (template_size r s p hp)
  have hc := GlobalConservationBounds.truthCost_polynomial (14*(1+2*R)) (2^41*(2^R)^21) (2^R) 14 28 41 21
    (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.le_of_eq (GlobalConservationBounds.branches_affine R 14)) (Nat.le_refl _)
    (GlobalConservationBounds.widthVariables_bound R 14 41 21 (by decide) (by decide))
  have hh : (templateProof r s p hp).symbols≤2^99*(2^R)^70 := Nat.le_trans ht hc
  have hu := useImp_symbols _ _ (templateProof r s p hp)
  have hf := template_size r s p hp
  have hg := Nat.mul_le_mul_left (2^41) (Nat.pow_le_pow_right (Nat.two_pow_pos R) (by decide : 21≤70))
  change (templateRule r s p hp).symbols≤_ at hu
  simp only [template,implies,Formula.size] at hf
  change (templateRule r s p hp).symbols≤2^106*(2^R)^70
  change 2^41*(2^R)^21≤2^41*(2^R)^70 at hg
  change _+1+_+1≤2^41*(2^R)^21 at hf
  omega

theorem rule_symbols (r s K : Nat) (p : Nat → Pair) (hp : Widths r s p)
    (hK : 1≤K) (hB : ∀k, PairBounded (p k) K) :
    (rule r s p hp).symbols≤2^106*(2^(r+s+2))^70*K := by
  simp only [rule,DAG.castProof_symbols]
  have hh := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (HistogramPairProxy.substitution_bounded (W r s) K p hK hB) _)
    (Nat.mul_le_mul_left K (templateRule_symbols r s p hp))
  simpa only [Nat.mul_comm] using hh
theorem proveFromSources_symbols (r s K M : Nat) (p : Nat → Pair) (hp : Widths r s p)
    (hs : ∀k, k∈List.range 5 → Proof [] [source r s p hp k])
    (hK : 1≤K) (hB : ∀k, PairBounded (p k) K) (hM : ∀k hk, (hs k hk).symbols≤M) :
    (proveFromSources r s p hp hs).symbols≤36*(M+2)+3*(2^106*(2^(r+s+2))^70*K) := by
  have hr := rule_symbols r s K p hp hK hB
  have hc := ClosedConjunction.prove_symbols _ (List.range 5) hs M hM
  have hh := SumEqualityWidth.applyClosed_symbols_le (rule r s p hp) (ClosedConjunction.prove _ _ hs)
  simp only [List.length_range] at hc
  change (proveFromSources r s p hp hs).symbols≤_ at hh
  omega

end MlkPsim.LK.BoundaryPerturbationRule
