import MlkPsim.SummaryReencoding

/-! Closed ordinary LK certificates for reencoded short summaries. -/
namespace MlkPsim.LK.ClosedSummaryReencoding
open CarrySave WordArithmetic BoundedMultiplication BalancedCountingCertificates CountingEquality
open SummaryReencoding

def templateProof (L W Q : Nat) (f : Nat → List Bool → Nat) (post : List Bool → Bool)
    (h : ∀v, (target L W Q f post (atoms L)).beval v=true) :
    Proof [] [target L W Q f post (atoms L)] :=
  tautology _ L (target_atoms _ L W Q f post _ (CarrySaveCertificates.word_atoms L 0 L (by omega))) h

def prove (L W Q : Nat) (f : Nat → List Bool → Nat) (post : List Bool → Bool)
    (h : ∀v, (target L W Q f post (atoms L)).beval v=true) (a : Word) : Proof [] [target L W Q f post a] :=
  DAG.castProof rfl
    (by simp only [List.map_cons,List.map_nil,target_subst,ShortSummaryCertificates.atoms_subst,target_pad])
    ((templateProof L W Q f post h).subst (blockSubst L (fun _ => a)))

theorem templateProof_symbols (L W Q : Nat) (f : Nat → List Bool → Nat) (post : List Bool → Bool)
    (h : ∀v, (target L W Q f post (atoms L)).beval v=true) :
    (templateProof L W Q f post h).symbols≤2^15*(2^(L+Q*W))^3 := by
  have ha := CarrySaveCertificates.word_bounded L 0
  have hs := target_size L W Q 1 f post (atoms L) (by decide) ha
  have hs' : (target L W Q f post (atoms L)).size≤64*2^(L+Q*W) := by
    simp only [Nat.mul_one] at hs
    exact Nat.le_trans hs (Nat.mul_le_mul_right _ (by decide))
  have ht := tautology_symbols _ L _
    (target_atoms _ L W Q f post _ (CarrySaveCertificates.word_atoms L 0 L (by omega))) h hs'
  have hl : L+1≤2^L := Nat.lt_two_pow_self
  have hr : 2^L≤2^(L+Q*W) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb := GlobalConservationBounds.truthCost_polynomial L (64*2^(L+Q*W)) (2^(L+Q*W)) 0 1 6 1
    (by simpa using Nat.two_pow_pos (L+Q*W)) (by simpa using hr) (by simp) (by simp; omega)
  exact Nat.le_trans ht hb

theorem prove_symbols (L W Q K : Nat) (f : Nat → List Bool → Nat) (post : List Bool → Bool)
    (h : ∀v, (target L W Q f post (atoms L)).beval v=true) (a : Word) (hK : 1≤K) (ha : Bounded a K) :
    (prove L W Q f post h a).symbols≤2^15*(2^(L+Q*W))^3*K := by
  simp only [prove,DAG.castProof_symbols]
  have ht := templateProof_symbols L W Q f post h
  have H := Nat.le_trans (Proof.subst_symbols_le _ K hK
    (blockSubst_size L K (fun _ => a) hK (fun _ => ha)) _) (Nat.mul_le_mul_left K ht)
  simpa only [Nat.mul_comm,Nat.mul_assoc] using H

end MlkPsim.LK.ClosedSummaryReencoding
