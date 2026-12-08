import MlkPsim.HistogramSummaryPacking

/-! Syntactic substitution and atom support for the exact summary layout. -/
namespace MlkPsim.LK.SummaryPackingSyntax
open CarrySave WordArithmetic HistogramSummaryPacking BalancedCountingCertificates

theorem pack_subst (σ : Nat → Formula) (W n : Nat) (p : Nat → Word) :
    (pack W n p).map (Formula.subst σ)=pack W n (fun k => (p k).map (Formula.subst σ)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [pack,List.map_append,pad_subst,ih]

theorem pack_atoms (P : Nat → Prop) (W n : Nat) (p : Nat → Word)
    (hp : ∀k, k<n → Atoms P (p k)) : Atoms P (pack W n p) := by
  induction n generalizing p with
  | zero => intro F h; simp [pack] at h
  | succ n ih =>
    intro F hF
    rcases List.mem_append.mp hF with h0 | ht
    · exact pad_allAtoms P W (p 0) (hp 0 (by omega)) F h0
    · exact ih (fun k => p (k+1)) (fun k hk => hp (k+1) (by omega)) F ht

theorem pack_congr (W n : Nat) (p q : Nat → Word) (h : ∀k, k<n → p k=q k) :
    pack W n p=pack W n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => rw [pack,pack,h 0 (by omega),ih _ _ (fun k hk => h (k+1) (by omega))]

theorem formula_subst (σ : Nat → Formula) (L : Nat) (a : Word) (f : List Bool → Bool) :
    (ShortSummaryCertificates.formula L a f).subst σ=
      ShortSummaryCertificates.formula L (a.map (Formula.subst σ)) f := by
  simp only [ShortSummaryCertificates.formula,BoundedMultiplication.select_subst,pad_subst]

def atoms (W k : Nat) : Word := CarrySaveCertificates.word W (k*W)
theorem atoms_length (W k : Nat) : (atoms W k).length=W := CarrySaveCertificates.word_length _ _
theorem atoms_bounded (W k : Nat) : Bounded (atoms W k) 1 := CarrySaveCertificates.word_bounded _ _
theorem atoms_support (W n k : Nat) (hk : k<n) : Atoms (fun i => i<n*W) (atoms W k) := by
  apply CarrySaveCertificates.word_atoms
  have h := Nat.mul_le_mul_right W (show k+1≤n from hk)
  simp only [Nat.add_mul,Nat.one_mul] at h
  omega

theorem atoms_subst (W : Nat) (p : Nat → Word) (k : Nat) (hp : (p k).length=W) :
    (atoms W k).map (Formula.subst (blockSubst W p))=p k := by
  rw [atoms,word_blockSubst,←hp,pad_self]

theorem packed_atoms_subst (W n : Nat) (p : Nat → Word) (hp : ∀k, k<n → (p k).length=W) :
    (pack W n (atoms W)).map (Formula.subst (blockSubst W p))=pack W n p := by
  rw [pack_subst]
  exact pack_congr W n _ _ (fun k hk => atoms_subst W p k (hp k hk))

end MlkPsim.LK.SummaryPackingSyntax
