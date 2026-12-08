import MlkPsim.BinaryCounter
import MlkPsim.WordComparison
import MlkPsim.CarrySaveCertificates
import MlkPsim.LKClosedComposition

/-!
Threshold formulas for the fully constructed binary counter. Threshold-index
monotonicity is certified in ordinary tree-LK by a truth table on the word bits,
then substitution. This is not a certificate of monotonicity in the original
input formulas.
-/
namespace MlkPsim.LK.BinaryThresholds
open CarrySave WordArithmetic

def threshold (w k : Nat) (a : Word) : Formula :=
  if k<2^w then leWord w (constantWord w k) a else .bot

theorem threshold_eval (w k : Nat) (a : Word) (v : Nat → Bool) (ha : a.length≤w) :
    (threshold w k a).beval v=true ↔ k≤value v a := by
  unfold threshold
  split
  · rename_i hk
    exact constant_leWord_eval w k a v hk ha
  · rename_i hk
    have hv := value_lt_pow w a v ha
    constructor
    · intro h; cases h
    · intro h; omega

theorem threshold_size (w k : Nat) (a : Word) (K : Nat) (hK : 1≤K)
    (ha : Bounded a K) : (threshold w k a).size≤(15*w+1)*K := by
  unfold threshold
  split
  · exact leWord_size w _ _ K hK (constantWord_bounded w k K hK) ha
  · change 1≤(15*w+1)*K
    exact Nat.mul_pos (by omega) hK

theorem threshold_atoms (P : Nat → Prop) (w k : Nat) (a : Word)
    (ha : Atoms P a) : (threshold w k a).AllAtoms P := by
  unfold threshold
  split
  · exact leWord_atoms P w _ _ (constantWord_atoms P w k) ha
  · trivial

theorem threshold_subst (σ : Nat → Formula) (w k : Nat) (a : Word) :
    (threshold w k a).subst σ = threshold w k (a.map (Formula.subst σ)) := by
  unfold threshold
  split
  · simp only [leWord_subst,constantWord_subst]
  · rfl

theorem threshold_pad (w k : Nat) (a : Word) :
    threshold w k (pad w a)=threshold w k a := by
  unfold threshold
  split
  · have hp : pad w (constantWord w k)=constantWord w k := by
      simpa only [constantWord_length] using pad_self (constantWord w k)
    have h := leWord_pad w (constantWord w k) a
    simpa only [hp] using h
  · rfl

def inputSubst (a : Word) (i : Nat) : Formula := (a[i]?).getD .bot

theorem word_subst (w : Nat) (a : Word) :
    (CarrySaveCertificates.word w 0).map (Formula.subst (inputSubst a))=pad w a := by
  rw [CarrySaveCertificates.word_subst]
  simp only [inputSubst,Nat.zero_add,pad]

def template (w i j : Nat) : Formula :=
  implies (threshold w j (CarrySaveCertificates.word w 0))
    (threshold w i (CarrySaveCertificates.word w 0))

theorem template_atoms (w i j : Nat) : (template w i j).AllAtoms (fun k => k<w) := by
  have hw := CarrySaveCertificates.word_atoms w 0 w (by omega)
  exact ⟨threshold_atoms _ w j _ hw,threshold_atoms _ w i _ hw⟩

theorem template_eval (w i j : Nat) (hij : i≤j) (v : Nat → Bool) :
    (template w i j).beval v=true := by
  have hi := threshold_eval w i (CarrySaveCertificates.word w 0) v (by simp)
  have hj := threshold_eval w j (CarrySaveCertificates.word w 0) v (by simp)
  simp only [template,implies,Formula.beval,Bool.or_eq_true_iff,Bool.not_eq_true']
  cases h : (threshold w j (CarrySaveCertificates.word w 0)).beval v with
  | false => exact Or.inl rfl
  | true => exact Or.inr (hi.mpr (Nat.le_trans hij (hj.mp h)))

theorem template_size (w i j : Nat) : (template w i j).size≤30*w+4 := by
  have hi := threshold_size w i (CarrySaveCertificates.word w 0) 1 (by decide)
    (CarrySaveCertificates.word_bounded w 0)
  have hj := threshold_size w j (CarrySaveCertificates.word w 0) 1 (by decide)
    (CarrySaveCertificates.word_bounded w 0)
  simp only [template,implies,Formula.size,Nat.mul_one] at hi hj ⊢
  omega

def templateProof (w i j : Nat) (hij : i≤j) : Proof [] [template w i j] :=
  TruthTable.prove (template w i j) w (template_atoms w i j)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact template_eval w i j hij v)

theorem templateProof_symbols (w i j : Nat) (hij : i≤j) :
    (templateProof w i j hij).symbols≤2^w*(90*w+14)*(31*w+6) := by
  have h := TruthTable.prove_symbols (template w i j) w (template_atoms w i j)
    (fun v => by rw [CarrySaveCertificates.beval_agree]; exact template_eval w i j hij v)
  have hs := template_size w i j
  exact Nat.le_trans h (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega)) (by omega))

def monotonicityBound (w : Nat) : Nat :=
  2^w*(90*w+14)*(31*w+6)+285*w+30

def templateMonotone (w i j : Nat) (hij : i≤j) :
    Proof [threshold w j (CarrySaveCertificates.word w 0)]
      [threshold w i (CarrySaveCertificates.word w 0)] :=
  (templateProof w i j hij).openImplication

theorem templateMonotone_symbols (w i j : Nat) (hij : i≤j) :
    (templateMonotone w i j hij).symbols≤monotonicityBound w := by
  have hp := templateProof_symbols w i j hij
  have hi := threshold_size w i (CarrySaveCertificates.word w 0) 1 (by decide)
    (CarrySaveCertificates.word_bounded w 0)
  have hj := threshold_size w j (CarrySaveCertificates.word w 0) 1 (by decide)
    (CarrySaveCertificates.word_bounded w 0)
  simp only [templateMonotone,Proof.openImplication_symbols,monotonicityBound,
    Nat.mul_one] at hi hj ⊢
  omega

theorem templateThreshold_subst (w k : Nat) (a : Word) :
    (threshold w k (CarrySaveCertificates.word w 0)).subst (inputSubst a)=
      threshold w k a := by
  rw [threshold_subst,word_subst,threshold_pad]

/-- Ordinary LK threshold-index monotonicity for arbitrary formula-valued bits. -/
def monotone (w i j : Nat) (a : Word) (hij : i≤j) :
    Proof [threshold w j a] [threshold w i a] :=
  DAG.castProof (by simp only [List.map_cons,List.map_nil,templateThreshold_subst])
    (by simp only [List.map_cons,List.map_nil,templateThreshold_subst])
    ((templateMonotone w i j hij).subst (inputSubst a))

theorem monotone_symbols (w i j : Nat) (a : Word) (hij : i≤j)
    (K : Nat) (hK : 1≤K) (ha : Bounded a K) :
    (monotone w i j a hij).symbols≤K*monotonicityBound w := by
  simp only [monotone,DAG.castProof_symbols]
  exact Nat.le_trans (Proof.subst_symbols_le _ K hK
    (fun i => CarrySaveCertificates.lookup_size a i K hK ha) _)
    (Nat.mul_le_mul_left K (templateMonotone_symbols w i j hij))

def counterWidth (n : Nat) : Nat := BinaryCounter.width n+1

def countThreshold (xs : List Formula) (k : Nat) : Formula :=
  threshold (counterWidth xs.length) k (BinaryCounter.countWord xs)

theorem countThreshold_eval (xs : List Formula) (k : Nat) (v : Nat → Bool) :
    (countThreshold xs k).beval v=true ↔ k≤inputValue v xs := by
  rw [countThreshold,threshold_eval _ _ _ v (by
    rw [BinaryCounter.countWord_length]; exact Nat.le_refl _),BinaryCounter.countWord_value]

theorem countThreshold_atoms (P : Nat → Prop) (xs : List Formula) (k : Nat)
    (h : ∀ F, F∈xs → F.AllAtoms P) : (countThreshold xs k).AllAtoms P :=
  threshold_atoms P _ k _ (BinaryCounter.countWord_allAtoms P xs h)

/-- Actual ordinary-LK monotonicity of the constructed global threshold family. -/
def countMonotone (xs : List Formula) (i j : Nat) (hij : i≤j) :
    Proof [countThreshold xs j] [countThreshold xs i] :=
  monotone (counterWidth xs.length) i j (BinaryCounter.countWord xs) hij

theorem counterWidth_eq (n : Nat) : counterWidth n=2*Nat.log2 (n+1)+4 := by
  rw [counterWidth,BinaryCounter.width_eq]

theorem counterWidth_linear (n : Nat) : counterWidth n≤6*(n+1) := by
  have h := Nat.log2_le_self (n+1)
  rw [counterWidth_eq]
  omega

theorem counterWidth_branches (n : Nat) : 2^(counterWidth n)≤2^4*(n+1)^2 := by
  have hp := Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n+1≠0)) 2
  have he : 2^(counterWidth n)=2^4*(2^Nat.log2 (n+1))^2 := by
    rw [counterWidth_eq,←Nat.pow_mul,←Nat.pow_add]
    congr 1
    omega
  rw [he]
  exact Nat.mul_le_mul_left _ hp

private theorem mul_three_powers (a b c p q r n : Nat) :
    (2^a*n^p)*(2^b*n^q)*(2^c*n^r)=2^(a+b+c)*n^(p+q+r) := by
  simp only [Nat.pow_add]
  ac_rfl

private theorem mul_powers_scale (a b p q n K : Nat) :
    (2^a*n^p*K)*(2^b*n^q)=2^(a+b)*n^(p+q)*K := by
  simp only [Nat.pow_add]
  ac_rfl

private theorem mul_linear_scale (c A n p K : Nat) :
    (c*n)*(A*n^p*K)=(c*A)*n^(p+1)*K := by
  rw [Nat.pow_succ]
  ac_rfl

theorem monotonicityBound_polynomial (n : Nat) :
    monotonicityBound (counterWidth n)≤2^23*(n+1)^4 := by
  have hw := counterWidth_linear n
  have h1 : 90*counterWidth n+14≤2^10*(n+1) := by omega
  have h2 : 31*counterWidth n+6≤2^8*(n+1) := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (counterWidth_branches n) h1) h2
  have he : (2^4*(n+1)^2)*(2^10*(n+1))*(2^8*(n+1))=2^22*(n+1)^4 := by
    simpa only [Nat.pow_one] using mul_three_powers 4 10 8 2 1 1 (n+1)
  rw [he] at hm
  have hp : n+1≤(n+1)^4 := Nat.le_pow (by decide)
  have ho : 285*counterWidth n+30≤2^11*(n+1) := by omega
  have hop := Nat.le_trans ho (Nat.mul_le_mul_left (2^11) hp)
  have hcoef := Nat.mul_le_mul_right ((n+1)^4) (by decide : 2^22+2^11≤2^23)
  unfold monotonicityBound
  omega

theorem countThreshold_size_polynomial (xs : List Formula) (k K : Nat) (hK : 1≤K)
    (h : ∀ a, a∈xs → a.size≤K) :
    (countThreshold xs k).size≤2^37*(xs.length+1)^21*K := by
  have hp : 1≤(xs.length+1)^20 := Nat.pow_pos (by omega)
  have hM : 1≤2^30*(xs.length+1)^20*K :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) hp) hK
  have hs := threshold_size (counterWidth xs.length) k (BinaryCounter.countWord xs)
    (2^30*(xs.length+1)^20*K) hM (BinaryCounter.countWord_bounded_polynomial xs K hK h)
  have hw := counterWidth_linear xs.length
  have hl : 15*counterWidth xs.length+1≤91*(xs.length+1) := by omega
  have hmul := Nat.mul_le_mul_right (2^30*(xs.length+1)^20*K) hl
  have he : (91*(xs.length+1))*(2^30*(xs.length+1)^20*K)=
      (91*2^30)*(xs.length+1)^21*K := mul_linear_scale 91 (2^30) (xs.length+1) 20 K
  rw [he] at hmul
  exact Nat.le_trans hs (Nat.le_trans hmul
    (Nat.mul_le_mul_right K (Nat.mul_le_mul_right ((xs.length+1)^21)
      (by decide : 91*2^30≤2^37))))

/-- Polynomial symbol bound on the actual monotonicity proof tree. -/
theorem countMonotone_symbols_polynomial (xs : List Formula) (i j : Nat) (hij : i≤j)
    (K : Nat) (hK : 1≤K) (h : ∀ a, a∈xs → a.size≤K) :
    (countMonotone xs i j hij).symbols≤2^53*(xs.length+1)^24*K := by
  have hp : 1≤(xs.length+1)^20 := Nat.pow_pos (by omega)
  have hM : 1≤2^30*(xs.length+1)^20*K :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) hp) hK
  have hs := monotone_symbols (counterWidth xs.length) i j (BinaryCounter.countWord xs) hij
    (2^30*(xs.length+1)^20*K) hM (BinaryCounter.countWord_bounded_polynomial xs K hK h)
  have hm := Nat.mul_le_mul_left (2^30*(xs.length+1)^20*K)
    (monotonicityBound_polynomial xs.length)
  have he : (2^30*(xs.length+1)^20*K)*(2^23*(xs.length+1)^4)=
      2^53*(xs.length+1)^24*K := mul_powers_scale 30 23 20 4 (xs.length+1) K
  rw [he] at hm
  exact Nat.le_trans hs hm

end MlkPsim.LK.BinaryThresholds
