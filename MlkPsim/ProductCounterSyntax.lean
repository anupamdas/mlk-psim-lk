import MlkPsim.BlockPaddingCertificates
import MlkPsim.WalkSquaredHistogram

/-! Exact index reassociation and exact local-padding syntax for the product
counter in the canonical even-walk certificate. -/
namespace MlkPsim.LK.ProductCounterSyntax
open CarrySave BalancedCarrySave PermutationCounting BoundaryCountingCertificates Expander Network

theorem counter_cast (a b : Nat) (h : a=b) (f : Family a) :
    counter a f=counter b (fun i => f (Fin.cast (congrArg (fun k => 2^k) h.symm) i)) := by
  cases h
  rfl

theorem encode_assoc (r m n : Nat) (v : Fin (2^r)) (a : Fin (2^m)) (b : Fin (2^n)) :
    Fin.cast (congrArg (fun k => 2^k) (Nat.add_assoc r m n).symm)
      (encode r (m+n) (v,encode m n (a,b)))=encode (r+m) n (encode r m (v,a),b) := by
  apply Fin.ext
  change v.val*2^(m+n)+(a.val*2^n+b.val)=(v.val*2^m+a.val)*2^n+b.val
  rw [Nat.pow_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem products_rows (r q : Nat) (g : RotationGraph (2^r) (2^q)) (S H : Family r) :
    (fun i => WalkReversalCertificates.products r q g S H
      (Fin.cast (congrArg (fun k => 2^k) (Nat.add_assoc r q q).symm) i))=
      CounterTransposeCertificates.rows r (q+q)
        (fun v i => Formula.conj (S (g.neighbor v (decode q q i).1)) (H (g.neighbor v (decode q q i).2))) := by
  funext i
  let p := decode r (q+q) i
  let a := decode q q p.2
  have he : i=encode r (q+q) (p.1,encode q q a) := by simp only [a,encode_decode,p,Prod.eta]
  rw [he,encode_assoc]
  simp only [WalkReversalCertificates.products,CounterTransposeCertificates.rows,decode_encode]
  rfl

theorem product_counter (r s t : Nat) (g : RotationGraph (2^r) (2^s)) (S : Family r) :
    counter ((r+s*t)+s*t) (WalkReversalCertificates.products r (s*t) (WalkMassCertificates.dyadicPower s t g) S S)=
      BlockPaddingCertificates.source r ((s*t)+(s*t)) (fun v => LocalSquaredHistogram.products (s*t) (WalkLabelWords.paths s t g S v)) := by
  rw [counter_cast _ _ (Nat.add_assoc r (s*t) (s*t)),products_rows]
  rfl

def localLeaf (r m B : Nat) (f : Fin (2^r) → Family m) (v : Nat) : WeightedPairSum.Leaf B :=
  ⟨FinitePaddedCounting.counter B (fun i => if hv : v<2^r then f ⟨v,hv⟩ i else .bot),build_width _ _⟩

theorem target_rows (r m b : Nat) (f : Fin (2^r) → Family m) :
    BlockPaddingCertificates.target r m b f=
      WeightedPairSum.build (b+m) r (localLeaf r m (b+m) f) := by
  unfold BlockPaddingCertificates.target BlockPaddingPermutation.localFamily
  rw [←CounterMatrixStructure.rows_flatten]
  apply CounterMatrixStructure.sum_congr
  intro v hv
  apply Subtype.ext
  rw [CounterMatrixStructure.rowLeaf_below _ _ _ v hv]
  apply CounterBlockStructure.build_congr
  intro j hj
  rw [extend_below _ _ hj]
  change extend (f ⟨v,hv⟩) j=extend (fun i => if h : v<2^r then f ⟨v,h⟩ i else .bot) j
  simp only [hv,↓reduceDIte]

def padding (q w : Nat) : Nat := (w+2*w)-(q+q)

theorem padding_add (q w : Nat) (hw : 2+2*q≤w) : padding q w+(q+q)=w+2*w := by
  unfold padding
  omega

theorem target_squared (r q w : Nat) (hw : 2+2*q≤w) (A : Fin (2^r) → Family q) :
    BlockPaddingCertificates.target r (q+q) (padding q w) (fun v => LocalSquaredHistogram.products q (A v))=
      GlobalSquaredHistogram.left r q w A := by
  rw [target_rows,padding_add q w hw]
  apply CounterMatrixStructure.sum_congr
  intro v hv
  apply Subtype.ext
  change FinitePaddedCounting.counter (w+2*w)
    (fun i => if h : v<2^r then LocalSquaredHistogram.products q (A ⟨v,h⟩) i else .bot)=
    LocalSquaredHistogram.left q w (GlobalSquaredHistogram.input r q A v)
  rw [GlobalSquaredHistogram.input_below _ _ _ v hv]
  simp only [hv,↓reduceDIte]
  rfl

end MlkPsim.LK.ProductCounterSyntax
