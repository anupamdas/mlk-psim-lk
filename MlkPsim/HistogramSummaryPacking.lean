import MlkPsim.HistogramPoincareCertificates

/-! Exact packing of separate summary words into the bounded-input LK
rules. All padding and block decoding are explicit. -/
namespace MlkPsim.LK.HistogramSummaryPacking
open CarrySave WordArithmetic BoundedMultiplication HistogramPoincareCertificates

def pack (W : Nat) : Nat → (Nat → Word) → Word
  | 0, _ => []
  | n+1, p => pad W (p 0) ++ pack W n (fun k => p (k+1))

theorem pack_length (W n : Nat) (p : Nat → Word) : (pack W n p).length=n*W := by
  induction n generalizing p with
  | zero => simp [pack]
  | succ n ih => simp only [pack,List.length_append,pad_length,ih,Nat.add_mul,Nat.one_mul]; omega

theorem pack_block (W n k : Nat) (p : Nat → Word) (hk : k<n) :
    ((pack W n p).drop (k*W)).take W=pad W (p k) := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
      cases k with
      | zero =>
          simp only [pack,Nat.zero_mul,List.drop_zero]
          rw [List.take_append_of_le_length (by simp)]
          exact List.take_of_length_le (by simp)
      | succ k =>
          simp only [pack]
          have he : (k+1)*W=(pad W (p 0)).length+k*W := by simp [Nat.add_mul,Nat.add_comm]
          rw [he,List.drop_append]
          exact ih k (fun j => p (j+1)) (by omega)

theorem pack_bounded (W n K : Nat) (p : Nat → Word) (hK : 1≤K)
    (hp : ∀i, i<n → Bounded (p i) K) : Bounded (pack W n p) K := by
  induction n generalizing p with
  | zero => simp [pack,Bounded]
  | succ n ih =>
      intro F hF
      rcases List.mem_append.mp hF with h0 | ht
      · exact pad_bounded W (p 0) K hK (hp 0 (by omega)) F h0
      · exact ih (fun i => p (i+1)) (fun i hi => hp (i+1) (by omega)) F ht

theorem pack_pad (W n : Nat) (p : Nat → Word) : pad (n*W) (pack W n p)=pack W n p := by
  have H := pad_self (pack W n p)
  rwa [pack_length] at H

theorem decode_pack (W n k : Nat) (p : Nat → Word) (hk : k<n) (v : Nat → Bool)
    (hp : (p k).length≤W) :
    decode W k ((pack W n p).map (fun F => F.beval v))=value v (p k) := by
  unfold decode
  rw [←List.map_drop,←List.map_take,pack_block W n k p hk,bitsValue_eval,pad_value W (p k) v hp]

theorem bin_index_lt (m : Nat) (i j : Fin m) : m+i.val*m+j.val<blocks m := by
  have h := Nat.mul_le_mul_right m (show i.val+1≤m from i.isLt)
  have hj := j.isLt
  simp only [Nat.add_mul,Nat.one_mul] at h
  unfold blocks
  omega

theorem vertices_pack (m W : Nat) (p : Nat → Word) (v : Nat → Bool)
    (hp : ∀k, k<blocks m → (p k).length≤W) :
    vertices m W ((pack W (blocks m) p).map (fun F => F.beval v))=
      (fun i => value v (p i.val)) := by
  funext i
  have hi : i.val<blocks m := by have := i.isLt; unfold blocks; omega
  exact decode_pack W (blocks m) i.val p hi v (hp i.val hi)

theorem bins_pack (m W : Nat) (p : Nat → Word) (v : Nat → Bool)
    (hp : ∀k, k<blocks m → (p k).length≤W) :
    bins m W ((pack W (blocks m) p).map (fun F => F.beval v))=
      (fun i j => value v (p (m+i.val*m+j.val))) := by
  funext i j
  exact decode_pack W (blocks m) _ p (bin_index_lt m i j) v (hp _ (bin_index_lt m i j))

def prove (m W d a : Nat) (f : Fin m → Nat) (p : Nat → Word) :=
  HistogramPoincareCertificates.prove m W d a f (pack W (blocks m) p)

theorem antecedent_eval (m W d a : Nat) (p : Nat → Word) (v : Nat → Bool)
    (hp : ∀k, k<blocks m → (p k).length≤W) :
    (antecedent m W d a (pack W (blocks m) p)).beval v=true ↔
      Expander.WeightedHistogram.Regular d (fun i : Fin m => value v (p i.val))
        (fun i j => value v (p (m+i.val*m+j.val))) ∧
      Expander.WeightedHistogram.Expands d a (fun i : Fin m => value v (p i.val))
        (fun i j => value v (p (m+i.val*m+j.val))) := by
  rw [HistogramPoincareCertificates.antecedent_eval]
  simp only [pack_pad,vertices_pack m W p v hp,bins_pack m W p v hp]

theorem consequent_eval (m W d a : Nat) (f : Fin m → Nat) (p : Nat → Word) (v : Nat → Bool)
    (hp : ∀k, k<blocks m → (p k).length≤W) :
    (consequent m W d a f (pack W (blocks m) p)).beval v=true ↔
      d*Expander.WeightedHistogram.variance (fun i : Fin m => value v (p i.val)) f≤
        4*a^2*Network.Counting.sum (fun i : Fin m => value v (p i.val))*
          Expander.WeightedHistogram.energy (fun i j : Fin m => value v (p (m+i.val*m+j.val))) f := by
  rw [HistogramPoincareCertificates.consequent_eval]
  simp only [pack_pad,vertices_pack m W p v hp,bins_pack m W p v hp]

theorem prove_symbols_polynomial (m r d a K : Nat) (f : Fin m → Nat) (p : Nat → Word)
    (hK : 1≤K) (hp : ∀k, k<blocks m → Bounded (p k) K) :
    (prove m (1+2*r) d a f p).symbols≤2^(12+3*blocks m)*(2^r)^(6*blocks m)*K :=
  HistogramPoincareCertificates.prove_symbols_polynomial m r d a K f _ hK
    (pack_bounded (1+2*r) (blocks m) K p hK hp)

end MlkPsim.LK.HistogramSummaryPacking
