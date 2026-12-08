import MlkPsim.SeparatorFineBounds

namespace MlkPsim.LK.ClosedSeparator
open Network

def height (m : Nat) := GlobalHalverCertificates.localHeight m
def net (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) := SeparatorNetwork.net p m l ratio hl hlm hm
def coarse (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hq : 1≤ratio)
    (k : Nat) (hk : k≤m) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c (height m) k U]
      [SeparatorCoarseCertificates.bound (height m) m ratio k c (net p m l ratio hl hlm hm) U] :=
  SeparatorCoarseCertificates.prove p (height m) m l ratio hl hlm hm (Nat.le_refl _) (ClosedChoppedHalver.capacity m) hq k hk c U
def fine (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hq : 1≤ratio)
    (k : Nat) (hk : k≤l) (c : Bool) (U : Wires (2*m)) :
    Proof [FiniteNetworkUpper.upper c (height m) k U]
      [SeparatorMerge.error (height m) l ratio (p+1) k c ((net p m l ratio hl hlm hm).run U)] :=
  SeparatorFineCertificates.prove p (height m) m l ratio hl hlm hm (Nat.le_refl _) (ClosedChoppedHalver.capacity m) hq k hk c U
theorem net_depth (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) :
    (net p m l ratio hl hlm hm).depth≤SeparatorNetwork.depthBound p ratio := SeparatorNetwork.net_depth p m l ratio hl hlm hm

theorem coarse_polynomial (p ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) k (hk : k≤m) K c (U : Wires (2*m)),
      1≤K → (∀i,(U i).size+1≤K) → (coarse p m l ratio hl hlm hm hq k hk c U).symbols≤C*m^d*K := by
  obtain ⟨C,d,hC,h⟩ := SeparatorCoarseCertificates.polynomial p ratio hq
  refine ⟨C*4^d,d,Nat.mul_pos hC (Nat.pow_pos (by decide)),?_⟩
  intro m l hl hlm hm k hk K c U hK hU
  have ht := h (height m) m l hl hlm hm (Nat.le_refl _) (ClosedChoppedHalver.capacity m) k hk K c U hK hU
  have hs := Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (ClosedChoppedHalver.width_bound m (show 0<m by omega)) d))
  have he (C m d K : Nat) : C*(4*m)^d*K=(C*4^d)*m^d*K := by rw [Nat.mul_pow]; ac_rfl
  rw [he] at hs
  exact Nat.le_trans ht hs
theorem fine_polynomial (p ratio : Nat) (hq : 1≤ratio) : ∃C d : Nat,1≤C ∧
    ∀m l (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) k (hk : k≤l) K c (U : Wires (2*m)),
      1≤K → (∀i,(U i).size+1≤K) → (fine p m l ratio hl hlm hm hq k hk c U).symbols≤C*m^d*K := by
  obtain ⟨C,d,hC,h⟩ := SeparatorFineCertificates.polynomial p ratio hq
  refine ⟨C*4^d,d,Nat.mul_pos hC (Nat.pow_pos (by decide)),?_⟩
  intro m l hl hlm hm k hk K c U hK hU
  have ht := h (height m) m l hl hlm hm (Nat.le_refl _) (ClosedChoppedHalver.capacity m) k hk K c U hK hU
  have hs := Nat.mul_le_mul_right K (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (ClosedChoppedHalver.width_bound m (show 0<m by omega)) d))
  have he (C m d K : Nat) : C*(4*m)^d*K=(C*4^d)*m^d*K := by rw [Nat.mul_pow]; ac_rfl
  rw [he] at hs
  exact Nat.le_trans ht hs

def inputCount {n : Nat} (c : Bool) (U : Wires n) (v) := Counting.count (fun i => if c then !((U i).beval v) else (U i).beval v)
def badCount {n : Nat} (l : Nat) (c : Bool) (U : Wires n) (v) := Counting.count
  (fun i => if SeparatorMasks.bad l c i then (if c then !((U i).beval v) else (U i).beval v) else false)
theorem masked_upper_eval {n : Nat} (R k l : Nat) (hN : n≤2^R) (c : Bool) (U : Wires n) (v) :
    (EmbeddedMaskCounting.upper R k (SeparatorMasks.bad l c) c U).beval v=true ↔ badCount l c U v≤k := by
  rw [EmbeddedMaskCounting.upper,FiniteHalverCountingCertificates.upper_eval R k hN]
  have he (i) : (MaskedNetworkCounting.selected (SeparatorMasks.bad l c) c U i).beval v=
      if SeparatorMasks.bad l c i then (if c then !((U i).beval v) else (U i).beval v) else false := by
    unfold MaskedNetworkCounting.selected FiniteMaskPartition.selected
    split
    · exact FiniteNetworkUpper.labels_eval c U i v
    · rfl
  simp only [he,badCount]
theorem coarse_eval (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hq : 1≤ratio)
    k (hk : k≤m) c (U : Wires (2*m)) v (hU : inputCount c U v≤k) :
    badCount m c ((net p m l ratio hl hlm hm).run U) v≤k/ratio := by
  have h := ClosedPortHalver.implication_beval (coarse p m l ratio hl hlm hm hq k hk c U) v
    ((FiniteNetworkUpper.upper_eval c (height m) k (ClosedChoppedHalver.capacity m) U v).mpr hU)
  exact (masked_upper_eval (height m) (k/ratio) m (ClosedChoppedHalver.capacity m) c _ v).mp h
theorem fine_eval (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) (hq : 1≤ratio)
    k (hk : k≤l) c (U : Wires (2*m)) v (hU : inputCount c U v≤k) :
    badCount l c ((net p m l ratio hl hlm hm).run U) v≤((p+1)*k)/ratio := by
  have h := ClosedPortHalver.implication_beval (fine p m l ratio hl hlm hm hq k hk c U) v
    ((FiniteNetworkUpper.upper_eval c (height m) k (ClosedChoppedHalver.capacity m) U v).mpr hU)
  exact (masked_upper_eval (height m) (((p+1)*k)/ratio) l (ClosedChoppedHalver.capacity m) c _ v).mp h
end MlkPsim.LK.ClosedSeparator
