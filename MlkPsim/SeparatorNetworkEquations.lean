import MlkPsim.SeparatorNetwork

namespace MlkPsim.Network.SeparatorNetwork

theorem skip_eq (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^(p+1)*l) (hs : m≤2^p*l) :
    net (p+1) m l ratio hl hlm hm=net p m l ratio hl hlm hs := by
  simp only [net,dif_pos hs]
theorem clip_eq (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^(p+1)*l)
    (hs : ¬m≤2^p*l) (hp : p=0) (hml : m≤2*l) :
    net (p+1) m l ratio hl hlm hm=clipBoth m l ratio hl hlm hml := by
  simp only [net,dif_neg hs,dif_pos hp]
theorem far_eq (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^(p+1)*l)
    (hs : ¬m≤2^p*l) (hp : p≠0) :
    net (p+1) m l ratio hl hlm hm=far m l ratio hl (double_le p m l hs hp)
      (net p m (2*l) ratio (by omega) (double_le p m l hs hp) (doubled_budget p m l hm)) := by
  simp only [net,dif_neg hs,dif_neg hp]
end MlkPsim.Network.SeparatorNetwork
