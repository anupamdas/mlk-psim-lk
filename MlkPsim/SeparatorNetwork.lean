import MlkPsim.ClosedChoppedHalver

namespace MlkPsim.Network.SeparatorNetwork
open LK Expander.SeedCompletion
attribute [local irreducible] degreeExponent cutoff

def D (ratio : Nat) := LK.ClosedChoppedHalver.depthConstant ratio
def clipped (m l ratio : Nat) (hl : 0<l) (hm : m≤2*l) (c : Bool) : Net m :=
  LK.ClosedChoppedHalver.net l hl ratio (PrefixPadding.inclusion m (2*l) hm) c
def clipBoth (m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2*l) : Net (2*m) :=
  ((LK.AllFinitePortHalver.net m (by omega) ratio).then
    ((clipped m l ratio hl hm true).embed (WireInclusion.interval 0 m (2*m) (by omega)))).then
    ((clipped m l ratio hl hm false).embed (WireInclusion.interval m m (2*m) (by omega)))
theorem clipBoth_depth (m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2*l) :
    (clipBoth m l ratio hl hlm hm).depth≤3*D ratio+2 := by
  have hL := LK.ClosedChoppedHalver.net_depth l hl ratio (PrefixPadding.inclusion m (2*l) hm) true
  have hR := LK.ClosedChoppedHalver.net_depth l hl ratio (PrefixPadding.inclusion m (2*l) hm) false
  simp only [clipBoth,Net.then_depth,Net.embed_depth,LK.AllFinitePortHalver.net_depth]
  change (LK.ClosedFinitePortHalver.degree ratio*LK.ClosedFinitePortHalver.degree ratio)+
    (clipped m l ratio hl hm true).depth+(clipped m l ratio hl hm false).depth≤3*D ratio+2
  change (clipped m l ratio hl hm true).depth≤D ratio+1 at hL
  change (clipped m l ratio hl hm false).depth≤D ratio+1 at hR
  change D ratio+(clipped m l ratio hl hm true).depth+(clipped m l ratio hl hm false).depth≤3*D ratio+2
  omega

def far (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (H : Net (2*m)) : Net (2*m) :=
  (H.then ((LK.AllFinitePortHalver.net l hl ratio).embed (WireInclusion.interval 0 (2*l) (2*m) (by omega)))).then
    ((LK.AllFinitePortHalver.net l hl ratio).embed (WireInclusion.interval (2*m-2*l) (2*l) (2*m) (by omega)))
theorem far_depth (m l ratio : Nat) (hl : 0<l) (hlm : 2*l≤m) (H : Net (2*m)) :
    (far m l ratio hl hlm H).depth=H.depth+2*D ratio := by
  simp only [far,Net.then_depth,Net.embed_depth,LK.AllFinitePortHalver.net_depth]
  change H.depth+D ratio+D ratio=H.depth+2*D ratio
  omega

theorem double_le (p m l : Nat) (hs : ¬m≤2^p*l) (hp : p≠0) : 2*l≤m := by
  have h2 : 2≤2^p := by
    have hh := Nat.pow_le_pow_right (by decide : 1≤2) (show 1≤p by omega)
    simpa only [Nat.pow_one] using hh
  have hh := Nat.mul_le_mul_right l h2
  omega
theorem doubled_budget (p m l : Nat) (hm : m≤2^(p+1)*l) : m≤2^p*(2*l) := by
  have he : 2^(p+1)*l=2^p*(2*l) := by rw [Nat.pow_succ]; ac_rfl
  simpa only [he] using hm

def net (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) : Net (2*m) :=
  match p with
  | 0 => LK.AllFinitePortHalver.net m (by omega) ratio
  | p+1 =>
    if hs : m≤2^p*l then net p m l ratio hl hlm hs
    else if hp : p=0 then clipBoth m l ratio hl hlm (by subst p; simpa only [Nat.zero_add,Nat.pow_one] using hm)
    else far m l ratio hl (double_le p m l hs hp)
      (net p m (2*l) ratio (by omega) (double_le p m l hs hp) (doubled_budget p m l hm))

def depthBound (p ratio : Nat) := (2*p+1)*(D ratio+1)
theorem depthBound_succ (p ratio : Nat) : depthBound p ratio≤depthBound (p+1) ratio :=
  Nat.mul_le_mul_right _ (by omega)
theorem depthBound_step (p ratio : Nat) : depthBound (p+1) ratio=depthBound p ratio+2*D ratio+2 := by
  have hcoef : 2*(p+1)+1=(2*p+1)+2 := by omega
  simp only [depthBound,hcoef,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem net_depth (p m l ratio : Nat) (hl : 0<l) (hlm : l≤m) (hm : m≤2^p*l) :
    (net p m l ratio hl hlm hm).depth≤depthBound p ratio := by
  induction p generalizing m l with
  | zero =>
    simp only [net,LK.AllFinitePortHalver.net_depth]
    change D ratio≤depthBound 0 ratio
    simp only [depthBound,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    omega
  | succ p ih =>
    unfold net
    split
    · exact Nat.le_trans (ih m l hl hlm _) (depthBound_succ p ratio)
    · rename_i hs
      split
      · rename_i hp
        subst p
        have hh := clipBoth_depth m l ratio hl hlm (show m≤2*l by simpa only [Nat.zero_add,Nat.pow_one] using hm)
        change (clipBoth m l ratio hl hlm _).depth≤depthBound 1 ratio
        change (clipBoth m l ratio hl hlm _).depth≤3*(D ratio+1)
        omega
      · rename_i hp
        rw [far_depth,depthBound_step]
        have hh := ih m (2*l) (by omega) (double_le p m l hs hp) (doubled_budget p m l hm)
        omega
end MlkPsim.Network.SeparatorNetwork
