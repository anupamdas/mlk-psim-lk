import MlkPsim.PatersonParentCriticalFragment

namespace MlkPsim.Network.Paterson.RankIntervals

def portChild (d : Nat) (p : Fin (2^d)) (s : Fin 4) (sides : s.val=1 ∨ s.val=2) : Fin (2^(d+1)) :=
  child d p ⟨s.val-1,by rcases sides with h | h <;> omega⟩

theorem portChild_left (d : Nat) (p : Fin (2^d)) (s : Fin 4) (sides : s.val=1 ∨ s.val=2) (h : s.val=1) :
    portChild d p s sides=sibling d p true := by
  apply Fin.ext
  change 2*p.val+(s.val-1)=2*p.val+0
  omega

theorem portChild_right (d : Nat) (p : Fin (2^d)) (s : Fin 4) (sides : s.val=1 ∨ s.val=2) (h : s.val=2) :
    portChild d p s sides=sibling d p false := by
  apply Fin.ext
  change 2*p.val+(s.val-1)=2*p.val+1
  omega

theorem portChild_cut (r d : Nat) (hd : d+1≤r) (p : Fin (2^d)) (s : Fin 4) (sides : s.val=1 ∨ s.val=2) (c : Bool) :
    outerBoundary r (d+1) (portChild d p s sides) c=
      if s.val=(if c then 2 else 1) then midpoint r d p else outerBoundary r d p c := by
  rcases sides with h1 | h2
  · rw [portChild_left d p s _ h1]
    cases c <;> simp only [outerBoundary,h1,Bool.false_eq_true,↓reduceIte,sibling_lower r d hd p,sibling_upper r d hd p,
      show (1:Nat)≠2 from by decide]
  · rw [portChild_right d p s _ h2]
    cases c <;> simp only [outerBoundary,h2,Bool.false_eq_true,↓reduceIte,sibling_lower r d hd p,sibling_upper r d hd p,
      show (2:Nat)≠1 from by decide]

theorem portChild_address (r d : Nat) (hd : d+1≤r) (p : Fin (2^d)) (s : Fin 4) (sides : s.val=1 ∨ s.val=2) (c : Bool) :
    address r (d+1) (portChild d p s sides).val 1 c=
      if s.val=(if c then 2 else 1) then midpoint r d p else outerBoundary r d p c := by
  rw [LK.PatersonRankInvariant.address_one r (d+1) (by omega),portChild_cut r d hd p s sides c]
end MlkPsim.Network.Paterson.RankIntervals

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson Network.DependentParallel

theorem source_bag_index (r t : Nat) (b : Fin (stageEnumeration r t).values.length) (h0 : tagLevel ((stageEnumeration r t).read b)≠0) :
    tagIndex r t (bagTag r t (tagLevel ((stageEnumeration r t).read b)-1) (tag_active _ h0).1
      ⟨tagPosition ((stageEnumeration r t).read b),(tag_active _ h0).2⟩)=b := by
  rw [reconstruct_tag ((stageEnumeration r t).read b) h0]
  exact (stageEnumeration r t).index_read b

theorem parentFragment_reconstruct (r t : Nat) (f : Fin (routingFragments r t).values.length)
    (h0 : tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)≠0) :
    parentFragment r t (tagLevel ((stageEnumeration r t).read ((routingFragments r t).read f).1)-1) (tag_active _ h0).1
      ⟨tagPosition ((stageEnumeration r t).read ((routingFragments r t).read f).1),(tag_active _ h0).2⟩ ((routingFragments r t).read f).2=f := by
  unfold parentFragment
  rw [source_bag_index r t ((routingFragments r t).read f).1 h0]
  exact (routingFragments r t).index_read f
end MlkPsim.LK.PatersonRankInvariant
