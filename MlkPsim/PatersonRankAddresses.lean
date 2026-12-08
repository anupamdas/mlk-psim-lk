import MlkPsim.PatersonInvariantFine

namespace MlkPsim.Network.Paterson.RankIntervals

def address (r d p j : Nat) (c : Bool) :=
  let a := d-j+1
  let q := p/2^(j-1)
  if c then q*treeSize r a else (q+1)*treeSize r a

theorem parent_quotient (p j : Nat) (hj : 2≤j) : (p/2)/2^(j-2)=p/2^(j-1) := by
  rw [Nat.div_div_eq_div_mul]
  have he : 2*2^(j-2)=2^(j-1) := by rw [show j-1=(j-2)+1 by omega,Nat.pow_succ']
  rw [he]

theorem child_quotient (p b j : Nat) (hb : b<2) (hj : 1≤j) : (2*p+b)/2^j=p/2^(j-1) := by
  have h0 : (2*p+b)/2=p := by omega
  have he : 2^j=2*2^(j-1) := by simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hj] using (Nat.pow_succ' (m:=2) (n:=j-1))
  rw [he,←Nat.div_div_eq_div_mul,h0]

theorem address_parent (r d p j : Nat) (hj : 2≤j) (hjd : j≤d) (c : Bool) :
    address r (d-1) (p/2) (j-1) c=address r d p j c := by
  unfold address
  have ha : (d-1)-(j-1)+1=d-j+1 := by omega
  have he : j-1-1=j-2 := by omega
  rw [ha,he,parent_quotient p j hj]

theorem address_child (r d p j b : Nat) (hj : 1≤j) (hb : b<2) (c : Bool) :
    address r (d+1) (2*p+b) (j+1) c=address r d p j c := by
  unfold address
  rw [show (d+1)-(j+1)+1=d-j+1 by omega,show j+1-1=j by omega,child_quotient p b j hb hj]
end MlkPsim.Network.Paterson.RankIntervals

namespace MlkPsim.LK.PatersonRankInvariant
open Network Network.Paterson

theorem cutIndex_address (r t : Nat) (b : Fin (stageEnumeration r t).values.length) (j : Nat) (h : eligible r t b j) (c : Bool) :
    cutIndex r t b j h c=RankIntervals.address r (tagLevel ((stageEnumeration r t).read b)-1)
      (tagPosition ((stageEnumeration r t).read b)) j c := by
  unfold cutIndex RankIntervals.address RankIntervals.lower RankIntervals.upper RankIntervals.ancestor
  dsimp only
  have h0 := h.2.1
  have h1 := h.2.2
  have he : tagLevel ((stageEnumeration r t).read b)-1-(tagLevel ((stageEnumeration r t).read b)-1-j+1)=j-1 := by omega
  rw [he]
end MlkPsim.LK.PatersonRankInvariant
