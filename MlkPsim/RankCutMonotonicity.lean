import MlkPsim.RankCutBounds
import MlkPsim.AnnotatedUnfolding

namespace MlkPsim.LK.RankCutMonotonicity
open CarrySave WordArithmetic BalancedCarrySave BalancedSumCertificates RankCutSyntax
variable {n : Nat}

def identity (A : Formula) : Proof [A] [A] := .ax A (by simp) (by simp)
theorem identity_symbols (A : Formula) : (identity A).symbols=2*A.size+1 := by
  simp only [identity,Proof.symbols,ctxSize_cons,ctxSize,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons]
  omega
theorem conjMap_symbols_le {a b c d : Formula} (p : Proof [a] [c]) (q : Proof [b] [d]) :
    (Unfolding.conjMap p q).symbols≤10*(p.symbols+q.symbols) := by
  have hp := p.endSize_le_symbols
  have hq := q.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at hp hq
  rw [Unfolding.conjMap_symbols]
  omega
theorem disjMap_symbols_le {a b c d : Formula} (p : Proof [a] [c]) (q : Proof [b] [d]) :
    (Unfolding.disjMap p q).symbols≤10*(p.symbols+q.symbols) := by
  have hp := p.endSize_le_symbols
  have hq := q.endSize_le_symbols
  simp only [ctxSize_cons,show ctxSize []=0 from rfl] at hp hq
  rw [Unfolding.disjMap_symbols]
  omega

def zero (r k l : Nat) (hkl : k≤l) (F : Fin n → Formula) (i : Fin n) :
    Proof [zeroThreshold r l F i] [zeroThreshold r k F i] :=
  BinaryThresholds.monotone ((1+2*r)+1) k l (add (1+2*r) (zeroPrefix r i.val F).1 (zeroPrefix r i.val F).2) hkl
def one (r k l : Nat) (hkl : k≤l) (F : Fin n → Formula) (i : Fin n) :
    Proof [oneThreshold r l F i] [oneThreshold r k F i] :=
  BinaryThresholds.monotone ((1+2*r)+2) k l (sumWord (1+2*r) (totalZero r F) (PrefixCounterUpdate.counter r i.val F)) hkl
def prove (r k l : Nat) (hkl : k≤l) (F : Fin n → Formula) (i : Fin n) : Proof [family r l F i] [family r k F i] :=
  Unfolding.disjMap (Unfolding.conjMap (identity (.neg (F i))) (zero r k l hkl F i))
    (Unfolding.conjMap (identity (F i)) (one r k l hkl F i))

def zeroCoefficient (r : Nat) := 2*(2^r)^10*26^((1+2*r)+1)*BinaryThresholds.monotonicityBound ((1+2*r)+1)
def oneCoefficient (r : Nat) := 2*(2^r)^10*26^(2*(1+2*r)+3)*BinaryThresholds.monotonicityBound ((1+2*r)+2)
def coefficient (r : Nat) := 100*(zeroCoefficient r+oneCoefficient r+8)

theorem zero_symbols (r k l K : Nat) (hkl : k≤l) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) (i : Fin n) :
    (zero r k l hkl F i).symbols≤zeroCoefficient r*K := by
  let M := (2^r)^10*(2*K)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have hZ := zeroPrefix_bounded r i.val K F hK hF
  have hA := add_bounded (1+2*r) _ _ M hM hZ.1 hZ.2
  have h := BinaryThresholds.monotone_symbols ((1+2*r)+1) k l _ hkl (26^((1+2*r)+1)*M)
    (Nat.mul_pos (Nat.pow_pos (by decide)) hM) hA
  have he : (26^((1+2*r)+1)*M)*BinaryThresholds.monotonicityBound ((1+2*r)+1)=zeroCoefficient r*K := by
    dsimp only [M,zeroCoefficient]
    ac_rfl
  rw [he] at h
  exact h

theorem one_symbols (r k l K : Nat) (hkl : k≤l) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) (i : Fin n) :
    (one r k l hkl F i).symbols≤oneCoefficient r*K := by
  let M := (2^r)^10*(2*K)
  have hM : 1≤M := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (by omega)
  have hS := sumWord_bounded (1+2*r) M (totalZero r F) (PrefixCounterUpdate.counter r i.val F) hM
    (totalZero_bounded r K F hK hF) (onePrefix_bounded r i.val K F hK hF)
  have h := BinaryThresholds.monotone_symbols ((1+2*r)+2) k l _ hkl (26^(2*(1+2*r)+3)*M)
    (Nat.mul_pos (Nat.pow_pos (by decide)) hM) hS
  have he : (26^(2*(1+2*r)+3)*M)*BinaryThresholds.monotonicityBound ((1+2*r)+2)=oneCoefficient r*K := by
    dsimp only [M,oneCoefficient]
    ac_rfl
  rw [he] at h
  exact h

theorem prove_symbols (r k l K : Nat) (hkl : k≤l) (F : Fin n → Formula) (hK : 1≤K) (hF : ∀j,(F j).size≤K) (i : Fin n) :
    (prove r k l hkl F i).symbols≤coefficient r*K := by
  have h0 := conjMap_symbols_le (identity (.neg (F i))) (zero r k l hkl F i)
  have h1 := conjMap_symbols_le (identity (F i)) (one r k l hkl F i)
  have h2 := disjMap_symbols_le (Unfolding.conjMap (identity (.neg (F i))) (zero r k l hkl F i))
    (Unfolding.conjMap (identity (F i)) (one r k l hkl F i))
  change (prove r k l hkl F i).symbols≤_ at h2
  have hz := zero_symbols r k l K hkl F hK hF i
  have ho := one_symbols r k l K hkl F hK hF i
  have hi := hF i
  simp only [identity_symbols,Formula.size] at h0 h1
  unfold coefficient
  rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul]
  omega

theorem polynomial : ∃C d : Nat,1≤C ∧ ∀r n k l (hkl : k≤l) K (F : Fin n → Formula),
    1≤K → (∀j,(F j).size≤K) → ∀i,(prove r k l hkl F i).symbols≤C*(2^r)^d*K := by
  have h : DyadicGrowth.Bound (fun r _ => coefficient r) := by
    dsimp only [coefficient,zeroCoefficient,oneCoefficient,BinaryThresholds.monotonicityBound]
    dyadic_growth
  obtain ⟨C,d,hC,h⟩ := DyadicGrowth.polynomial h
  refine ⟨C,d,hC,?_⟩
  intro r n k l hkl K F hK hF i
  exact Nat.le_trans (prove_symbols r k l K hkl F hK hF i)
    (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right K (h r 0))
end MlkPsim.LK.RankCutMonotonicity
