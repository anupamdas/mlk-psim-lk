import MlkPsim.RotationBoundary

/-! A two-slot contraction from N vertices to n vertices, for n ≤ N ≤ 2n.
Missing slots carry loops. Every old cut is preserved exactly, and reciprocal
edge expansion loses at most a factor two. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

namespace Contraction

variable {n N d : Nat}

def vertex (hN : N≤2*n) (v : Fin N) : Fin n :=
  if h : v.val<n then ⟨v.val,h⟩ else ⟨v.val-n,by have := v.isLt; omega⟩

def embed (hN : N≤2*n) (p : Fin N × Fin d) : Fin n × Fin (2*d) :=
  (vertex hN p.1, if p.1.val<n then ⟨p.2.val,by have := p.2.isLt; omega⟩
    else ⟨d+p.2.val,by have := p.2.isLt; omega⟩)

def decode (p : Fin n × Fin (2*d)) : Option (Fin N × Fin d) :=
  if ha : p.2.val<d then
    if hv : p.1.val<N then some (⟨p.1.val,hv⟩,⟨p.2.val,ha⟩) else none
  else if hv : n+p.1.val<N then
    some (⟨n+p.1.val,hv⟩,⟨p.2.val-d,by have := p.2.isLt; omega⟩)
  else none

theorem decode_embed (hN : N≤2*n) (p : Fin N × Fin d) :
    decode (embed hN p)=some p := by
  rcases p with ⟨v,a⟩
  by_cases hv : v.val<n
  · simp only [embed,vertex,hv,↓reduceDIte,↓reduceIte,decode,a.isLt,v.isLt]
  · have ha : ¬d+a.val<d := by omega
    have he : n+(v.val-n)=v.val := by omega
    simp only [embed,vertex,hv,↓reduceDIte,↓reduceIte,decode,ha,he,v.isLt,
      Nat.add_sub_cancel_left]

theorem embed_decode (hN : N≤2*n) (p : Fin n × Fin (2*d))
    (q : Fin N × Fin d) (h : decode p=some q) : embed hN q=p := by
  rcases p with ⟨v,a⟩
  unfold decode at h
  split at h
  next ha =>
    split at h
    next hv =>
      cases Option.some.inj h
      simp only [embed,vertex,v.isLt,↓reduceDIte,↓reduceIte]
    next hv => contradiction
  next ha =>
    split at h
    next hv =>
      cases Option.some.inj h
      have hn : ¬n+v.val<n := by omega
      simp only [embed,vertex,hn,↓reduceDIte,↓reduceIte,Nat.add_sub_cancel_left]
      apply Prod.ext
      · apply Fin.ext; rfl
      · apply Fin.ext
        simp only
        change ¬a.val<d at ha
        omega
    next hv => contradiction

theorem embed_injective (hN : N≤2*n) {p q : Fin N × Fin d}
    (h : embed hN p=embed hN q) : p=q := by
  have hh := congrArg (decode (N:=N)) h
  simpa only [decode_embed,Option.some.injEq] using hh

def rotate (g : RotationGraph N d) (hN : N≤2*n) (p : Fin n × Fin (2*d)) :
    Fin n × Fin (2*d) :=
  match decode p with
  | none => p
  | some q => embed hN (g.rotate q)

theorem rotate_embed (g : RotationGraph N d) (hN : N≤2*n) (p : Fin N × Fin d) :
    rotate g hN (embed hN p)=embed hN (g.rotate p) := by
  simp only [rotate,decode_embed]

theorem rotate_involutive (g : RotationGraph N d) (hN : N≤2*n)
    (p : Fin n × Fin (2*d)) : rotate g hN (rotate g hN p)=p := by
  cases hd : decode (N:=N) p with
  | none => simp only [rotate,hd]
  | some q =>
    rw [show rotate g hN p=embed hN (g.rotate q) by simp only [rotate,hd],
      rotate_embed,g.involutive]
    exact embed_decode hN p q hd

theorem sum_decode (hN : N≤2*n) (f : Fin N × Fin d → Nat) :
    portSum (fun p : Fin n × Fin (2*d) => match decode p with
      | none => 0 | some q => f q)=portSum f := by
  have point (p : Fin n × Fin (2*d)) :
      (match decode p with | none => 0 | some q => f q)=
        portSum (fun q => if embed hN q=p then f q else 0) := by
    cases hd : decode (N:=N) p with
    | none =>
      have he (q : Fin N × Fin d) : embed hN q≠p := by
        intro hh
        have hh' := congrArg (decode (N:=N)) hh
        rw [decode_embed,hd] at hh'
        contradiction
      simp only [he,↓reduceIte,portSum,sum_zero]
    | some q =>
      rw [←embed_decode hN p q hd]
      have he (r : Fin N × Fin d) : embed hN r=embed hN q ↔ r=q :=
        ⟨embed_injective hN,fun h => congrArg (embed hN) h⟩
      simp only [he]
      have hh := portSum_single q (f q)
      have hc : portSum (fun r => if r=q then f r else 0)=
          portSum (fun r => if r=q then f q else 0) := by
        apply portSum_congr
        intro r
        split <;> simp_all
      exact (hc.trans hh).symm
  rw [portSum_congr point,portSum_swap]
  apply portSum_congr
  intro q
  have he (p : Fin n × Fin (2*d)) :
      (if embed hN q=p then f q else 0)=(if p=embed hN q then f q else 0) := by
    by_cases h : p=embed hN q
    · simp [h]
    · simp [h,Ne.symm h]
  rw [portSum_congr he]
  exact portSum_single _ _

theorem sum_prefix_le {n N : Nat} (h : n≤N) (f : Fin N → Nat) :
    sum (fun v : Fin n => f ⟨v.val,Nat.lt_of_lt_of_le v.isLt h⟩)≤sum f := by
  induction n generalizing N with
  | zero => simp only [sum,Nat.zero_le]
  | succ n ih =>
    cases N with
    | zero => omega
    | succ N =>
      have hh := ih (show n≤N by omega) (fun v : Fin N => f v.succ)
      exact Nat.add_le_add_left hh (f 0)

theorem count_lift_le (hn : n≤N) (hN : N≤2*n) (S : Fin n → Bool) :
    count S≤count (fun v => S (vertex hN v)) := by
  have hh := sum_prefix_le hn (fun v => bit (S (vertex hN v)))
  have he (v : Fin n) : vertex hN ⟨v.val,Nat.lt_of_lt_of_le v.isLt hn⟩=v := by
    simp only [vertex,v.isLt,↓reduceDIte]
  simpa only [he] using hh

end Contraction

def contract {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n) :
    RotationGraph n (2*d) where
  rotate := Contraction.rotate g hN
  involutive := Contraction.rotate_involutive g hN

theorem contract_boundary {n N d : Nat} (g : RotationGraph N d) (hN : N≤2*n)
    (S : Fin n → Bool) :
    boundary (g.contract hN) S=boundary g (fun v => S (Contraction.vertex hN v)) := by
  unfold boundary
  have point (p : Fin n × Fin (2*d)) :
      bit (S p.1 && !(S ((g.contract hN).neighbor p.1 p.2)))=
        match Contraction.decode p with
        | none => 0
        | some q => bit (S (Contraction.vertex hN q.1) &&
            !(S (Contraction.vertex hN (g.neighbor q.1 q.2)))) := by
    cases hd : Contraction.decode (N:=N) p with
    | none =>
      simp only [neighbor,contract,Contraction.rotate,Prod.eta,hd,
        Bool.and_not_self,bit,Bool.false_eq_true,↓reduceIte]
    | some q =>
      have he := congrArg Prod.fst (Contraction.embed_decode hN p q hd)
      change Contraction.vertex hN q.1=p.1 at he
      simp only [neighbor,contract,Contraction.rotate,Prod.eta,hd,
        Contraction.embed,he]
  rw [portSum_congr point]
  exact Contraction.sum_decode hN _

theorem EdgeExpands.contract {n N d a : Nat} {g : RotationGraph N d}
    (hg : EdgeExpands g a) (hn : n≤N) (hN : N≤2*n) :
    EdgeExpands (g.contract hN) (2*a) := by
  intro S hS
  let T := fun v => S (Contraction.vertex hN v)
  have hs : count S≤count T := Contraction.count_lift_le hn hN S
  have hc : count S≤count (fun v => !(T v)) := by
    have hh := Contraction.count_lift_le hn hN (fun v => !(S v))
    have hh' := count_complement S
    dsimp only [T] at *
    omega
  have hh : d*count S≤a*boundary g T := by
    by_cases ht : 2*count T≤N
    · exact Nat.le_trans (Nat.mul_le_mul_left d hs) (hg T ht)
    · have htc := count_complement T
      have ht' : 2*count (fun v => !(T v))≤N := by omega
      have he := hg (fun v => !(T v)) ht'
      rw [←boundary_complement g T] at he
      exact Nat.le_trans (Nat.mul_le_mul_left d hc) he
  have he := Nat.mul_le_mul_left 2 hh
  simpa only [contract_boundary,Nat.mul_assoc,T] using he

end MlkPsim.Expander.RotationGraph
