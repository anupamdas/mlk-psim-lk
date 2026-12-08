import MlkPsim.RotationProductCounting
import MlkPsim.RotationLazyBoundary
import MlkPsim.ReplacementClouds
import MlkPsim.ReplacementArithmetic

/-! A direct majority-cloud proof of a reciprocal expansion bound for the
tensor of two lazy graphs. The weaker product bound suffices for a fixed
constant expansion recurrence and avoids spectral arguments. -/
namespace MlkPsim.Expander.RotationGraph
open Network Network.Counting

theorem sum_grid_total {n d : Nat} (f : Fin (n*d) → Nat) :
    sum f=sum (fun v : Fin n => sum (fun a : Fin d => f (Grid.pair v a))) := by
  by_cases hd : 0<d
  · exact sum_grid hd f
  · have hz : d=0 := by omega
    subst d
    simp only [Nat.mul_zero,sum,sum_zero]

def columnBoundary {n d m : Nat} (g : RotationGraph n d) (S : Fin n × Fin m → Bool) : Nat :=
  sum (fun i => boundary g (fun v => S (v,i)))

def productSet {n m : Nat} (S : Fin (n*m) → Bool) : Fin n × Fin m → Bool :=
  fun p => S (Grid.pair p.1 p.2)

theorem productSet_mass {n m : Nat} (S : Fin (n*m) → Bool) :
    mass (productSet S)=count S := by
  exact (sum_grid_total (fun v => bit (S v))).symm

theorem tensor_boundary {n d m e : Nat} (g : RotationGraph n d) (h : RotationGraph m e)
    (S : Fin (n*m) → Bool) :
    boundary (g.tensor h) S=
      sum (fun v : Fin n => sum (fun w : Fin m => sum (fun a : Fin d =>
        sum (fun b : Fin e => bit (S (Grid.pair v w) &&
          !(S (Grid.pair (g.neighbor v a) (h.neighbor w b)))))))) := by
  unfold boundary portSum
  rw [sum_grid_total (n:=n) (d:=m)]
  apply sum_congr
  intro v
  apply sum_congr
  intro w
  rw [sum_grid_total (n:=d) (d:=e)]
  simp only [tensor_neighbor_pair]

theorem lazy_tensor_boundary {n d m e : Nat} (g : RotationGraph n d) (h : RotationGraph m e)
    (S : Fin (n*m) → Bool) :
    boundary (g.lazyGraph.tensor h.lazyGraph) S=
      boundary (g.tensor h) S+e*columnBoundary g (productSet S)+
        d*innerBoundary h (productSet S) := by
  rw [tensor_boundary,tensor_boundary]
  simp only [sum_lazyPorts,lazy_neighbor_original,lazy_neighbor_loop]
  simp only [Bool.and_not_self,bit,Bool.false_eq_true,↓reduceIte,sum_zero,Nat.add_zero]
  simp only [sum_add,sum_const,sum_mul_left,sum_mul_right]
  unfold columnBoundary innerBoundary boundary portSum productSet portCloud
  simp only [sum_mul_left]
  have he := sum_swap (fun v : Fin n => fun w : Fin m =>
    sum (fun a : Fin d => bit (S (Grid.pair v w) && !(S (Grid.pair (g.neighbor v a) w)))))
  simp only [bit] at he
  rw [he]
  ac_rfl

theorem lazy_tensor_boundary_lower {n d m e : Nat}
    (g : RotationGraph n d) (h : RotationGraph m e) (S : Fin (n*m) → Bool) :
    d*innerBoundary h (productSet S)+e*columnBoundary g (productSet S)≤
      boundary (g.lazyGraph.tensor h.lazyGraph) S := by
  rw [lazy_tensor_boundary]
  omega

/-- Changing vertices can charge each discrepancy at both ends of an edge. -/
theorem boundary_rounding {n d : Nat} (g : RotationGraph n d)
    (H U : Fin n → Bool) :
    boundary g H≤boundary g U+2*d*count (fun v => if H v then !(U v) else U v) := by
  let δ := fun v => if H v then !(U v) else U v
  have hp (p : Fin n × Fin d) :
      bit (H p.1 && !(H (g.neighbor p.1 p.2)))≤
        bit (U p.1 && !(U (g.neighbor p.1 p.2)))+
          bit (δ p.1)+bit (δ (g.neighbor p.1 p.2)) := by
    dsimp only [δ]
    cases H p.1 <;> cases H (g.neighbor p.1 p.2) <;>
      cases U p.1 <;> cases U (g.neighbor p.1 p.2) <;> decide
  have hs := sum_mono (fun v => sum_mono (fun a => hp (v,a)))
  change boundary g H≤portSum (fun p =>
    bit (U p.1 && !(U (g.neighbor p.1 p.2)))+bit (δ p.1)+bit (δ (g.neighbor p.1 p.2))) at hs
  have hperm := portSum_perm g.rotate g.rotate g.involutive g.involutive
    (fun p => bit (δ p.1))
  have ht : portSum (fun p : Fin n × Fin d => bit (δ (g.neighbor p.1 p.2)))=d*count δ := by
    exact hperm.trans (source_ports δ)
  have ha (f j : Fin n × Fin d → Nat) : portSum (fun p => f p+j p)=portSum f+portSum j := by
    simp only [portSum,sum_add]
  have hh : boundary g H≤boundary g U+d*count δ+d*count δ := by
    calc
      boundary g H≤portSum (fun p =>
          bit (U p.1 && !(U (g.neighbor p.1 p.2)))+bit (δ p.1)+bit (δ (g.neighbor p.1 p.2))) := hs
      _=boundary g U+d*count δ+d*count δ := by
        rw [ha,ha]
        change boundary g U+portSum (fun p : Fin n × Fin d => bit (δ p.1))+
          portSum (fun p : Fin n × Fin d => bit (δ (g.neighbor p.1 p.2)))=_
        rw [source_ports δ,ht]
  change boundary g H≤boundary g U+2*d*count δ
  rw [Nat.mul_assoc]
  omega

theorem column_rounding {n d m : Nat} (g : RotationGraph n d) (S : Fin n × Fin m → Bool) :
    m*boundary g (majority S)≤columnBoundary g S+2*d*mismatch S := by
  have hs := sum_mono (fun i : Fin m => boundary_rounding g (majority S) (fun v => S (v,i)))
  rw [sum_const,sum_add,sum_mul_left] at hs
  have he : sum (fun i : Fin m => count (fun v => if majority S v then !(S (v,i)) else S (v,i)))=
      mismatch S := by
    exact sum_swap _
  rw [he] at hs
  exact hs

theorem tensor_mass_rounding {n d m : Nat} (g : RotationGraph n d)
    (a : Nat) (hg : EdgeExpands g a) (S : Fin n × Fin m → Bool)
    (hS : 2*mass S≤n*m) :
    d*mass S≤a*m*boundary g (majority S)+d*mismatch S := by
  by_cases hh : 2*count (majority S)≤n
  · have h1 := Nat.mul_le_mul_left d (mass_le_rounded_add_mismatch S)
    have h2 := Nat.mul_le_mul_left m (hg (majority S) hh)
    simp only [Nat.mul_add] at h1
    have he1 : d*(m*count (majority S))=m*(d*count (majority S)) := by ac_rfl
    have he2 : m*(a*boundary g (majority S))=a*m*boundary g (majority S) := by ac_rfl
    rw [he1] at h1
    rw [he2] at h2
    omega

  · have hc := count_complement (majority S)
    have hh' : 2*count (fun v => !(majority S v))≤n := by omega
    have h1 := Nat.mul_le_mul_left d (complement_mass_le_rounded_add_mismatch S)
    have h2 := Nat.mul_le_mul_left m (hg (fun v => !(majority S v)) hh')
    rw [←boundary_complement g (majority S)] at h2
    have ht := mass_complement S
    have hm : mass S≤mass (fun p => !(S p)) := by omega
    have h3 := Nat.mul_le_mul_left d hm
    simp only [Nat.mul_add] at h1
    have he1 : d*(m*count (fun v => !(majority S v)))=m*(d*count (fun v => !(majority S v))) := by ac_rfl
    have he2 : m*(a*boundary g (majority S))=a*m*boundary g (majority S) := by ac_rfl
    rw [he1] at h1
    rw [he2] at h2
    omega


/-- A uniform reciprocal-product bound for lazy tensoring, proved directly
from the two actual cut-expansion properties. No positivity of dimensions or
degrees is required; degenerate zero-degree cases satisfy the same statement. -/
theorem lazy_tensor_expands {n d m e : Nat} (g : RotationGraph n d) (h : RotationGraph m e)
    (a b : Nat) (ha : 1≤a) (hb : 1≤b) (hg : EdgeExpands g a) (hh : EdgeExpands h b) :
    EdgeExpands (g.lazyGraph.tensor h.lazyGraph) (12*a*b) := by
  intro S hS
  let P := productSet S
  have hhalf : 2*mass P≤n*m := by simpa only [P,productSet_mass] using hS
  have hm := tensor_mass_rounding g a hg P hhalf
  have hc := column_rounding g P
  have hi := inner_boundary_mismatch h b hh P
  have ht : (d*e)*mass P≤a*(e*columnBoundary g P)+(2*a+1)*((d*e)*mismatch P) := by
    calc
      (d*e)*mass P=e*(d*mass P) := by ac_rfl
      _≤e*(a*m*boundary g (majority P)+d*mismatch P) := Nat.mul_le_mul_left e hm
      _=(a*e)*(m*boundary g (majority P))+(d*e)*mismatch P := by
        simp only [Nat.mul_add]
        ac_rfl
      _≤(a*e)*(columnBoundary g P+2*d*mismatch P)+(d*e)*mismatch P :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (a*e) hc) _
      _=a*(e*columnBoundary g P)+(2*a+1)*((d*e)*mismatch P) := by
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
        ac_rfl
  have hi' : (d*e)*mismatch P≤b*(d*innerBoundary h P) := by
    have hh' := Nat.mul_le_mul_left d hi
    simpa only [Nat.mul_assoc,Nat.mul_left_comm] using hh'
  have htwo := ReplacementArithmetic.combine a b (d*e) (mass P) (mismatch P)
    (d*innerBoundary h P) (e*columnBoundary g P) ha hb ht hi'
  have hfour := Nat.mul_le_mul_left 2 htwo
  have hl := lazy_tensor_boundary_lower g h S
  have he1 : 2*((2*(d*e))*mass P)=((2*d)*(2*e))*mass P := by
    ac_rfl
  have he2 : 2*((6*a*b)*(d*innerBoundary h P+e*columnBoundary g P))=
      (12*a*b)*(d*innerBoundary h P+e*columnBoundary g P) := by
    rw [show (12:Nat)=2*6 from rfl]
    ac_rfl
  rw [he1,he2] at hfour
  simp only [P,productSet_mass] at hfour
  exact Nat.le_trans hfour (Nat.mul_le_mul_left (12*a*b) hl)

end MlkPsim.Expander.RotationGraph
