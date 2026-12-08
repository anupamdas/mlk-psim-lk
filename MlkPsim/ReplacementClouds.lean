import MlkPsim.RotationBoundary

/-! Majority-portCloud rounding for a replacement product. Every discrepancy is
an actual selected port. The outer comparison is proved by the rotation-map
involution, rather than assumed as an abstract cut inequality. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

def portCloud {n D : Nat} (S : Fin n × Fin D → Bool) (v : Fin n) : Fin D → Bool :=
  fun i => S (v,i)

def mass {n D : Nat} (S : Fin n × Fin D → Bool) : Nat :=
  portSum (fun p => bit (S p))

def majority {n D : Nat} (S : Fin n × Fin D → Bool) (v : Fin n) : Bool :=
  decide (D<2*count (portCloud S v))

def discrepancy {n D : Nat} (S : Fin n × Fin D → Bool) (p : Fin n × Fin D) : Bool :=
  if majority S p.1 then !(S p) else S p

def mismatch {n D : Nat} (S : Fin n × Fin D → Bool) : Nat := mass (discrepancy S)

def innerBoundary {n D d : Nat} (h : RotationGraph D d) (S : Fin n × Fin D → Bool) : Nat :=
  sum (fun v => boundary h (portCloud S v))

def outerBoundary {n D : Nat} (g : RotationGraph n D) (S : Fin n × Fin D → Bool) : Nat :=
  portSum (fun p => bit (S p && !(S (g.rotate p))))

private theorem portSum_add {n D : Nat} (f g : Fin n × Fin D → Nat) :
    portSum (fun p => f p+g p)=portSum f+portSum g := by
  unfold portSum
  simp only [sum_add]

private theorem portSum_mono {n D : Nat} {f g : Fin n × Fin D → Nat}
    (h : ∀p, f p≤g p) : portSum f≤portSum g :=
  sum_mono (fun v => sum_mono (fun i => h (v,i)))

private theorem portSum_vertex {n D : Nat} (f : Fin n → Nat) :
    portSum (fun p : Fin n × Fin D => f p.1)=D*sum f := by
  unfold portSum
  simp only [sum_const,sum_mul_left]

theorem mass_complement {n D : Nat} (S : Fin n × Fin D → Bool) :
    mass S+mass (fun p => !(S p))=n*D := by
  rw [mass,mass,←portSum_add]
  calc
    portSum (fun p => bit (S p)+bit (!(S p)))=portSum (fun _ : Fin n × Fin D => 1) := by
      apply portSum_congr
      intro p
      cases S p <;> rfl
    _=n*D := by simp only [portSum,sum_const,Nat.mul_one]

theorem mass_le_rounded_add_mismatch {n D : Nat} (S : Fin n × Fin D → Bool) :
    mass S≤D*count (majority S)+mismatch S := by
  have hp (p : Fin n × Fin D) :
      bit (S p)≤bit (majority S p.1)+bit (discrepancy S p) := by
    unfold discrepancy
    cases S p <;> cases majority S p.1 <;> decide
  have hs := portSum_mono hp
  rw [portSum_add,portSum_vertex (D:=D) (fun v => bit (majority S v))] at hs
  exact hs

theorem complement_mass_le_rounded_add_mismatch {n D : Nat} (S : Fin n × Fin D → Bool) :
    mass (fun p => !(S p))≤D*count (fun v => !(majority S v))+mismatch S := by
  have hp (p : Fin n × Fin D) :
      bit (!(S p))≤bit (!(majority S p.1))+bit (discrepancy S p) := by
    unfold discrepancy
    cases S p <;> cases majority S p.1 <;> decide
  have hs := portSum_mono hp
  rw [portSum_add,portSum_vertex (D:=D) (fun v => bit (!(majority S v)))] at hs
  exact hs

theorem discrepancy_half {n D : Nat} (S : Fin n × Fin D → Bool) (v : Fin n) :
    2*count (portCloud (discrepancy S) v)≤D := by
  have hc := count_complement (portCloud S v)
  by_cases h : D<2*count (portCloud S v)
  · have he : portCloud (discrepancy S) v = fun i => !(portCloud S v i) := by
      funext i
      simp only [portCloud,discrepancy,majority,h,decide_true,↓reduceIte]
    rw [he]
    omega
  · have he : portCloud (discrepancy S) v=portCloud S v := by
      funext i
      simp only [portCloud,discrepancy,majority,h,decide_false,Bool.false_eq_true,↓reduceIte]
    rw [he]
    omega

theorem outer_boundary_rounding {n D : Nat} (g : RotationGraph n D)
    (S : Fin n × Fin D → Bool) :
    boundary g (majority S)≤outerBoundary g S+2*mismatch S := by
  have hp (p : Fin n × Fin D) :
      bit (majority S p.1 && !(majority S (g.rotate p).1))≤
        bit (S p && !(S (g.rotate p)))+
          bit (discrepancy S p)+bit (discrepancy S (g.rotate p)) := by
    unfold discrepancy
    cases S p <;> cases S (g.rotate p) <;>
      cases majority S p.1 <;> cases majority S (g.rotate p).1 <;> decide
  have hs := portSum_mono hp
  rw [portSum_add,portSum_add,
    portSum_perm g.rotate g.rotate g.involutive g.involutive
      (fun p => bit (discrepancy S p))] at hs
  change boundary g (majority S)≤outerBoundary g S+mismatch S+mismatch S at hs
  omega

theorem discrepancy_boundary {n D d : Nat} (h : RotationGraph D d)
    (S : Fin n × Fin D → Bool) (v : Fin n) :
    boundary h (portCloud (discrepancy S) v)=boundary h (portCloud S v) := by
  cases he : majority S v with
  | false =>
      have hc : portCloud (discrepancy S) v=portCloud S v := by
        funext i
        simp only [portCloud,discrepancy,he,Bool.false_eq_true,↓reduceIte]
      rw [hc]
  | true =>
      have hc : portCloud (discrepancy S) v=fun i => !(portCloud S v i) := by
        funext i
        simp only [portCloud,discrepancy,he,↓reduceIte]
      rw [hc]
      exact (boundary_complement h (portCloud S v)).symm

theorem inner_boundary_mismatch {n D d : Nat} (h : RotationGraph D d)
    (b : Nat) (he : EdgeExpands h b) (S : Fin n × Fin D → Bool) :
    d*mismatch S≤b*innerBoundary h S := by
  have hv (v : Fin n) : d*count (portCloud (discrepancy S) v)≤b*boundary h (portCloud S v) := by
    have hh := he (portCloud (discrepancy S) v) (discrepancy_half S v)
    rw [discrepancy_boundary] at hh
    exact hh
  have hs := sum_mono hv
  rw [sum_mul_left,sum_mul_left] at hs
  exact hs

theorem mass_le_expanded_round {n D : Nat} (g : RotationGraph n D)
    (a : Nat) (he : EdgeExpands g a) (S : Fin n × Fin D → Bool)
    (hhalf : 2*mass S≤n*D) :
    mass S≤a*boundary g (majority S)+mismatch S := by
  by_cases hh : 2*count (majority S)≤n
  · have hc := he (majority S) hh
    have hs := mass_le_rounded_add_mismatch S
    omega
  · have hcomp := count_complement (majority S)
    have hb : 2*count (fun v => !(majority S v))≤n := by omega
    have hc := he (fun v => !(majority S v)) hb
    rw [←boundary_complement g (majority S)] at hc
    have hs := complement_mass_le_rounded_add_mismatch S
    have htotal := mass_complement S
    omega

theorem mass_scaled_le_expanded_round {n D : Nat} (g : RotationGraph n D)
    (a d : Nat) (he : EdgeExpands g a) (S : Fin n × Fin D → Bool)
    (hhalf : 2*mass S≤n*D) :
    d*mass S≤a*d*boundary g (majority S)+d*mismatch S := by
  have h := Nat.mul_le_mul_left d (mass_le_expanded_round g a he S hhalf)
  simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm] using h

end MlkPsim.Expander.RotationGraph
