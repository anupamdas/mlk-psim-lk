import MlkPsim.RotationCheegerCoarea
import MlkPsim.FiniteEnergy

/-! A finite integer Cheeger bound for nonnegative weights supported on half
the vertices. The actual directed port energy is used throughout. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

theorem portSum_source_weight {n d : Nat} (f : Fin n → Nat) :
    portSum (fun p : Fin n × Fin d => f p.1)=d*sum f := by
  simp only [portSum,sum_const,sum_mul_left]

theorem portSum_neighbor_weight {n d : Nat} (g : RotationGraph n d)
    (f : Fin n → Nat) :
    portSum (fun p => f (g.neighbor p.1 p.2))=d*sum f := by
  have h := portSum_perm g.rotate g.rotate g.involutive g.involutive
    (fun p => f p.1)
  change portSum (fun p => f (g.neighbor p.1 p.2))=_ at h
  rw [h,portSum_source_weight]

theorem portSum_add_square_le {n d : Nat} (g : RotationGraph n d)
    (f : Fin n → Nat) :
    portSum (fun p => (f p.1+f (g.neighbor p.1 p.2))^2)≤
      4*d*sum (fun v => (f v)^2) := by
  have h := sum_mono (fun v => sum_mono (fun a =>
    FiniteEnergy.add_sq_le (f v) (f (g.neighbor v a))))
  change portSum (fun p : Fin n × Fin d => (f p.1+f (g.neighbor p.1 p.2))^2)≤
    portSum (fun p => 2*((f p.1)^2+(f (g.neighbor p.1 p.2))^2)) at h
  have hr : portSum (fun p => 2*((f p.1)^2+(f (g.neighbor p.1 p.2))^2))=
      4*d*sum (fun v => (f v)^2) := by
    simp only [portSum,sum_mul_left,sum_add]
    change 2*(portSum (fun p : Fin n × Fin d => (f p.1)^2)+
      portSum (fun p => (f (g.neighbor p.1 p.2))^2))=_
    rw [portSum_source_weight (d:=d) (fun v => (f v)^2),
      portSum_neighbor_weight g (fun v => (f v)^2)]
    simp only [Nat.mul_assoc]
    omega
  rw [hr] at h
  exact h

/-- Half-support Cheeger inequality. This uses a deliberately loose constant
four and counts the downward square difference on every directed port. -/
theorem EdgeExpands.cheeger_half {n d a : Nat} {g : RotationGraph n d}
    (hg : EdgeExpands g a) (f : Fin n → Nat)
    (hf : 2*count (superlevel f 0)≤n) :
    d*sum (fun v => (f v)^2)≤
      4*a^2*portSum (fun p => (f p.1-f (g.neighbor p.1 p.2))^2) := by
  have hs : superlevel (fun v => (f v)^2) 0=superlevel f 0 := by
    funext v
    simp only [superlevel]
    congr 1
    apply propext
    constructor
    · intro h
      by_cases hn : 0<f v
      · exact hn
      · have hz : f v=0 := by omega
        simp [hz] at h
    · intro h; exact Nat.pow_pos h
  have hc := hg.coarea (fun v => (f v)^2) (by simpa only [hs] using hf)
  have he : portSum (fun p => (f p.1)^2-(f (g.neighbor p.1 p.2))^2)=
      portSum (fun p => (f p.1-f (g.neighbor p.1 p.2))*
        (f p.1+f (g.neighbor p.1 p.2))) := by
    apply portSum_congr
    intro p
    exact (FiniteEnergy.square_sub_mul_add _ _).symm
  rw [he] at hc
  have hsq := Nat.mul_le_mul hc hc
  have hcs := FiniteEnergy.portSum_cauchy_schwarz
    (fun p : Fin n × Fin d => f p.1-f (g.neighbor p.1 p.2))
    (fun p : Fin n × Fin d => f p.1+f (g.neighbor p.1 p.2))
  have hp := portSum_add_square_le g f
  have hb := Nat.mul_le_mul_left (a^2)
    (Nat.le_trans hcs (Nat.mul_le_mul_left _ hp))
  have hall :
      (d*sum (fun v => (f v)^2))*(d*sum (fun v => (f v)^2))≤
      (4*a^2*portSum (fun p => (f p.1-f (g.neighbor p.1 p.2))^2))*
        (d*sum (fun v => (f v)^2)) := by
    calc
      _ ≤ (a^2)*(portSum (fun p => (f p.1-f (g.neighbor p.1 p.2))*
          (f p.1+f (g.neighbor p.1 p.2))))^2 := by
        simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hsq
      _ ≤ _ := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb
  by_cases hz : d*sum (fun v => (f v)^2)=0
  · rw [hz]; exact Nat.zero_le _
  · exact Nat.le_of_mul_le_mul_right hall (by omega)

end MlkPsim.Expander.RotationGraph
