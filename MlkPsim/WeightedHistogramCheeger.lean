import MlkPsim.WeightedHistogramSums
import MlkPsim.RotationCheegerCoarea

/-! Coarea and Cheeger for arbitrary symmetric edge histograms with the
specified row marginals. All hypotheses concern finite integer summaries. -/
namespace MlkPsim.Expander.WeightedHistogram
open Network.Counting RotationGraph

def mass {m : Nat} (h : Fin m → Nat) (S : Fin m → Bool) : Nat :=
  total h (fun i => bit (S i))

def boundary {m : Nat} (e : Fin m → Fin m → Nat) (S : Fin m → Bool) : Nat :=
  edges e (fun i j => bit (S i && !S j))

def Regular {m : Nat} (d : Nat) (h : Fin m → Nat) (e : Fin m → Fin m → Nat) : Prop :=
  (∀i j, e i j=e j i) ∧ ∀i, sum (e i)=d*h i

def Expands {m : Nat} (d a : Nat) (h : Fin m → Nat) (e : Fin m → Fin m → Nat) : Prop :=
  ∀S : Fin m → Bool, 2*mass h S≤sum h → d*mass h S≤a*boundary e S

theorem mass_mono {m : Nat} (h : Fin m → Nat) {S T : Fin m → Bool}
    (H : ∀i, S i=true → T i=true) : mass h S≤mass h T := by
  apply total_mono
  intro i
  cases hs : S i <;> cases ht : T i <;> simp_all [bit]

theorem coarea_mass {m : Nat} (h f : Fin m → Nat) (M : Nat) (hf : ∀i, f i≤M) :
    sum (fun k : Fin M => mass h (superlevel f k.val))=total h f := by
  unfold mass total superlevel
  rw [sum_swap]
  apply sum_congr
  intro i
  rw [sum_mul_left,threshold_sum M (f i) (hf i)]

theorem coarea_boundary {m : Nat} (e : Fin m → Fin m → Nat) (f : Fin m → Nat)
    (M : Nat) (hf : ∀i, f i≤M) :
    sum (fun k : Fin M => boundary e (superlevel f k.val))=
      edges e (fun i j => f i-f j) := by
  change sum (fun k : Fin M => portSum (fun p : Fin m × Fin m =>
    e p.1 p.2*bit (decide (k.val<f p.1) && !decide (k.val<f p.2))))=_
  rw [sum_portSum]
  apply sum_congr
  intro i
  apply sum_congr
  intro j
  dsimp only
  rw [sum_mul_left,crossing_threshold_sum M (f i) (f j) (hf i) (hf j)]

theorem coarea {m d a : Nat} {h : Fin m → Nat} {e : Fin m → Fin m → Nat}
    (he : Expands d a h e) (f : Fin m → Nat) (hf : 2*mass h (superlevel f 0)≤sum h) :
    d*total h f≤a*edges e (fun i j => f i-f j) := by
  have hsmall (k : Nat) : 2*mass h (superlevel f k)≤sum h := by
    have hm := mass_mono h (S:=superlevel f k) (T:=superlevel f 0) (by
      intro i hi
      simp only [superlevel,decide_eq_true_eq] at hi ⊢
      omega)
    omega
  have hh := sum_mono (fun k : Fin (sum f) => he (superlevel f k.val) (hsmall k.val))
  rw [sum_mul_left,sum_mul_left,coarea_mass h f (sum f) (value_le_sum f),
    coarea_boundary e f (sum f) (value_le_sum f)] at hh
  exact hh

theorem source_total {m d : Nat} {h : Fin m → Nat} {e : Fin m → Fin m → Nat}
    (hr : ∀i, sum (e i)=d*h i) (f : Fin m → Nat) :
    edges e (fun i _ => f i)=d*total h f := by
  simp only [edges,sum_mul_right,hr,Nat.mul_assoc,sum_mul_left,total]

theorem target_total {m d : Nat} {h : Fin m → Nat} {e : Fin m → Fin m → Nat}
    (hr : Regular d h e) (f : Fin m → Nat) :
    edges e (fun _ j => f j)=d*total h f := by
  rw [edges_swap e hr.1 (fun i _ => f i),source_total hr.2]

theorem add_square_bound {m d : Nat} {h : Fin m → Nat} {e : Fin m → Fin m → Nat}
    (hr : Regular d h e) (f : Fin m → Nat) :
    edges e (fun i j => (f i+f j)^2)≤4*d*total h (fun i => (f i)^2) := by
  have hh := edges_mono e (fun i j => FiniteEnergy.add_sq_le (f i) (f j))
  rw [edges_mul,edges_add,source_total hr.2,target_total hr] at hh
  simp only [Nat.mul_assoc] at hh ⊢
  omega

theorem cheeger_half {m d a : Nat} {h : Fin m → Nat} {e : Fin m → Fin m → Nat}
    (hr : Regular d h e) (he : Expands d a h e) (f : Fin m → Nat)
    (hf : 2*mass h (superlevel f 0)≤sum h) :
    d*total h (fun i => (f i)^2)≤4*a^2*edges e (fun i j => (f i-f j)^2) := by
  have hs : superlevel (fun i => (f i)^2) 0=superlevel f 0 := by
    funext i
    simp only [superlevel]
    congr 1
    apply propext
    constructor
    · intro H
      by_cases hi : 0<f i
      · exact hi
      · have hz : f i=0 := by omega
        simp [hz] at H
    · intro H; exact Nat.pow_pos H
  have hc := coarea he (fun i => (f i)^2) (by simpa only [hs] using hf)
  have hd : edges e (fun i j => (f i)^2-(f j)^2)=
      edges e (fun i j => (f i-f j)*(f i+f j)) :=
    edges_congr e (fun i j => (FiniteEnergy.square_sub_mul_add (f i) (f j)).symm)
  rw [hd] at hc
  have hsq := Nat.mul_le_mul hc hc
  have hcs := edge_cauchy e (fun i j => f i-f j) (fun i j => f i+f j)
  have hp := add_square_bound hr f
  have hb := Nat.mul_le_mul_left (a^2) (Nat.le_trans hcs (Nat.mul_le_mul_left _ hp))
  have hall : (d*total h (fun i => (f i)^2))*(d*total h (fun i => (f i)^2))≤
      (4*a^2*edges e (fun i j => (f i-f j)^2))*(d*total h (fun i => (f i)^2)) := by
    calc
      _≤a^2*(edges e (fun i j => (f i-f j)*(f i+f j)))^2 := by
        simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hsq
      _≤_ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb
  by_cases hz : d*total h (fun i => (f i)^2)=0
  · rw [hz]; exact Nat.zero_le _
  · exact Nat.le_of_mul_le_mul_right hall (by omega)

end MlkPsim.Expander.WeightedHistogram
