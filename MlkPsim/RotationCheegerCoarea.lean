import MlkPsim.RotationExpansionBounds

/-! Discrete layer-cake identities and the coarea consequence of edge expansion.
All weights and sums are natural numbers; no ordering of vertices is assumed. -/
namespace MlkPsim.Expander.RotationGraph
open Network.Counting

/-- The strict superlevel set at a natural threshold. -/
def superlevel {n : Nat} (f : Fin n → Nat) (k : Nat) : Fin n → Bool :=
  fun v => decide (k < f v)

theorem threshold_sum (M x : Nat) (hx : x≤M) :
    sum (fun k : Fin M => bit (decide (k.val<x)))=x := by
  induction M generalizing x with
  | zero => simp only [sum]; omega
  | succ M ih =>
      cases x with
      | zero => simp [bit,sum_zero]
      | succ x =>
          simp only [sum,Fin.val_zero,Nat.zero_lt_succ,decide_true,
            show bit true=1 from rfl,Fin.val_succ,Nat.add_lt_add_iff_right]
          rw [ih x (by omega)]
          omega

theorem crossing_threshold_sum (M x y : Nat) (hx : x≤M) (hy : y≤M) :
    sum (fun k : Fin M =>
      bit (decide (k.val<x) && !(decide (k.val<y))))=x-y := by
  induction M generalizing x y with
  | zero => simp only [sum]; omega
  | succ M ih =>
      cases x with
      | zero => simp [bit,sum_zero]
      | succ x =>
          cases y with
          | zero =>
              simpa only [Nat.not_lt_zero,decide_false,Bool.not_false,
                Bool.and_true,Nat.sub_zero] using threshold_sum (M+1) (x+1) hx
          | succ y =>
              simp only [sum,Fin.val_zero,Nat.zero_lt_succ,decide_true,
                Bool.not_true,Bool.and_false,bit,Bool.false_eq_true,↓reduceIte,
                Nat.zero_add,Fin.val_succ,Nat.add_lt_add_iff_right,
                Nat.add_sub_add_right]
              exact ih x y (by omega) (by omega)

/-- Each vertex occurs in exactly as many strict superlevels as its weight. -/
theorem coarea_mass {n : Nat} (f : Fin n → Nat) (M : Nat)
    (hf : ∀v, f v≤M) :
    sum (fun k : Fin M => count (superlevel f k.val))=sum f := by
  unfold count superlevel
  rw [sum_swap]
  exact sum_congr (fun v => threshold_sum M (f v) (hf v))

/-- Each oriented edge occurs in exactly the downward weight difference
many superlevel cuts. Parallel edges and loops retain their actual multiplicity. -/
theorem coarea_boundary {n d : Nat} (g : RotationGraph n d)
    (f : Fin n → Nat) (M : Nat) (hf : ∀v, f v≤M) :
    sum (fun k : Fin M => boundary g (superlevel f k.val))=
      portSum (fun p => f p.1-f (g.neighbor p.1 p.2)) := by
  unfold boundary superlevel
  rw [sum_portSum]
  exact portSum_congr (fun p =>
    crossing_threshold_sum M (f p.1) (f (g.neighbor p.1 p.2))
      (hf p.1) (hf (g.neighbor p.1 p.2)))

theorem value_le_sum {n : Nat} (f : Fin n → Nat) (v : Fin n) : f v≤sum f := by
  have h := sum_mono (f:=fun w => if w=v then f v else 0) (g:=f) (by
    intro w
    by_cases hw : w=v
    · simp [hw]
    · simp [hw])
  simpa only [sum_single] using h

theorem superlevel_small {n : Nat} (f : Fin n → Nat)
    (hf : 2*count (superlevel f 0)≤n) (k : Nat) :
    2*count (superlevel f k)≤n := by
  have hm : count (superlevel f k)≤count (superlevel f 0) := by
    apply count_mono
    intro v hv
    simp only [superlevel,decide_eq_true_eq] at hv ⊢
    omega
  omega

/-- Coarea only needs the explicitly listed superlevel expansion inequalities. -/
theorem coarea_of_superlevels {n d a : Nat} (g : RotationGraph n d)
    (f : Fin n → Nat)
    (hlevels : ∀k : Fin (sum f), d*count (superlevel f k.val)≤
      a*boundary g (superlevel f k.val)) :
    d*sum f≤a*portSum (fun p => f p.1-f (g.neighbor p.1 p.2)) := by
  have hh := sum_mono hlevels
  rw [sum_mul_left,sum_mul_left,coarea_mass f (sum f) (value_le_sum f),
    coarea_boundary g f (sum f) (value_le_sum f)] at hh
  exact hh

/-- The integer coarea inequality for weights supported on at most half the
vertices. Only the original graph's genuine expansion property is assumed. -/
theorem EdgeExpands.coarea {n d a : Nat} {g : RotationGraph n d}
    (hg : EdgeExpands g a) (f : Fin n → Nat)
    (hf : 2*count (superlevel f 0)≤n) :
    d*sum f≤a*portSum (fun p => f p.1-f (g.neighbor p.1 p.2)) := by
  exact coarea_of_superlevels g f (fun k =>
    hg (superlevel f k.val) (superlevel_small f hf k.val))

end MlkPsim.Expander.RotationGraph
