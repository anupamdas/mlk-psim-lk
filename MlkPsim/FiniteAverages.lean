import MlkPsim.RotationBoundary

/-! Finite counting and averaging with natural weights. Sample lists may
contain repetitions: every occurrence carries its own unit of mass. -/
namespace MlkPsim.Expander.FiniteAverages

def total {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x::xs, w => w x+total xs w

theorem total_congr {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀x, x∈xs → f x=g x) : total xs f=total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [total]
      rw [h x (by simp),ih (by intro y hy; exact h y (by simp [hy]))]

theorem total_mono {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀x, x∈xs → f x≤g x) : total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      exact Nat.add_le_add (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))

theorem total_const {α : Type} (xs : List α) (c : Nat) :
    total xs (fun _ => c)=xs.length*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total,List.length_cons,ih,Nat.add_mul,Nat.one_mul]; omega

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; omega

theorem total_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c*f x)=c*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih,Nat.mul_add]

theorem total_mul_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    total xs (fun x => f x*c)=total xs f*c := by
  simpa only [Nat.mul_comm] using total_mul_left xs c f

theorem total_map {α β : Type} (xs : List α) (f : α → β) (w : β → Nat) :
    total (xs.map f) w=total xs (fun x => w (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,total,ih]

theorem total_append {α : Type} (xs ys : List α) (w : α → Nat) :
    total (xs++ys) w=total xs w+total ys w := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append,total,ih]; omega

theorem total_flatMap {α β : Type} (xs : List α) (f : α → List β) (w : β → Nat) :
    total (xs.flatMap f) w=total xs (fun x => total (f x) w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,total_append,total,ih]

theorem total_swap {α β : Type} (xs : List α) (ys : List β) (w : α → β → Nat) :
    total xs (fun x => total ys (w x))=total ys (fun y => total xs (fun x => w x y)) := by
  induction xs with
  | nil => simp only [total,total_const,Nat.mul_zero]
  | cons x xs ih => simp only [total,ih,total_add]

def count {α : Type} (xs : List α) (p : α → Bool) : Nat :=
  total xs (fun x => if p x then 1 else 0)

theorem count_le_length {α : Type} (xs : List α) (p : α → Bool) :
    count xs p≤xs.length := by
  have h := total_mono xs (f:=fun x => if p x then 1 else 0) (g:=fun _ => 1)
    (by intro x _; cases hp : p x <;> simp [hp])
  simpa only [count,total_const,Nat.mul_one] using h

theorem count_eq_length {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀x, x∈xs → p x=true) : count xs p=xs.length := by
  unfold count
  rw [total_congr xs (g:=fun _ => 1) (by intro x hx; simp [h x hx]),total_const]
  exact Nat.mul_one _

theorem markov {α : Type} (xs : List α) (w : α → Nat) (bad : α → Bool)
    (q : Nat) (h : ∀x, x∈xs → bad x=true → q≤w x) :
    q*count xs bad≤total xs w := by
  unfold count
  rw [←total_mul_left]
  apply total_mono
  intro x hx
  cases hb : bad x with
  | false => simp
  | true => simpa only [↓reduceIte,Nat.mul_one] using h x hx hb

theorem any_bit_le_total {ε : Type} (events : List ε) (p : ε → Bool) :
    (if events.any p then 1 else 0)≤total events (fun e => if p e then 1 else 0) := by
  induction events with
  | nil => simp [total]
  | cons e es ih =>
      simp only [List.any_cons,total]
      by_cases hp : p e=true
      · simp only [hp,Bool.true_or,↓reduceIte]
        omega
      · have hf : p e=false := Bool.eq_false_iff.mpr hp
        simp only [hf,Bool.false_or,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
        exact ih

/-- The union bound counts occurrences, so it requires neither nodup
samples nor disjoint events. -/
theorem union_bound {α ε : Type} (xs : List α) (events : List ε) (bad : ε → α → Bool) :
    count xs (fun x => events.any (fun e => bad e x))≤
      total events (fun e => count xs (bad e)) := by
  have h := total_mono xs (fun x _ => any_bit_le_total events (fun e => bad e x))
  rw [total_swap] at h
  exact h

/-- Strictly fewer bad sample occurrences than total occurrences leaves a
sample avoiding every event in the supplied finite list. -/
theorem exists_avoiding {α ε : Type} (xs : List α) (events : List ε)
    (bad : ε → α → Bool)
    (h : total events (fun e => count xs (bad e))<xs.length) :
    ∃x, x∈xs ∧ ∀e, e∈events → bad e x=false := by
  have hu := union_bound xs events bad
  have hm : ∃x, x∈xs ∧ events.any (fun e => bad e x)=false := by
    apply Classical.byContradiction
    intro hn
    have hall : ∀x, x∈xs → events.any (fun e => bad e x)=true := by
      intro x hx
      cases he : events.any (fun e => bad e x) with
      | false => exact False.elim (hn ⟨x,hx,he⟩)
      | true => rfl
    have hc := count_eq_length xs (fun x => events.any (fun e => bad e x)) hall
    omega
  obtain ⟨x,hx,he⟩ := hm
  refine ⟨x,hx,?_⟩
  intro e hem
  have hh := List.any_eq_false.mp he e hem
  exact Bool.eq_false_iff.mpr hh

def samples {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => xs.flatMap (fun x => (samples xs k).map (fun ys => x::ys))

def weightProduct {α : Type} (w : α → Nat) : List α → Nat
  | [] => 1
  | x::xs => w x*weightProduct w xs

theorem total_samples {α : Type} (xs : List α) (k : Nat) (w : α → Nat) :
    total (samples xs k) (weightProduct w)=(total xs w)^k := by
  induction k with
  | zero => simp [samples,total,weightProduct]
  | succ k ih =>
      simp only [samples,total_flatMap,total_map,weightProduct,total_mul_left,ih,total_mul_right]
      rw [Nat.pow_succ,Nat.mul_comm]

theorem samples_length {α : Type} (xs : List α) (k : Nat) :
    (samples xs k).length=xs.length^k := by
  have hw (ys : List α) : weightProduct (fun _ : α => 1) ys=1 := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [weightProduct,ih,Nat.one_mul]
  have h := total_samples xs k (fun _ => 1)
  rw [total_congr (samples xs k) (fun ys _ => hw ys),total_const,total_const] at h
  simpa only [Nat.mul_one] using h

theorem mem_samples_length {α : Type} (xs : List α) (k : Nat)
    (ys : List α) (h : ys∈samples xs k) : ys.length=k := by
  induction k generalizing ys with
  | zero =>
      have he : ys=[] := by simpa only [samples,List.mem_singleton] using h
      rw [he]
      rfl
  | succ k ih =>
      simp only [samples,List.mem_flatMap,List.mem_map] at h
      obtain ⟨x,_,zs,hzs,rfl⟩ := h
      simp only [List.length_cons,ih zs hzs]

theorem weightProduct_pow {α : Type} (b : Nat) (score : α → Nat) (ys : List α) :
    weightProduct (fun x => b^(score x)) ys=b^(total ys score) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [weightProduct,total,ih,Nat.pow_add]

/-- Independence of the sampled coordinates, expressed as an exact
integer identity for exponential moments. -/
theorem exponential_moment_samples {α : Type} (xs : List α) (k b : Nat)
    (score : α → Nat) :
    total (samples xs k) (fun ys => b^(total ys score))=
      (total xs (fun x => b^(score x)))^k := by
  rw [←total_samples xs k (fun x => b^(score x))]
  exact total_congr _ (fun ys _ => (weightProduct_pow b score ys).symm)

def findAvoiding {α ε : Type} (xs : List α) (events : List ε)
    (bad : ε → α → Bool) : Option α :=
  xs.find? (fun x => !(events.any (fun e => bad e x)))

theorem findAvoiding_sound {α ε : Type} (xs : List α) (events : List ε)
    (bad : ε → α → Bool) (x : α) (h : findAvoiding xs events bad=some x) :
    x∈xs ∧ ∀e, e∈events → bad e x=false := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  refine ⟨hm,?_⟩
  intro e he
  have hh : events.any (fun e => bad e x)=false := by
    simpa only [Bool.not_eq_true'] using hp
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hh e he)

theorem findAvoiding_exists {α ε : Type} (xs : List α) (events : List ε)
    (bad : ε → α → Bool)
    (h : total events (fun e => count xs (bad e))<xs.length) :
    ∃x, findAvoiding xs events bad=some x := by
  obtain ⟨x,hx,hgood⟩ := exists_avoiding xs events bad h
  cases he : findAvoiding xs events bad with
  | none =>
      have hn := List.find?_eq_none.mp he x hx
      have hp : events.any (fun e => bad e x)=false := by
        apply List.any_eq_false.mpr
        intro e hem
        simp only [hgood e hem,Bool.false_eq_true,not_false_eq_true]
      simp only [hp,Bool.not_false] at hn
      exact False.elim (hn trivial)
  | some y => exact ⟨y,rfl⟩

end MlkPsim.Expander.FiniteAverages
