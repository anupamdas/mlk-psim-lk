import MlkPsim.FiniteAverages
import MlkPsim.RotationExpansionBounds

/-! Exact enumeration and weighted counting of finite Boolean subsets. -/
namespace MlkPsim.Expander.SeedSubsetCounting
open Network.Counting
open FiniteAverages

def cons {n : Nat} (b : Bool) (S : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases b S

@[simp] theorem cons_zero {n : Nat} (b : Bool) (S : Fin n → Bool) : cons b S 0=b := rfl
@[simp] theorem cons_succ {n : Nat} (b : Bool) (S : Fin n → Bool) (i : Fin n) :
    cons b S i.succ=S i := rfl

theorem cons_eta {n : Nat} (S : Fin (n+1) → Bool) :
    cons (S 0) (fun i => S i.succ)=S := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

@[simp] theorem count_cons {n : Nat} (b : Bool) (S : Fin n → Bool) :
    Network.Counting.count (cons b S)=bit b+Network.Counting.count S := rfl

def within : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0,_,_ => true
  | n+1,T,S => (!T 0 || S 0) && within (fun i : Fin n => T i.succ) (fun i => S i.succ)

@[simp] theorem within_cons {n : Nat} (b c : Bool) (T S : Fin n → Bool) :
    within (cons b T) (cons c S)=((!b || c) && within T S) := rfl

theorem within_iff {n : Nat} (T S : Fin n → Bool) :
    within T S=true ↔ ∀i, T i=true → S i=true := by
  induction n with
  | zero => simp only [within,true_iff]; intro i; exact Fin.elim0 i
  | succ n ih =>
      rw [←cons_eta T,←cons_eta S,within_cons,Bool.and_eq_true,ih]
      constructor
      · rintro ⟨h0,ht⟩ i
        refine Fin.cases ?_ (fun j => ht j) i
        cases ht0 : T 0 <;> cases hs0 : S 0 <;> simp_all
      · intro h
        constructor
        · have hh : T 0=true → S 0=true := h 0
          cases ht0 : T 0 <;> cases hs0 : S 0 <;> simp_all
        · intro i; exact h i.succ

def subsets : {n : Nat} → (Fin n → Bool) → List (Fin n → Bool)
  | 0,_ => [fun i => Fin.elim0 i]
  | n+1,S =>
      let ts := subsets (fun i : Fin n => S i.succ)
      if S 0 then ts.map (cons false) ++ ts.map (cons true) else ts.map (cons false)

@[simp] theorem subsets_cons_false {n : Nat} (S : Fin n → Bool) :
    subsets (cons false S)=(subsets S).map (cons false) := rfl
@[simp] theorem subsets_cons_true {n : Nat} (S : Fin n → Bool) :
    subsets (cons true S)=(subsets S).map (cons false)++(subsets S).map (cons true) := rfl

theorem mem_subsets_iff {n : Nat} (S T : Fin n → Bool) :
    T∈subsets S ↔ within T S=true := by
  induction n with
  | zero =>
      have he : T=(fun i : Fin 0 => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      simp [subsets,within,he]
  | succ n ih =>
      rw [←cons_eta S,←cons_eta T]
      cases hs : S 0 <;> cases ht : T 0
      all_goals simp only [subsets_cons_false,subsets_cons_true,within_cons,
        Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,Bool.and_true,
        Bool.true_and,Bool.false_and,List.mem_append,List.mem_map]
      all_goals constructor
      all_goals intro h
      · obtain ⟨U,hu,he⟩:=h
        have he' : U=(fun i => T i.succ) := by
          funext i; exact congrFun he i.succ
        simpa only [he'] using (ih _ U).mp hu
      · exact ⟨_,(ih _ _).mpr h,rfl⟩
      · obtain ⟨U,_,he⟩:=h
        have hh:=congrFun he 0
        contradiction
      · contradiction
      · rcases h with ⟨U,hu,he⟩ | ⟨U,hu,he⟩
        · have he' : U=(fun i => T i.succ) := by funext i; exact congrFun he i.succ
          simpa only [he'] using (ih _ U).mp hu
        · have hh:=congrFun he 0; contradiction
      · exact Or.inl ⟨_,(ih _ _).mpr h,rfl⟩
      · rcases h with ⟨U,hu,he⟩ | ⟨U,hu,he⟩
        · have hh:=congrFun he 0; contradiction
        · have he' : U=(fun i => T i.succ) := by funext i; exact congrFun he i.succ
          simpa only [he'] using (ih _ U).mp hu
      · exact Or.inr ⟨_,(ih _ _).mpr h,rfl⟩

theorem subset_count_le {n : Nat} (S T : Fin n → Bool) (h : T∈subsets S) :
    Network.Counting.count T≤Network.Counting.count S :=
  RotationGraph.count_mono ((within_iff T S).mp ((mem_subsets_iff S T).mp h))

theorem subsets_length {n : Nat} (S : Fin n → Bool) :
    (subsets S).length=2^(Network.Counting.count S) := by
  induction n with
  | zero => simp [subsets,Network.Counting.count,Network.Counting.sum]
  | succ n ih =>
      rw [←cons_eta S]
      cases hs : S 0 <;> simp [ih,bit,Nat.pow_add,Nat.mul_comm, Nat.two_mul]

/-- Restricting enumerated submasks is exact intersection, with no multiplicity change. -/
@[simp] theorem filter_false (xs : List α) : xs.filter (fun _ => false)=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem filter_subsets {n : Nat} (S Q : Fin n → Bool) :
    (subsets S).filter (fun T => within T Q)=subsets (fun i => S i && Q i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [←cons_eta S,←cons_eta Q]
      have he : (fun i => cons (S 0) (fun j => S j.succ) i &&
        cons (Q 0) (fun j => Q j.succ) i)=
        cons (S 0 && Q 0) (fun j => S j.succ && Q j.succ) := by
          funext i; exact Fin.cases rfl (fun _ => rfl) i
      rw [he]
      cases hs : S 0 <;> cases hq : Q 0
      all_goals simp only [subsets_cons_false,subsets_cons_true,List.filter_append,
        List.filter_map,Function.comp_def,within_cons,Bool.not_false,Bool.not_true,
        Bool.true_or,Bool.false_or,Bool.false_and,Bool.true_and,
        filter_false,List.map_nil,List.append_nil,Bool.and_true,
        ih,Bool.and_false]

/-- Exact favorable-submask count, the exponential moment identity for a fixed map. -/
theorem count_subsets_within {n : Nat} (S Q : Fin n → Bool) :
    ((subsets S).filter (fun T => within T Q)).length=
      2^(Network.Counting.count (fun i => S i && Q i)) := by
  rw [filter_subsets,subsets_length]

/-- Weighted submask count used to sum the cleared-denominator moment bound. -/
theorem subsets_weighted {n : Nat} (S : Fin n → Bool) :
    total (subsets S) (fun T => 2^(Network.Counting.count S-Network.Counting.count T))=
      3^(Network.Counting.count S) := by
  induction n with
  | zero => simp [subsets,total,Network.Counting.count,Network.Counting.sum]
  | succ n ih =>
      rw [←cons_eta S]
      cases hs : S 0 with
      | false => simpa only [subsets_cons_false,total_map,count_cons,
          show bit false=0 from rfl,Nat.zero_add] using ih (fun i => S i.succ)
      | true =>
          let Q : Fin n → Bool := fun i => S i.succ
          have hf : total (subsets Q) (fun T => 2^((1+Network.Counting.count Q)-Network.Counting.count T))=
              2*total (subsets Q) (fun T => 2^(Network.Counting.count Q-Network.Counting.count T)) := by
            calc
              _=total (subsets Q) (fun T => 2*2^(Network.Counting.count Q-Network.Counting.count T)) := by
                apply total_congr
                intro T hT
                have ht:=subset_count_le Q T hT
                rw [show 1+Network.Counting.count Q-Network.Counting.count T=
                  1+(Network.Counting.count Q-Network.Counting.count T) by omega,Nat.pow_add]
              _=_ := total_mul_left _ _ _
          rw [subsets_cons_true,total_append,total_map,total_map]
          simp only [count_cons,show bit true=1 from rfl,show bit false=0 from rfl,
            Nat.zero_add,Nat.add_sub_add_left]
          change total (subsets Q) (fun T => 2^(1+Network.Counting.count Q-Network.Counting.count T))+
            total (subsets Q) (fun T => 2^(Network.Counting.count Q-Network.Counting.count T))=
              3^(1+Network.Counting.count Q)
          rw [hf,ih Q,Nat.pow_add]
          simp only [Nat.pow_one]
          omega

def enum (n : Nat) : List (Fin n → Bool) := subsets (fun _ => true)

theorem mem_enum {n : Nat} (S : Fin n → Bool) : S∈enum n := by
  apply (mem_subsets_iff _ _).mpr
  apply (within_iff _ _).mpr
  intros; rfl

@[simp] theorem enum_zero : enum 0=[fun i => Fin.elim0 i] := rfl
@[simp] theorem enum_succ (n : Nat) :
    enum (n+1)=(enum n).map (cons false)++(enum n).map (cons true) := rfl

def ofSize (n s : Nat) : List (Fin n → Bool) :=
  (enum n).filter (fun S => decide (Network.Counting.count S=s))

theorem mem_ofSize {n s : Nat} (S : Fin n → Bool) :
    S∈ofSize n s ↔ Network.Counting.count S=s := by
  simp only [ofSize,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨mem_enum S,h⟩⟩

/-- Pascal counts, used only as a finite enumeration identity. -/
def chooseCount : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,s+1 => chooseCount n (s+1)+chooseCount n s

theorem ofSize_length (n s : Nat) : (ofSize n s).length=chooseCount n s := by
  induction n generalizing s with
  | zero => cases s <;> simp [ofSize,Network.Counting.count,Network.Counting.sum,chooseCount]
  | succ n ih =>
      cases s with
      | zero =>
          rw [ofSize,enum_succ,List.filter_append,List.length_append,
            List.filter_map,List.filter_map,List.length_map,List.length_map]
          simp only [Function.comp_def,count_cons,show bit false=0 from rfl,
            show bit true=1 from rfl,Nat.zero_add,Nat.add_comm 1,
            Nat.add_one_ne_zero,decide_false,filter_false,List.length_nil,Nat.add_zero]
          exact (ih 0).trans (by cases n <;> rfl)
      | succ s =>
          rw [ofSize,enum_succ,List.filter_append,List.length_append,
            List.filter_map,List.filter_map,List.length_map,List.length_map]
          simp only [Function.comp_def,count_cons,show bit false=0 from rfl,
            show bit true=1 from rfl,Nat.zero_add,Nat.add_comm 1,
            Nat.add_right_cancel_iff]
          change (ofSize n (s+1)).length+(ofSize n s).length=_
          rw [ih,ih]
          rfl

theorem chooseCount_le_pow (n s : Nat) : chooseCount n s≤n^s := by
  induction n generalizing s with
  | zero => cases s <;> simp [chooseCount]
  | succ n ih =>
      cases s with
      | zero => simp [chooseCount]
      | succ s =>
          calc
            chooseCount (n+1) (s+1)=chooseCount n (s+1)+chooseCount n s := rfl
            _≤n^(s+1)+n^s := Nat.add_le_add (ih (s+1)) (ih s)
            _=n^s*(n+1) := by simp [Nat.pow_succ,Nat.mul_add]
            _≤(n+1)^s*(n+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) s)
            _=(n+1)^(s+1) := (Nat.pow_succ _ _).symm

/-- At most n^s Boolean subsets have exactly s selected vertices. -/
theorem ofSize_length_le (n s : Nat) : (ofSize n s).length≤n^s := by
  rw [ofSize_length]
  exact chooseCount_le_pow n s

end MlkPsim.Expander.SeedSubsetCounting
