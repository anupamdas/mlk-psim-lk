import MlkPsim.Network
import MlkPsim.LK

/-!
An actual network layer as a sequence of finite comparators. Each high wire
contributes its comparator, and each other position contributes an identity.
The exact prefix invariant prevents repeated formula growth within a layer.
-/
namespace MlkPsim.LK.LayerComparatorSequence

abbrev Step (m : Nat) := Fin m × Fin m

def act {m : Nat} (s : Step m) (f : Fin m → Formula) (k : Fin m) : Formula :=
  if s.1=s.2 then f k
  else if k=s.1 then .disj (f s.1) (f s.2)
  else if k=s.2 then .conj (f s.1) (f s.2)
  else f k

abbrev compare := @act

def run {m : Nat} : List (Step m) → (Fin m → Formula) → Fin m → Formula
  | [], f => f
  | s::ss, f => run ss (act s f)

def prefixRun {m : Nat} (ss : List (Step m)) (k : Nat) (f : Fin m → Formula) : Fin m → Formula :=
  run (ss.take k) f

def layerRun {m : Nat} (l : Network.Layer m) (f : Fin m → Formula) (i : Fin m) : Formula :=
  if l.partner i=i then f i
  else if l.high i then .disj (f i) (f (l.partner i))
  else .conj (f (l.partner i)) (f i)

def Selected {m : Nat} (l : Network.Layer m) (i : Fin m) : Prop :=
  l.partner i≠i ∧ l.high i=true

instance {m : Nat} (l : Network.Layer m) (i : Fin m) : Decidable (Selected l i) :=
  inferInstanceAs (Decidable (l.partner i≠i ∧ l.high i=true))

def schedule {m : Nat} (l : Network.Layer m) (i : Fin m) : Step m :=
  if Selected l i then (i,l.partner i) else (i,i)

def comparators {m : Nat} (l : Network.Layer m) : List (Step m) := List.ofFn (schedule l)

@[simp] theorem comparators_length {m : Nat} (l : Network.Layer m) : (comparators l).length=m := by
  simp [comparators]

theorem run_append {m : Nat} (ss ts : List (Step m)) (f : Fin m → Formula) :
    run (ss++ts) f=run ts (run ss f) := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append,run,ih]

theorem prefix_succ {m : Nat} (l : Network.Layer m) (f : Fin m → Formula)
    (n : Nat) (hn : n<m) :
    prefixRun (comparators l) (n+1) f=act (schedule l ⟨n,hn⟩) (prefixRun (comparators l) n f) := by
  simp only [prefixRun,List.take_succ,run_append,comparators,List.getElem?_ofFn,hn,↓reduceDIte,
    Option.toList_some,run]

theorem layerRun_toLK {m : Nat} (l : Network.Layer m) (f : Network.Wires m) :
    layerRun l (fun i => (f i).toLK)=fun i => (l.run f i).toLK := by
  funext i
  unfold layerRun Network.Layer.run
  split
  · rfl
  · split <;> rfl

/-- The high wire of a nontrivial pair. Fixed wires select themselves. -/
def owner {m : Nat} (l : Network.Layer m) (i : Fin m) : Fin m :=
  if l.high i then i else l.partner i

theorem owner_selected {m : Nat} (l : Network.Layer m) (i : Fin m)
    (hi : l.partner i≠i) : Selected l (owner l i) := by
  cases hh : l.high i with
  | false =>
    have hp := l.high_partner i hi
    simp only [hh,Bool.not_false] at hp
    simpa only [owner,hh,Bool.false_eq_true,↓reduceIte] using
      (show Selected l (l.partner i) from ⟨l.partner_ne i hi,hp⟩)
  | true => simpa only [owner,hh,↓reduceIte] using (show Selected l i from ⟨hi,hh⟩)

theorem owner_eq_cases {m : Nat} (l : Network.Layer m) (i a : Fin m)
    (h : owner l i=a) : i=a ∨ i=l.partner a := by
  unfold owner at h
  split at h
  · exact Or.inl h
  · exact Or.inr (by simpa only [l.partner_partner] using congrArg l.partner h)

theorem owner_partner_high {m : Nat} (l : Network.Layer m) (a : Fin m)
    (ha : Selected l a) : owner l (l.partner a)=a := by
  have hp := l.high_partner a ha.1
  simp only [ha.2,Bool.not_true] at hp
  simp [owner,hp,l.partner_partner]

/-- The exact state after processing the high indices below `n`. -/
def processed {m : Nat} (l : Network.Layer m) (f : Fin m → Formula)
    (n : Nat) (i : Fin m) : Formula :=
  if (owner l i).val<n then layerRun l f i else f i

theorem processed_step {m : Nat} (l : Network.Layer m) (f : Fin m → Formula) (a : Fin m) :
    act (schedule l a) (processed l f a.val)=processed l f (a.val+1) := by
  by_cases ha : Selected l a
  · have hne : a≠l.partner a := Ne.symm ha.1
    have hoa : owner l a=a := by simp [owner,ha.2]
    have hop := owner_partner_high l a ha
    have hfa : processed l f a.val a=f a := by simp [processed,hoa]
    have hfp : processed l f a.val (l.partner a)=f (l.partner a) := by simp [processed,hop]
    have hlow := l.high_partner a ha.1
    simp only [ha.2,Bool.not_true] at hlow
    funext i
    by_cases hi : i=a
    · subst i
      simp [schedule,ha,act,hne,hfa,hfp,processed,hoa,hop,layerRun,ha.1,ha.2]
    · by_cases hip : i=l.partner a
      · subst i
        simp [schedule,ha,act,hne,ha.1,hfa,hfp,processed,hoa,hop,layerRun,
          l.partner_partner,l.partner_ne a ha.1,hlow]
      · have ho : owner l i≠a := by
          intro he
          exact (owner_eq_cases l i a he).elim hi hip
        have hv : (owner l i).val≠a.val := fun he => ho (Fin.ext he)
        have he : (owner l i).val<a.val+1 ↔ (owner l i).val<a.val := by omega
        simp [schedule,ha,act,hne,hi,hip,processed,he]
  · simp only [schedule,if_neg ha,act,↓reduceIte]
    funext i
    by_cases hi : l.partner i=i
    · simp [act,processed,layerRun,hi]
    · have ho : owner l i≠a := by
        intro he
        exact ha (he ▸ owner_selected l i hi)
      have hv : (owner l i).val≠a.val := fun he => ho (Fin.ext he)
      have he : (owner l i).val<a.val+1 ↔ (owner l i).val<a.val := by omega
      simp [act,processed,he]

theorem prefix_processed {m : Nat} (l : Network.Layer m) (f : Fin m → Formula) (n : Nat) :
    prefixRun (comparators l) n f=processed l f n := by
  induction n with
  | zero => funext i; simp [prefixRun,run,processed]
  | succ n ih =>
    by_cases hn : n<m
    · rw [prefix_succ l f n hn,ih]
      exact processed_step l f ⟨n,hn⟩
    · have hn' : m≤n := by omega
      have hlen : (comparators l).length≤n := by simp; exact hn'
      have hlen' : (comparators l).length≤n+1 := by simp; omega
      have he : prefixRun (comparators l) (n+1) f=prefixRun (comparators l) n f := by
        simp only [prefixRun,List.take_of_length_le hlen,List.take_of_length_le hlen']
      rw [he,ih]
      funext i
      have ho := (owner l i).isLt
      have h1 : (owner l i).val<n := by omega
      have h2 : (owner l i).val<n+1 := by omega
      simp [processed,h1,h2]

theorem run_comparators {m : Nat} (l : Network.Layer m) (f : Fin m → Formula) :
    run (comparators l) f=layerRun l f := by
  have h := prefix_processed l f m
  simp only [prefixRun,show m=(comparators l).length from (comparators_length l).symm,
    List.take_length] at h
  rw [h]
  funext i
  simp [processed,comparators_length,(owner l i).isLt]

theorem layerRun_bounded {m : Nat} (l : Network.Layer m) (f : Fin m → Formula)
    (K : Nat) (hf : ∀ i, (f i).size≤K) (i : Fin m) : (layerRun l f i).size≤2*K+1 := by
  have h1 := hf i
  have h2 := hf (l.partner i)
  unfold layerRun
  split
  · omega
  · split <;> simp only [Formula.size] <;> omega

/-- Every actual prefix has only one layer's formula growth. -/
theorem prefix_bounded {m : Nat} (l : Network.Layer m) (f : Fin m → Formula)
    (K : Nat) (hf : ∀ i, (f i).size≤K) (n : Nat) (i : Fin m) :
    (prefixRun (comparators l) n f i).size≤2*K+1 := by
  rw [prefix_processed]
  unfold processed
  split
  · exact layerRun_bounded l f K hf i
  · have h := hf i; omega

end MlkPsim.LK.LayerComparatorSequence
