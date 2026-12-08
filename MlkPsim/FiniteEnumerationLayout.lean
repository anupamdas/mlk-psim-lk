import MlkPsim.DependentNetworkParallel

namespace MlkPsim.Network.DependentParallel

structure Enumeration (α : Type) where
  values : List α
  nodup : values.Nodup
  complete : ∀a,a∈values
namespace Enumeration
variable {α : Type} [BEq α] [LawfulBEq α]
def read (e : Enumeration α) (i : Fin e.values.length) : α := e.values[i.val]'i.isLt
def index (e : Enumeration α) (a : α) : Fin e.values.length := ⟨e.values.idxOf a,List.idxOf_lt_length (e.complete a)⟩
theorem read_index (e : Enumeration α) (a : α) : e.read (e.index a)=a := by
  have h := FiniteListPermutation.get_idxOf e.values a (e.complete a)
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length (e.complete a))] at h
  exact Option.some.inj h
omit [BEq α] [LawfulBEq α] in
theorem read_injective (e : Enumeration α) (i j : Fin e.values.length) (h : e.read i=e.read j) : i=j := by
  apply Fin.ext
  apply List.getElem?_inj i.isLt e.nodup
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
  exact congrArg some h
theorem index_read (e : Enumeration α) (i : Fin e.values.length) : e.index (e.read i)=i :=
  e.read_injective _ _ (e.read_index (e.read i))
end Enumeration

variable {B N : Nat} {w : Fin B → Nat}
instance : DecidableEq (Port w) := by
  intro p q
  cases p with
  | mk b i =>
    cases q with
    | mk c j =>
      by_cases h : b=c
      · subst c
        by_cases hij : i=j
        · exact isTrue (by cases hij; rfl)
        · exact isFalse (fun hs => hij (eq_of_heq (Sigma.mk.inj hs).2))
      · exact isFalse (fun hs => h (congrArg Sigma.fst hs))
def enumeratedLayout (e : Enumeration (Port w)) (hlen : e.values.length=N) : Layout w N where
  split i := e.read ⟨i.val,by rw [hlen]; exact i.isLt⟩
  join p := ⟨(e.index p).val,by rw [←hlen]; exact (e.index p).isLt⟩
  split_join p := by change e.read (e.index p)=p; exact e.read_index p
  join_split i := by
    apply Fin.ext
    exact congrArg (@Fin.val e.values.length) (e.index_read ⟨i.val,by rw [hlen]; exact i.isLt⟩)

def blockPorts (w : Fin B → Nat) (bs : List (Fin B)) : List (Port w) :=
  bs.flatMap (fun b => (List.finRange (w b)).map (fun i => (⟨b,i⟩ : Port w)))
theorem blockPorts_mem (w : Fin B → Nat) (bs : List (Fin B)) (p : Port w) (hp : p.1∈bs) : p∈blockPorts w bs := by
  apply List.mem_flatMap.mpr
  refine ⟨p.1,hp,?_⟩
  apply List.mem_map.mpr
  exact ⟨p.2,FiniteListPermutation.finRange_mem p.2,rfl⟩
theorem blockPorts_nodup (w : Fin B → Nat) (bs : List (Fin B)) (hn : bs.Nodup) : (blockPorts w bs).Nodup := by
  induction bs with
  | nil => exact List.Pairwise.nil
  | cons b bs ih =>
    have hc := List.pairwise_cons.mp hn
    change ((List.finRange (w b)).map (fun i => (⟨b,i⟩ : Port w))++blockPorts w bs).Nodup
    apply List.pairwise_append.mpr
    refine ⟨?_,ih hc.2,?_⟩
    · apply List.pairwise_map.mpr
      apply (FiniteListPermutation.finRange_nodup (w b)).imp
      intro i j hij he
      exact hij (eq_of_heq (Sigma.mk.inj he).2)
    · intro p hp q hq he
      obtain ⟨i,_hi,hpi⟩ := List.mem_map.mp hp
      obtain ⟨c,hcMem,hcq⟩ := List.mem_flatMap.mp hq
      obtain ⟨j,_hj,hqj⟩ := List.mem_map.mp hcq
      have hbc : b=c := by
        have h := congrArg Sigma.fst he
        simpa only [←hpi,←hqj] using h
      exact hc.1 c hcMem hbc
theorem blockPorts_length (w : Fin B → Nat) (bs : List (Fin B)) : (blockPorts w bs).length=(bs.map w).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa only [blockPorts,List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,List.map_cons,List.sum_cons] using congrArg (fun n => w b+n) ih
def portEnumeration (w : Fin B → Nat) : Enumeration (Port w) where
  values := blockPorts w (List.finRange B)
  nodup := blockPorts_nodup w _ (FiniteListPermutation.finRange_nodup B)
  complete p := blockPorts_mem w _ p (FiniteListPermutation.finRange_mem p.1)
def totalWidth (w : Fin B → Nat) := ((List.finRange B).map w).sum
def canonicalLayout (w : Fin B → Nat) : Layout w (totalWidth w) :=
  enumeratedLayout (portEnumeration w) (blockPorts_length w _)
end MlkPsim.Network.DependentParallel
