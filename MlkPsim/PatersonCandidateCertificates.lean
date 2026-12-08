import MlkPsim.PatersonCompletedCertificates

namespace MlkPsim.Network.Paterson
open DependentParallel

def terminalRow (r : Nat) (hr : 8≤r) (i : Fin (2^r)) := ((terminalCanonicalLayout r hr).split i).1
def terminalColumn (r : Nat) (hr : 8≤r) (i : Fin (2^r)) : Fin (terminalTreeWidth r) := ((terminalCanonicalLayout r hr).split i).2

theorem terminal_place_parts (r : Nat) (hr : 8≤r) (i : Fin (2^r)) :
    (terminalCanonicalLayout r hr).place (terminalRow r hr i) (terminalColumn r hr i)=i :=
  (terminalCanonicalLayout r hr).join_split i

theorem rectangular_cast_split_values (B W N : Nat) (h : B*W=N) (hW : 0<W) (i : Fin N) :
    (((Layout.castTotal h (Rectangular.layout B W hW)).split i).1.val=i.val/W) ∧
    (((Layout.castTotal h (Rectangular.layout B W hW)).split i).2.val=i.val%W) := by
  cases h
  exact ⟨rfl,rfl⟩

theorem terminalRow_val (r : Nat) (hr : 8≤r) (i : Fin (2^r)) : (terminalRow r hr i).val=i.val/terminalTreeWidth r :=
  (rectangular_cast_split_values _ _ _ (terminalRectangle_size r hr) (Nat.two_pow_pos _) i).1
theorem terminalColumn_val (r : Nat) (hr : 8≤r) (i : Fin (2^r)) : (terminalColumn r hr i).val=i.val%terminalTreeWidth r :=
  (rectangular_cast_split_values _ _ _ (terminalRectangle_size r hr) (Nat.two_pow_pos _) i).2

theorem terminalColumn_le (r : Nat) (hr : 8≤r) (i j : Fin (2^r)) (hij : i.val≤j.val)
    (hrow : terminalRow r hr i=terminalRow r hr j) : (terminalColumn r hr i).val≤(terminalColumn r hr j).val := by
  have he := congrArg Fin.val hrow
  rw [terminalRow_val,terminalRow_val] at he
  have h0 := Nat.div_add_mod i.val (terminalTreeWidth r)
  have h1 := Nat.div_add_mod j.val (terminalTreeWidth r)
  rw [he] at h0
  rw [terminalColumn_val,terminalColumn_val]
  omega

theorem reversedWire_order {n : Nat} (i j : Fin n) (hij : i.val≤j.val) : (reversedWire n j).val≤(reversedWire n i).val := by
  change n-1-j.val≤n-1-i.val
  omega
end MlkPsim.Network.Paterson

namespace MlkPsim.LK.PatersonCandidateCertificates
open Network Network.Paterson

def sameRow (r : Nat) (hr : 8≤r) (U : Wires (2^r)) (i j : Fin (2^r)) (hij : i.val≤j.val)
    (hrow : terminalRow r hr i=terminalRow r hr j) :
    Proof [((completedNetwork r hr).run U i).toLK] [((completedNetwork r hr).run U j).toLK] :=
  DAG.castProof (by rw [terminal_place_parts]) (by rw [hrow,terminal_place_parts])
    (PatersonCompletedCertificates.rowProof r hr U (terminalRow r hr i) (terminalColumn r hr i) (terminalColumn r hr j)
      (terminalColumn_le r hr i j hij hrow))

theorem sameRow_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) K (U : Wires (2^r)),1≤K → (∀a,(U a).size≤K) →
    ∀i j (hij : i.val≤j.val) (hrow : terminalRow r hr i=terminalRow r hr j),
      (sameRow r hr U i j hij hrow).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := PatersonCompletedCertificates.rowProof_polynomial
  refine ⟨C,d,hC,?_⟩
  intro r hr K U hK hU i j hij hrow
  simpa only [sameRow,DAG.castProof_symbols] using h r hr K U hK hU (terminalRow r hr i) (terminalColumn r hr i) (terminalColumn r hr j)
    (terminalColumn_le r hr i j hij hrow)

def largeProof (r : Nat) (hr : 8≤r) (U : Wires (2^r)) (i j : Fin (2^r)) (hij : i.val≤j.val)
    (hrow : terminalRow r hr (reversedWire (2^r) j)=terminalRow r hr (reversedWire (2^r) i)) :
    Proof [((candidateNetwork r).run U j).toLK] [((candidateNetwork r).run U i).toLK] :=
  DAG.castProof (by rw [candidateNetwork_run,ascendingCandidate,dif_pos hr])
    (by rw [candidateNetwork_run,ascendingCandidate,dif_pos hr])
    (sameRow r hr U (reversedWire (2^r) j) (reversedWire (2^r) i) (reversedWire_order i j hij) hrow)

theorem largeProof_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) K (U : Wires (2^r)),1≤K → (∀a,(U a).size≤K) →
    ∀i j (hij : i.val≤j.val) (hrow : terminalRow r hr (reversedWire (2^r) j)=terminalRow r hr (reversedWire (2^r) i)),
      (largeProof r hr U i j hij hrow).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := sameRow_polynomial
  refine ⟨C,d,hC,?_⟩
  intro r hr K U hK hU i j hij hrow
  simpa only [largeProof,DAG.castProof_symbols] using h r hr K U hK hU _ _ (reversedWire_order i j hij) hrow

def smallProof (r : Nat) (hr : ¬8≤r) (U : Wires (2^r)) (i j : Fin (2^r)) (hij : i.val≤j.val) :
    Proof [((candidateNetwork r).run U j).toLK] [((candidateNetwork r).run U i).toLK] :=
  DAG.castProof (by rw [candidateNetwork_run,ascendingCandidate,dif_neg hr]; rfl)
    (by rw [candidateNetwork_run,ascendingCandidate,dif_neg hr]; rfl)
    (SelectionSorterCertificates.prove U (reversedWire (2^r) j) (reversedWire (2^r) i) (reversedWire_order i j hij))

theorem smallProof_symbols (r K : Nat) (hr : ¬8≤r) (U : Wires (2^r)) (hK : 1≤K) (hU : ∀a,(U a).size≤K)
    (i j : Fin (2^r)) (hij : i.val≤j.val) :
    (smallProof r hr U i j hij).symbols≤K*NetworkChopCertificates.proofBudget (128*128) := by
  have hWidth : 2^r≤128 := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : r≤7)
  simpa only [smallProof,DAG.castProof_symbols] using SelectionSorterCertificates.prove_symbols 128 K hWidth U hK hU
    (reversedWire (2^r) j) (reversedWire (2^r) i) (reversedWire_order i j hij)
end MlkPsim.LK.PatersonCandidateCertificates
