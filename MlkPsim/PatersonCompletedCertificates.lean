import MlkPsim.PatersonCompletedNetwork
import MlkPsim.PatersonTerminalCertificates
import MlkPsim.NetworkProofAmplification

namespace MlkPsim.LK.PatersonCompletedCertificates
open Network Network.Paterson

def localIndex (r : Nat) (hr : 8≤r) (b : Fin (terminalRowCount r)) (i : Fin (terminalTreeWidth r)) :
    Fin (terminalWidths r hr (terminalColdIndex r b)) := Fin.cast (terminalColdIndex_width r hr b).symm i

def rowProof (r : Nat) (hr : 8≤r) (U : Wires (2^r)) (b : Fin (terminalRowCount r))
    (i j : Fin (terminalTreeWidth r)) (hij : i.val≤j.val) :
    Proof [((completedNetwork r hr).run U ((terminalCanonicalLayout r hr).place b i)).toLK]
      [((completedNetwork r hr).run U ((terminalCanonicalLayout r hr).place b j)).toLK] :=
  DAG.castProof (by rw [completedNetwork_place_run,terminalRootLayout_place]; rfl)
    (by rw [completedNetwork_place_run,terminalRootLayout_place]; rfl)
    (PatersonTerminalCertificates.prove r hr ((stagedNetwork r hr).run U) (terminalColdIndex r b)
      (localIndex r hr b i) (localIndex r hr b j) hij)

theorem rowProof_symbols (r K : Nat) (hr : 8≤r) (U : Wires (2^r)) (hK : 1≤K) (hU : ∀a,(U a).size≤K)
    (b : Fin (terminalRowCount r)) (i j : Fin (terminalTreeWidth r)) (hij : i.val≤j.val) :
    (rowProof r hr U b i j hij).symbols≤(2^(stagedNetwork r hr).depth*(2*K))*NetworkChopCertificates.proofBudget (450*450) := by
  have hOut (a) : ((stagedNetwork r hr).run U a).size≤2^(stagedNetwork r hr).depth*(2*K) := by
    have hs := (stagedNetwork r hr).sizeSucc_bound U (2*K) (by intro x; have h := hU x; omega) a
    omega
  simpa only [rowProof,DAG.castProof_symbols] using PatersonTerminalCertificates.prove_symbols r _ hr ((stagedNetwork r hr).run U)
    (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) hOut (terminalColdIndex r b) (localIndex r hr b i) (localIndex r hr b j) hij

theorem scale_reorder (h K B : Nat) : (2^h*(2*K))*B=2^h*(2*B*K) := by ac_rfl

theorem power_amplification (D B : Nat) : ∃C d : Nat,1≤C ∧ ∀r h K,h≤D*(r+1) →
    (2^h*(2*K))*B≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := NetworkProofAmplification.polynomial D (2*B) 0
  refine ⟨C,d,hC,?_⟩
  intro r hDepth K hd
  have hp := Nat.pow_le_pow_left (by decide : 2≤20) hDepth
  have hm := Nat.mul_le_mul_right (2*B*K) hp
  have hh := h r hDepth K hd
  simp only [Nat.pow_zero,Nat.mul_one,Nat.mul_assoc] at hh
  rw [scale_reorder]
  exact Nat.le_trans hm (by simpa only [Nat.mul_assoc] using hh)

theorem rowProof_polynomial : ∃C d : Nat,1≤C ∧ ∀r (hr : 8≤r) K (U : Wires (2^r)),1≤K → (∀a,(U a).size≤K) →
    ∀b i j (hij : i.val≤j.val),(rowProof r hr U b i j hij).symbols≤C*(2^r)^d*K := by
  obtain ⟨C,d,hC,h⟩ := power_amplification (stagedDepthConstant 600) (NetworkChopCertificates.proofBudget (450*450))
  refine ⟨C,d,hC,?_⟩
  intro r hr K U hK hU b i j hij
  exact Nat.le_trans (rowProof_symbols r K hr U hK hU b i j hij)
    (h r (stagedNetwork r hr).depth K (stagedNetwork_depth r hr))

end MlkPsim.LK.PatersonCompletedCertificates
