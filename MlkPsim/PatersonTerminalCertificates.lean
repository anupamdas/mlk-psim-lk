import MlkPsim.PatersonTerminalCleanup
import MlkPsim.SelectionSorterCertificates

namespace MlkPsim.LK.PatersonTerminalCertificates
open Network Network.Paterson

def prove (r : Nat) (hr : 8≤r) (U : Wires (2^r)) (b : Fin (stageEnumeration r (meetingTime r)).values.length)
    (i j : Fin (terminalWidths r hr b)) (hij : i.val≤j.val) :
    Proof [((terminalNetwork r hr).run U ((terminalLayout r hr).place b i)).toLK]
      [((terminalNetwork r hr).run U ((terminalLayout r hr).place b j)).toLK] :=
  DAG.castProof (by rw [terminalNetwork_run]; rfl) (by rw [terminalNetwork_run]; rfl)
    (SelectionSorterCertificates.prove (fun a => U ((terminalLayout r hr).place b a)) i j hij)

theorem prove_symbols (r K : Nat) (hr : 8≤r) (U : Wires (2^r)) (hK : 1≤K) (hU : ∀a,(U a).size≤K)
    (b : Fin (stageEnumeration r (meetingTime r)).values.length) (i j : Fin (terminalWidths r hr b)) (hij : i.val≤j.val) :
    (prove r hr U b i j hij).symbols≤K*NetworkChopCertificates.proofBudget (450*450) := by
  simpa only [prove,DAG.castProof_symbols] using SelectionSorterCertificates.prove_symbols 450 K (terminalWidths_bound r hr b)
    (fun a => U ((terminalLayout r hr).place b a)) hK (fun a => hU _) i j hij
end MlkPsim.LK.PatersonTerminalCertificates
