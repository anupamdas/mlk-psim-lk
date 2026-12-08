import MlkPsim.Proofs.DagMLK

namespace MlkPsim.DagMLK

/-- A batch preserves references to the old proof and records a reference
to each newly derived sequent. Its budget charges each block once. -/
structure Added {priorHistory : List Sequent} (initial : Dag priorHistory) {ι : Type}
    (target : ι → Sequent) (keys : List ι) (budget : Nat) where
  history : List Sequent
  dag : Dag history
  prior : RefMap priorHistory history
  result : ∀ i, i ∈ keys → Ref history (target i).left (target i).right
  size_le : dag.symbols ≤ initial.symbols + keys.length * budget

def Dag.addBatch {history : List Sequent} (initial : Dag history) {ι : Type} [DecidableEq ι]
    (target : ι → Sequent) (body : ∀ i, Block history (target i).left (target i).right)
    (budget : Nat) (bound : ∀ i, (body i).symbols ≤ budget) :
    (keys : List ι) → Added initial target keys budget
  | [] => ⟨history, initial, (fun r => r), (fun _ h => nomatch h), by simp⟩
  | key :: rest => by
    let added := addBatch initial target body budget bound rest
    let block := (body key).renumber added.prior
    refine ⟨_, .add added.dag block, (fun r => .earlier (added.prior r)), ?_, ?_⟩
    · intro i hi
      by_cases he : i = key
      · subst i
        exact .latest
      · exact .earlier (added.result i ((List.mem_cons.mp hi).resolve_left he))
    · have hp := added.size_le
      have hk := bound key
      simp only [Dag.symbols, block, Block.renumber_symbols, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega

end MlkPsim.DagMLK
