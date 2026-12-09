# MLK polynomially simulates LK

This Lean 4 development proves that monotone propositional LK with shared
inferences (Dag-MLK) polynomially simulates ordinary propositional Dag-LK
on negation-free end-sequents. The closed theorem is
[`MlkPsim.DagMLK.polynomialLKSimulation`](MlkPsim/Simulation/Polynomial.lean).

ChatGPT carried out this Lean mechanisation under the guidance of Anupam Das.

For some fixed natural numbers `C` and `d`, any ordinary Dag-LK proof `p`
of a positive sequent `Γ ⊢ Δ` has a Dag-MLK proof `q` of the same sequent
with `q.symbols ≤ C * (p.symbols + 1)^d`.

Positive formulas use atoms, conjunction, disjunction, and the constants
`⊤` and `⊥`. The LK proof may use negation and sharing internally.
The calculi represent contexts as lists and implement exchange, contraction,
and weakening by context inclusion. The size of an inference line is the
sum of the sizes of the formulas on both sides, plus one. The target size
sums over the primitive inferences written in the Dag's blocks. A reference
to an earlier line adds no symbols, and each use of a newly written local
fragment is charged in full. The statement bounds proof size.

## Build and check

Install [Elan](https://github.com/leanprover/elan) and run these commands
from the repository root. The toolchain file pins Lean 4.19.0. Lake has no
external package dependencies.

```sh
lake build
```

The build reports the theorem's axiom dependencies. You can also import
the project and inspect the theorem from a Lean file of your own.

```lean
import MlkPsim

#check MlkPsim.DagMLK.polynomialLKSimulation
#print axioms MlkPsim.DagMLK.polynomialLKSimulation
```

## Construction

1. [Dag-LK preprocessing](MlkPsim/Proofs/DAGLK.lean) makes an ordinary LK
   tree proof with cubic symbol overhead by accumulating the earlier lines
   as a conjunction. The simulation converts this proof to negation
   normal form and compresses its atom names.
2. [The certified sorter](MlkPsim/Sorting/CertifiedSorter.lean) gives a
   logarithmic-depth comparator network on a power-of-two number of
   wires. Its certificates are actual ordinary LK proofs of the order of
   the unfolded outputs, with a uniform polynomial symbol bound. The
   simulation fixes one such network and pads unused inputs with false.
3. [The slice library](MlkPsim/Sorting/SliceLibrary.lean) increases the
   active width one atom at a time. The two cofactors of each padded or
   pinned order sequent use the preceding stage's alphabet. Translate their
   LK proofs using references to that stage's certificates, then combine
   the cofactors by positive cuts. Pulling the pinned order comparisons
   back through the comparators supplies the rank-shift sequents for the
   new slice certificates. Each stage adds polynomially many symbols.
4. [The slice translation](MlkPsim/Simulation/SliceBlocks.lean) replaces
   negative literals by positive pseudocomplements on each threshold
   slice. It uses the library to simulate the atomic negation rules.
   Consecutive slices are combined by cuts. Removing the constant guards
   and restoring the original atom names gives the exact end-sequent.

## Relation to the literature

This development gives a direct propositional adaptation of the constructions
behind the known polynomial simulation.

- **Atserias, Galesi, and Pudlák (2002)** give the threshold-slice reduction
  (Lemma 6) and obtain a quasipolynomial simulation. [Monotone simulations of non-monotone proofs](https://doi.org/10.1016/S0022-0000(02)00020-X).
- **Jeřábek (2011)** proves the conditional simulation in Theorem 5.5.
  Assumption 3.2 asks for a uniformly defined family of bounded-degree
  bipartite expanders, with expansion at every width provable in
  $\mathsf{VNC}^{1}_{*}$. Jeřábek uses the expanders to construct halvers
  (Lemma 3.4), formalises Paterson's variant of the AKS sorting network
  (Theorem 4.12), and translates bounded-arithmetic proofs of the relevant
  threshold properties into short Frege proofs. [A sorting network in bounded arithmetic](https://users.math.cas.cz/~jerabek/papers/aks.pdf#page=23).
- **Buss, Kabanets, Kolokolova, and Koucký (2020)** discharge Assumption 3.2
  in the weaker theory $\mathsf{VNC}^{1}$ (Theorem 33). Combining their
  expander theorem with Jeřábek's conditional result gives the unconditional
  simulation (Theorem 36 in Section 7). The January 2017 version numbers
  these Theorems 6.10 and 7.3. [Expander construction in VNC¹](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Expanders/Expanders.pdf#page=33) · [2017 version](https://www.cs.sfu.ca/~kabanets/papers/expanders.pdf).

The Lean sorter uses the graph operations of Buss, Kabanets, Kolokolova, and
Koucký and Jeřábek's expander-to-halver argument for the Paterson network.
Lean constructs polynomial-size ordinary LK derivations directly for the
expansion and counting steps and for the order of the unfolded outputs.
[Expansion proofs](MlkPsim/RecursiveExpansionPolynomial.lean) · [Output-order proofs](MlkPsim/PatersonGlobalOrder.lean).

The Lean proof derives the threshold-slice rank shifts
$T_k[x_i:=0] \vdash T_{k+1}[x_i:=1]$ by pulling the pinned output comparisons
back through the comparators. The Dag stores these certificates so that
subsequent slices can cite them.
[Rank-shift proofs](MlkPsim/Sorting/CertificateBlocks.lean) · [Shared library](MlkPsim/Sorting/SliceLibrary.lean).

[MIT licence](LICENSE).
