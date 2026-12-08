# Polynomial simulation of LK by DAG-MLK

This Lean 4 development proves that monotone propositional LK with shared
inferences (DAG-MLK) polynomially simulates ordinary propositional DAG-LK
on negation-free end-sequents. The closed theorem is
[`MlkPsim.DagMLK.polynomialLKSimulation`](MlkPsim/Simulation/Polynomial.lean).

For some fixed natural numbers `C` and `d`, any ordinary DAG-LK proof `p`
of a positive sequent `Γ ⊢ Δ` has a DAG-MLK proof `q` of the same sequent
with `q.symbols ≤ C * (p.symbols + 1)^d`.

Positive formulas use atoms, conjunction, disjunction, and the constants
`⊤` and `⊥`. The LK proof may use negation and sharing internally.
The calculi represent contexts as lists and implement exchange, contraction,
and weakening by context inclusion. The size of an inference line is the
sum of the sizes of the formulas on both sides, plus one. The target size
sums over the primitive inferences written in the DAG's blocks. A reference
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

1. [DAG-LK preprocessing](MlkPsim/Proofs/DAGLK.lean) makes an ordinary LK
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

The threshold-slice reduction builds on Atserias, Galesi, and Pudlák
([2002](https://doi.org/10.1016/S0022-0000(02)00020-X)). Buss, Kabanets,
Kolokolova, and Koucký ([2020](https://doi.org/10.1016/j.apal.2020.102796))
proved the polynomial simulation using bounded arithmetic to certify the
sorting construction. Here the sorter certificates and simulation are
constructed within the formalised propositional calculi.

[MIT licence](LICENSE).
