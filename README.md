# Molecular Set Theory in Lean 4

[中文](README.zh-CN.md) | [English](README.md)

A count tells us how many molecules are present. It does not tell us which ones took part in an event.

Here is a sharper version of the problem. Two individuals of the same kind are present at the start of a history. One takes part in the first event. In one version it takes part again; in the other version its partner takes the second turn. Even if you had the **entire set of named individuals at every instant**, you could not distinguish the two histories. But one event graph contains an edge from the first event to the second and the other does not. The difference survives every permitted renaming.

That example is checked here for [discrete time](extended/MSTMath/HistoryExample.lean) and [every real time](extended/MSTMath/ContinuousHistory.lean). It explains why there are separate theorems in this project about states, histories and what an observer can recover.

## Where the questions came from

Anthony F. Bartholomay introduced molecular set theory in a series of papers in the *Bulletin of Mathematical Biophysics*. The [first paper (1960)](https://doi.org/10.1007/BF02478351) asked how to represent reaction mechanisms mathematically. The series continued with [a theory of sets (1965)](https://doi.org/10.1007/BF02477280) and [wide-sense kinetics (1971)](https://doi.org/10.1007/BF02476779).

In the tradition of relational biology, Ion C. Baianu studied how structures and transformations fit together. His [1980 paper](https://doi.org/10.1007/BF02460794) concerns natural transformations of organismic structures. For the molecular questions here, the most direct sources are his [*Natural Transformation Models in Molecular Biology*](https://web-archive.southampton.ac.uk/cogprints.org/3675/1/Naturaltransfmolbionu6.pdf) (a 1983 report in its revised 2004 form) and his entries [*Molecular Set Theory*](https://planetmath.org/molecularsettheory) and [*Category of Molecular Sets*](https://planetmath.org/categoryofmolecularsets).

The historical texts leave choices to the reader. For instance, a subset of a finite set is not automatically an endomorphism of that set. We add an absence marker and prove exactly which endomorphisms encode subsets. When a changing readout cannot be natural as a map into a constant space, we give it a different target: the results of **all future experiments**.

This repository formalizes one finite mathematical reconstruction of those questions, developed with AI assistance. The choices and proofs are ours to account for. We do not claim that these definitions were in the original papers, or that this is the only possible reconstruction.

## What you can check

| Question | Entry point |
| --- | --- |
| When do four elementary membership laws force a full powerset? | [Population](MST/Population.lean), [the first-order theory and its bit-vector model](extended/MSTMath/PopulationTheory.lean) |
| When do two expressions describe the same physical history? | [Raw equations](MST/DiagramSyntax.lean), [both directions of T2](extended/MSTMath/GraphCompleteness.lean), [the universal property](extended/MSTMath/GraphUniversal.lean) |
| Can a history be recovered from a sufficiently detailed record? | [Reading a name tape](MST/Transcript.lean), [round trips](extended/MSTMath/Journal.lean), [snapshots](extended/MSTMath/Snapshots.lean) |
| What information survives a change of clock? | [Erasure and nonfaithfulness](MST/ForgetTime.lean), [real-time lifts and their limits](extended/MSTMath/Retiming.lean) |
| What is the coarsest exact observation quotient? | [Future behaviour](MST/Future.lean), [finite separation](extended/MSTMath/Separators.lean), [local tables on physical graphs](extended/MSTMath/TableNetworks.lean) |
| Does a regeneration loop make all functions invertible? | [A finite retraction](MST/Loop.lean), [the function-space obstruction](extended/MSTMath/FunctionSpaces.lean) |
| What can one say about approximation and graded relations? | [Minimax error](extended/MSTMath/RealObservation.lean), [persistent homology](extended/MSTMath/Persistence.lean), [a triangle whose cycle disappears](extended/MSTMath/Triangle.lean) |
| How many affine coordinates suffice for all future expected readings? | [Minimality](extended/MSTMath/AffineMinimum.lean), [exact rational certificates](extended/MSTMath/PlanCertificate.lean), [worked examples](extended/MSTMath/ControlExamples.lean) |
| Which finite semantics support completeness and compactness? | [Typed deductions](MST/Deduction.lean), [finite diagram proofs](MST/DiagramProofs.lean), [one shared population parameter](extended/MSTMath/Thresholds.lean) |

The [proof index](source/R03-endpoint-index.tsv) lists individual results by section. The [scope notes](notes/STATUS.md) spell out finiteness assumptions, what is executable and what is not implied. In particular, equivalence of future expectations is not equality of probability laws. There is no assertion of empirical validation.

## Reproduce the checks

Install the Lean toolchain specified in [lean-toolchain](lean-toolchain). The core library uses only Lean's own libraries. The second package pins mathlib and its dependencies in [its manifest](extended/lake-manifest.json). The scripts use a POSIX shell and Python 3.

```sh
# From the repository root, with a working Lean and Lake installation:
sh audit/verify.sh
cd extended
# Optional: fetch mathlib's precompiled dependencies to save build time.
lake exe cache get
sh verify.sh
```

Both projects use Lean 4.37.1. The extension pins Mathlib v4.37.1. Both scripts require Python 3. They replay each compiled module with `leanchecker` and send every project theorem, including private ones, together with its dependencies to the independent Lean4Lean kernel through Lean's export format.

The first script builds the core in a temporary directory. The second builds the mathematical extensions against the local core. For a fully clean project build, start from a fresh checkout. The two audit lists expose the dependencies of [core](audit/Axioms.lean) and [extended](extended/Axioms.lean) results individually. A [separate scan](audit/All.lean) checks **every project declaration** in the imported modules, including generated declarations, for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The scripts also run Lean's `leanchecker --fresh` on the aggregate imports. These checks establish what follows from the Lean definitions. Whether those definitions capture the intended question still needs a reader's judgment.
