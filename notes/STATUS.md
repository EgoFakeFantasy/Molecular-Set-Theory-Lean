# What the proofs say

This document separates the semantic choices from the results proved about them. The numbers in the [index](../source/R03-endpoint-index.tsv) refer to the reconstruction, not to numbering in the historical papers.

## Individuals and populations

* A capacity is an exhaustive duplicate-free list of a whole individual sort. It is **not** a per-state bound on an otherwise unbounded population of identities. Zero capacity is allowed. The state sort is not defined to be a powerset in the representation theorem: this is its conclusion from extensionality, empty, singleton and union.
* Selectors act on a pointed set. Arbitrary maps preserving the point do not all encode subsets. A direct image preserves binary intersections for every pair precisely for injections, and preserves the top element precisely for surjections.
* For the pure theory the Lean sentences F0–F3 plus the exact-size sentence are semantically equivalent to the finite diagram description. The code executes the checker on bit vectors, including size zero. Formal deductions use the description as premise; this is not a claim that a syntactic transformation from the four elementary premises to the diagram has also been implemented.
* The many-sorted deduction results use explicitly enumerated finite carriers and graphs of operations. The elementary proof system is defined independently of truth. M2 and M3 derive sentences from the finite class's characteristic sentence; they do not promise an algorithm for arbitrary infinite premise sets. The size counterexample uses the same designated state for every formula (one free parameter with one common interpretation, equivalently a state name). No particular coding of an arbitrary proof calculus is needed for the finite-support obstruction. The other noncompactness examples change the semantics by adding a common standard real or a common infinite path.

## Histories

* A graph has a finite set of actual event occurrences. Repeated labels, isolated events and zero-port events are permitted. A bijection must fix ordered boundary positions and preserve local port numbers and dated labels. Matching only the counts or the causal order would be weaker.
* The equations are the laws of a strict symmetric monoidal model plus zero-wait and successive-wait rules. Graph isomorphism is **not** an inference rule. T2 proves both directions. Its decision procedure takes finite well-typed expressions and exact equality tests.
* Retention is fixed independently at each event, with partial injective matching on ports of the same type. The chronological tapes record participation and issue/consumption. They contain more information than a list of snapshots. The finite supply in the realization theorem is for the given history, not a uniform bound for all histories.
* The snapshot convention is after all events at the given time. The final boundary includes its endpoint. A single common initial and final time is used for the trajectory example. Lifting an unclocked history requires a positive interval; arbitrary prescribed asynchronous boundary times need not work.
* Ordinary finite local tables also give a state functor on graph classes. They do not enforce a global fresh-name discipline, conservation or any additional domain constraint. The state functor is finite at each finite word if all local state sets are finite. The set of all words need not be finite.

## Observations, relations and controls

* Dynamic equivalence tests every allowed future continuation, including the identity. The quotient is universal among compatible onto representations preserving those tests. It is an ordinary functor: it is not asserted to preserve a monoidal product. Effective partition refinement has additional finite input hypotheses.
* Exact state maps, graded relations and stochastic controls have distinct laws of composition. The functional loop gives a retraction on a chosen subspace. Reversing a map does not by itself supply an inverse. An adjunction does not imply equivalence.
* The graded construction uses a specified commutative quantale and a chosen threshold construction. The homology proofs use coefficients in the field of two elements, ordinary unaugmented chains, and maps that include collapsed simplices. In the worked example integer grades are twice the displayed fractional grades.
* The stochastic results concern **expectations for every finite control word**, not equality of output laws. The state-space theorems are over real distributions. The exact elimination algorithm and portable certificates operate on rational data, with a separate justification of scalar extension. The minimal affine dimension result assumes an affine competitor; it is not a lower bound on arbitrary encodings.
* These are proofs about mathematical models. The project neither identifies historical theories up to formal equivalence nor verifies empirical mechanisms. It contains no claim of a priority result for standard categorical, automata-theoretic, linear-algebraic or homological constructions.
