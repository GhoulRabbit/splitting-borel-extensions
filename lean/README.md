# Scope of the Lean proofs

[Splitting Borel extensions by Fréchet spaces](../paper.pdf), version 1.0. There are seven proof modules and one aggregate import.

## Build

With Lean 4.19.0, Lake and Python 3.11 or later, run these commands in this directory. The Mathlib commit is fixed in [lakefile.toml](lakefile.toml).

```sh
lake update
lake exe cache get
lake build
lake env python -B verify.py --report rerun.txt
```

[verify.py](verify.py) copies the proof sources to a fresh directory, takes Mathlib and its dependencies from the Lean search path, rebuilds with warnings treated as errors and inspects the axioms of every named theorem. The [included log](verification.txt) gives the compiler version, source hashes and axiom lists. An independent build from a different checkout may have a different version header.

## Formal statements and hypotheses

* [Dyadic](TailSplit/Dyadic.lean) checks the double identity, the one-step and finite telescoping identities, norm summability, and the primitive formula on an additive abelian group with values in a real Banach space. The defect is assumed symmetric, bounded and subject to the cocycle identity. The local reduction to such a defect and the extension off an open subgroup use additional arguments in Section 3.
* [Diagonal](TailSplit/Diagonal.lean) checks the quantifiers in the diagonal step. Each block may have its own index type. Rowwise eventual liftability plus eventual coherence gives one lift per entry that works on the tail of every row. No uniform tail is assumed.
* [Criterion](TailSplit/Criterion.lean) checks both directions of (7) of Theorem 4.1, including the additivity and measurability of the corrections used to glue the primitives. The hypotheses include measurable primitives at each Banach level, measurable additive bonding maps, inverse-limit recovery and separation, and the tail, uniqueness and interpolation properties of measurable additive maps obtained in the paper from Lemma 3.2. The measurable structures are parameters in this theorem.
* [Weights](TailSplit/Weights.lean) checks the transfer from real cutoffs to weighted matching in Theorem 4.3. Under monotone bounds and agreement at active heights it proves the weighted sum is exactly the original vector. The choice of local primitives and the partitions of unity are made in the paper.
* [Channels](TailSplit/Channels.lean) checks the two-level reduction once the separator implications are available, the finite-exception argument for combining countably many relative tests, and the disjoint-pieces part of the liminf lemma. It does not formalize Borel determinacy or pointclass separation.
* [Gap](TailSplit/Gap.lean) checks the final kernel inclusion of Lemma 6.2 for continuous linear maps on an arbitrary real normed space. The dense set is the image of the original Fréchet space. The local closure bound comes from the Solecki subgroup argument in the paper.
* [Spikes](TailSplit/Spikes.lean) checks convergence of the spike sequence in Lemma 6.3, allowing any injective schedule, arbitrary strictly positive heights tending to zero and infinitely many unused positions. Finitely many failures in each row are necessary and sufficient.

## Scope

The full obstruction isomorphism, the construction of the universal family, and the classification of all complexity classes remain arguments in the paper. In particular no theorem file purports to construct the transfinite Banach spaces, or to prove completeness under continuous reductions. See [the exact tests](../check/verify.py) for separate small examples.
