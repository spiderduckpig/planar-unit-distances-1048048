# A lower bound of 1.048048 for the planar unit-distance exponent

Let $u(n)$ be the largest number of unordered pairs at Euclidean distance
one among $n$ distinct points in the plane. The Lean theorem
`PlanarUnitDistance84.sequence` gives finite point sets $U_j$ with
$n_j=|U_j|\to\infty$ such that

$$
\frac{\#\{\{x,y\}\subset U_j : \|x-y\|=1\}}{n_j^{1048048/1000000}}\longrightarrow\infty.
$$

In particular, $u(n_j)>n_j^{1.048048}$ eventually. Therefore

$$
\limsup_{n\to\infty}\frac{\log u(n)}{\log n}\geq 1.048048.
$$

The result concerns a sequence of sizes. There is no assertion for every
sufficiently large $n$.

## Reading the statement

[Challenge.lean](Challenge.lean) states the goal using Mathlib alone.
Its placeholder is for Comparator. [Solution.lean](Solution.lean)
proves the same statement. The plane is the complex numbers with the usual
metric. A finite set contains distinct points. The filtered product counts
both orders of every pair and has no diagonal entries, so division by two
counts each pair exactly once.

[Strong.lean](UnitDistance/BinaryTower/Strong.lean) also proves the statement
in real coordinates and proves the limsup inequality. In
[DirectExponent.lean](UnitDistance/BinaryTower/DirectExponent.lean),
`metric` identifies the distances, `two_orders` proves the factor of two
using the symmetric square, and `attained` shows that the maximum defining
$u(n)$ is attained. All three conclusions have no mathematical hypotheses.

## What changed

The [earlier proof at 1.04482417](https://github.com/spiderduckpig/planar-unit-distances/tree/ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85)
used an octic base and selected subfields to limit ramification. Here the
base has degree 18. Its two primes over 2 have residue degrees 8 and 10.
The construction simultaneously bounds ramification at both primes and
prescribes residue degree two above two further primes of norm 27. This
retains a supply of pairs of primes of norm 729 in fields of growing degree.

The key issue is to keep enough growth after all the local conditions
have been imposed. The two local calculations contain a common relation.
Counting it once is decisive in the estimate below.

1. [DirectQuadratic](UnitDistance/BinaryTower/DirectQuadratic.lean),
   [DirectDifferent](UnitDistance/BinaryTower/DirectDifferent.lean) and
   [DirectPlaces](UnitDistance/BinaryTower/DirectPlaces.lean) give the
   base field, a discriminant bound and the primes. The proof constructs
   the local representations in [CyclingRealize](UnitDistance/BinaryTower/CyclingRealize.lean).
   [CyclingStage](UnitDistance/BinaryTower/CyclingStage.lean) passes to
   finite quotients and [CyclingEnd](UnitDistance/BinaryTower/CyclingEnd.lean)
   supplies the two inputs for every required depth.
2. [CoinFiveAssembly](UnitDistance/BinaryTower/CoinFiveAssembly.lean)
   combines them in a single global extension. The relation estimate in
   [DirectPrice](UnitDistance/BinaryTower/DirectPrice.lean) uses nine
   generators and six independent columns of the common relation.
   At $t=2091/10000$ the upper bound on the growth polynomial lies
   between $-15/10^7$ and $-14/10^7$. With five columns it is positive.
   The local calculation uses [cubic](UnitDistance/BinaryTower/DirectCubic.lean)
   and [quartic](UnitDistance/BinaryTower/DirectQuartic.lean) coefficient
   tests. The [141 identities](UnitDistance/BinaryTower/DirectBook.lean)
   use fifteen relation labels, with ten available at each place.
   The degree-four directions include two squares of degree-two
   commutators. The parity checks include all terms through degree ten
   for the deepest identities.
   For the complementary upper estimate, the first place supplies
   [eight independent diagonal directions](UnitDistance/BinaryTower/CoinFiveArithmetic.lean).
   Passing from nine generators to five preserves at least four of them.
   This bounds the [second layer](UnitDistance/BinaryTower/CoinFiveRank.lean)
   of the augmentation filtration by 21. Since $21t^2<1$, the
   [tail estimate](UnitDistance/BinaryTower/CoinFiveTail.lean) applies.
3. [DirectWildDifferent](UnitDistance/BinaryTower/DirectWildDifferent.lean)
   bounds the root discriminant using upper ramification cutoffs
   $3482793/2097151$ and $108713/65535$, each enlarged by $10^{-8}$.
   [DirectLayers](UnitDistance/BinaryTower/DirectLayers.lean) passes to
   the fixed fields of complex conjugation. Their degrees grow, and their
   proportions of real places tend to zero.
4. [CriticalLine](UnitDistance/BinaryTower/CriticalLine.lean) applies the
   [Lean proof in openai/math](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
   to discharge the zero-location hypothesis in the analytic estimates.
   [DirectTower](UnitDistance/BinaryTower/DirectTower.lean) combines the
   resulting zeta bounds. At the selected split primes of norms
   $1300^2 < q \le 7000^2$, the [finite weights](UnitDistance/BinaryTower/ProfileDirect/Geometry/Balls.lean)
   use two side entries of $2/(5q)$ at width zero. The
   [tangent estimate](UnitDistance/BinaryTower/ShellZero.lean)
   and [Euler sum](UnitDistance/BinaryTower/DirectDebit.lean) bound the
   remaining charge per degree, including the shift, by $138/10^8$. [MarginDirect](UnitDistance/BinaryTower/MarginDirect.lean)
   gives a positive margin greater than $1/10^8$ at this exponent.
   [DirectSequence](UnitDistance/BinaryTower/DirectSequence.lean) transfers
   that margin to finite planar sets.

## Sources and verification

The tower method builds on [Eric Naslund's paper](https://hexagonmath.org/2610.00016v2)
and [his Lean development](https://github.com/enaslund/unit-distance-bound-0.0427).
The [registered version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-10-01-000018&version=2)
includes an explicit analytic hypothesis at 1.04315.
The weighted passage to the plane follows [Yuda Chen and Yifei Wang](https://hexagonmath.org/2611.00452v1),
who give the earlier sequence bound 1.0431722305539701.
The [notice](NOTICE) records upstream work, including the arithmetic and
analytic libraries. The [port notes](third-party/openai-math/README.md)
identify the critical-line sources.

With the pinned Lean toolchain and Mathlib revision, run the following
from the repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake env leanchecker -v Solution
```

For a replay from an empty kernel environment, use
`lake env leanchecker --fresh -v Solution`. To inspect the assumptions,
run `lake env lean --stdin` with the following input.

```lean
import Solution
#print axioms PlanarUnitDistance84.sequence
#print axioms UnitDistance.unit_distance_limsup_1048048
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Checking the proof needs no external parameter search or table generator.

## Authorship

Brian Yu (spiderduckpig)

[Metadata](formalization.yaml) · [Comparator](comparator.json) · [Third-party licenses](third-party) · [Apache 2.0](LICENSE)
