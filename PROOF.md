# Finite-set and upper-limit bounds

## Statement

The theorem [Doubled327.upperBound](Challenge.lean) uses a list with no
repetitions to enumerate a subset of {1,…,N}. Every finite subset has such
an enumeration, and reordering changes neither validity nor cardinality.
Only distinct pairs are tested. The theorem supplies a threshold independent
of the set. It also exhibits a function attaining and bounding all admissible
cardinalities for each N, including the empty set at N = 0. It gives this
function the same eventual strict bound and tests the ratio against every
larger positive rational. The latter condition expresses the non-strict
limsup bound by density of the rationals. The assertion does not require
existence of a limit or supply a practical threshold.

[FiniteSet](D327/FiniteSet.lean) counts membership at i+1 for i in List.range N.
[Extremal](D327/Extremal.lean) takes the maximum of attainable sizes from 0 to N.
[Final](D327/Final.lean) combines these with the omission bound.
[Solution](Solution.lean) exhibits the function and unfolds admissibility.

## Omission certificates

Let P be the product of primes through 71. For positive m coprime to P,
charge absent integers ms ≤ N for positive s dividing P²¹. This exponent
suffices for the smooth inputs through two million. If ms = nt in two such
groups, m divides n by coprimality with t, and conversely. Thus the groups
are disjoint. The proof needs only the certified divisors. Discarding unused
vertices and the smooth tail loses possible credit. See [Partition](D327/Partition.lean).

For q dividing m, the edge condition x+y ∣ 2qxy implies
mx+my ∣ 2(mx)(my). Distinct vertices stay distinct. Each clique allows
at most one selected element, so disjoint cliques force the sum of their
sizes minus the number of cliques in omissions. For a fractional cover give
each vertex at least 10⁷ units of incident clique weight. Counting incidences
at selected vertices gives at most the total weight divided by 10⁷, rounded
down, as the number selected. The disjoint groups, edges, integer weights and
carry bounds are checked in [RowCore](D327/RowCore.lean) and
[FractionCore](D327/FractionCore.lean).

Suppose a row forces d omissions and has at most d−r vertices above b.
At least r omissions then occur by b. Thus if bm ≤ N this row guarantees
level r, even when some larger vertices fall outside the interval.
[Row](D327/Row.lean) and [Fraction](D327/Fraction.lean) prove the restrictions.

## Counting each level once

At level r, order the applicable pairs (q,b) by increasing b, with a
possible q = 1 fallback. The other q are primes from 73 through 997.
Let H equal P times the preceding primes. Count m = qt with
t ≤ N/(bq) and gcd(t,H) = 1. Earlier primes cannot divide m, so these
classes are disjoint. Repeated factors of q are allowed. Selecting the first
applicable prime uses the smallest available threshold. Correctness requires
only disjointness and the certified individual bounds.

[Period](D327/Period.lean) counts units in full periods by an exact sieve.
This is the residue-class average one also obtains by the Chinese remainder
theorem. Each class has at least floor(N/(bqH)) φ(H) multipliers.
In units of D = 10²² we credit floor(D φ(H)/(bqH)). Omitting the final
partial period costs a constant independent of N and the chosen set.
[Costs](D327/Costs.lean), [Classes](D327/Classes.lean) and
[Sheet](D327/Sheet.lean) prove these bounds. Across levels a multiplier
with d missing elements contributes at most d times.
[Finish](D327/Finish.lean) sums the charges, obtaining for a fixed E

    W N ≤ D (N − |S|) + E
    W = 2850465207569389010256
    1 − W/D = 0.7149534792430610989744
    W − (10¹² − 714953479244) 10¹⁰ = 9389010256 > 0.

Once N times this margin exceeds E, the advertised strict inequality follows.
Class floors account for the small difference from the original computational
sum, whose complementary value was about 0.714953479243061092. No
floating-point assertion is used by the proof.

## Finding the data and checking coverage

[Target](D327/Target.lean) stores 760 batches covering 45,065 consecutive
levels with 138,654 references. Each packed level begins with one byte for
the number of classes. The subsequent 32-bit entries store q in the low ten
bits and b in the remainder. The first six blocks handle levels 1–59.
[AIndex](D327/AIndex.lean) proves the later deadline lookups correct using
21-bit digits and checked index bounds. [AMap](D327/AMap.lean) groups
10,993 row proofs into a balanced conjunction. The AClaims modules use
projections, and the ABind modules supply actual witnesses.
[AJoin](D327/AJoin.lean) discharges every requirement of the intermediate
conditional theorem. No certificate assumption remains.

The C modules share cliques among rows. [Pieces](D327/Pieces.lean)
checks that the masks are disjoint and combine to the claimed union.
The U modules check large uniform rows in groups of at most 512 cliques.
[UCore](D327/UCore.lean) uses a consistent slot per vertex for disjointness
and exact offsets for tail membership. A slot collision can reject a valid
packing but cannot conceal a duplicate. The syntax modules produce Lean
terms from compact strings. The kernel checks those terms, including all
claimed equalities, independently of the search and generation code.
