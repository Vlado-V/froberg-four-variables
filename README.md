# Fröberg’s conjecture in four variables

Vlado Vojdanovski’s Theorem 1.1 gives the Hilbert series of
$S/(f_1,\ldots,f_r)$, where $S=k[x_0,x_1,x_2,x_3]$ and the $f_i$ are
general homogeneous forms of arbitrary prescribed positive degrees $d_i$.
The formula is

$$
\mathrm{Hilb}_{S/(f_1,\ldots,f_r)}(z)
=\left[\frac{\prod_i(1-z^{d_i})}{(1-z)^4}\right]_+.
$$

The positive truncation keeps the terms strictly before the first nonpositive
coefficient and retains the whole series if every coefficient is positive.
For each finite degree list, one nonzero polynomial with rational coefficients
defines a principal open on which the formula holds in every degree. The open
has points over every field of characteristic zero.

Corollary 1.2 gives the same formula after restricting a general homogeneous
complete intersection in $r\geq 4$ variables to a general four-dimensional
linear subspace. Its Lean statement gives a nonempty rational principal open
in the joint space of equation coefficients and linear embeddings.

Corollary 7.3 describes the first Koszul homology of a general tuple. It
vanishes in each degree where the quotient is nonzero. For four or more
forms, its dimension in the first degree $T$ with nonpositive signed
coefficient is exactly $-F(T)$.
[Manuscript PDF](paper/Froberg_conjecture_in_four_variables.pdf)

The proof reduces the Hilbert series to two degrees. The middle-degree
argument constructs a point scheme from a section of a rank-three kernel and
lifts conormal relations before computing the first variation. The other
ranges use plane sections and annihilator estimates.
[Rank-three argument](FrobergFour/Mixed/RankThreeMiddleDegree.lean) · [Plane point range](FrobergFour/Mixed/PointRange.lean) · [Curve bound](FrobergFour/Mixed/CurveNumerics.lean)

## Lean entry points

- `FrobergFour.main_result`, `FrobergFour.corollary_1_2`, and
  `FrobergFour.corollary_7_3` are the library entry points.
  [FrobergFour.lean](FrobergFour.lean)
- `FrobergFourChallenge.main_result` is the declaration selected for comparison.
  The Challenge states Theorem 1.1 and the Solution supplies its proof.
  [Challenge.lean](Challenge.lean) · [Solution.lean](Solution.lean) · [comparator.json](comparator.json)
- The formalization notes explain how the geometric and three-variable arguments are represented in Lean. [LEAN_ERRATA.md](LEAN_ERRATA.md)

## Build and compare

The project pins Lean `v4.35.0-rc3` and Mathlib
`8accc04827c389e678c3ef83e623b402e7480394`. Run these commands from the
repository root with Elan installed.

```sh
lake exe cache get
lake build Solution
```

On Linux with a working Bubblewrap installation, run the statement comparison.

```sh
lake comparator --config comparator.json
```

The configuration permits `propext`, `Classical.choice`, and `Quot.sound`.
The Lean source is licensed under Apache 2.0. [LICENSE](LICENSE)
