# Formalization notes for *Fröberg’s conjecture in four variables*

## The rank-three section in §4

Lean models the split bundles as graded free modules over the polynomial
ring. A graded alternating matrix gives coordinates for a section of the
rank-three kernel and equations for its zero scheme. On the affine chart
where the first projective coordinate is set to one, the proof identifies
the coordinate algebra as a field and lifts conormal relations to polynomial
relations before computing the first variation.
[Section coordinates](FrobergFour/Mixed/RankThreeSection.lean) · [Conormal lifting](FrobergFour/Mixed/RankThreeChartDeformation.lean)

## The incidence bound in §5

Lemma 5.2 is stated for a regular sequence of arbitrary length. The
four-variable proof uses lengths one and two. Lean treats those cases by
computing ranks of the equations defining the annihilator.
[One annihilator](FrobergFour/Mixed/OneAnnihilatorIncidence.lean) · [Two annihilators](FrobergFour/Mixed/CurveIncidenceBounds.lean)

## The rank comparisons in §§6–7

The revised manuscript uses Lemma 5.3 on two successive linear sections to
obtain the rank bounds in the two plane arguments. The Lean proof obtains
the comparisons from first-half monotonicity of ternary apolar Hilbert
functions, proved by induction using a binary coordinate section.
[Monotonicity proof](FrobergFour/Mixed/ApolarMonotonicity.lean)

## The three-variable input in §2

The manuscript cites Anick’s theorem for three variables. Lean proves that
input using Nenashev’s matching and initial-ideal argument. Both yield the
same three-variable Hilbert series used in the four-variable proof.
[Source references](formalization.yaml)
