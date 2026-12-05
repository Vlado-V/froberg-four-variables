# Formalization notes for *Fröberg’s conjecture in four variables*

## The fourth weight in Appendix B.2

Lemma B.2 of the revised manuscript assumes that the fourth signed weight is positive, equivalently that the fourth generator degree is less than half the shift. Proposition 3.2 and the point range (3.1) cover the two-positive-weight case through the plane argument in §5. This resolves the issue identified in the earlier manuscript.

For example, the degrees $(5,5,11,11,11,11)$ give shift 20 at the first nonpositive coefficient, in degree 18. The fourth weight is $10-11=-1$. With the first two degrees $a=b=5$, one has $\rho=a+b-2=8$, $d_3=11\ge\rho+1$ and $18-d_3=7=\rho-1$. This example falls in the revised point range. [Weight calculations](FrobergFour/Mixed/SignedWeights.lean) · [Plane bound](FrobergFour/Mixed/FullPlaneCutoff.lean)

## The incidence bound in §4

Lemma 4.3 is stated for a regular sequence of arbitrary length. The four-variable proof uses lengths one and two. Lean treats those cases by computing ranks of the equations defining the annihilator. [One annihilator](FrobergFour/Mixed/OneAnnihilatorIncidence.lean) · [Two annihilators](FrobergFour/Mixed/CurveIncidenceBounds.lean)

## The three-variable input in §2

The manuscript cites Anick’s theorem for three variables. Lean proves that input using Nenashev’s matching and initial-ideal argument. Both yield the same three-variable Hilbert series used in the four-variable proof. [Source references](formalization.yaml)
