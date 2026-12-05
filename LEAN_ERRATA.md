# Formalization notes for *Fröberg’s conjecture in four variables*

## The incidence bound in §4

Lemma 4.3 is stated for a regular sequence of arbitrary length. The four-variable proof uses lengths one and two. Lean treats those cases by computing ranks of the equations defining the annihilator. [One annihilator](FrobergFour/Mixed/OneAnnihilatorIncidence.lean) · [Two annihilators](FrobergFour/Mixed/CurveIncidenceBounds.lean)

## The three-variable input in §2

The manuscript cites Anick’s theorem for three variables. Lean proves that input using Nenashev’s matching and initial-ideal argument. Both yield the same three-variable Hilbert series used in the four-variable proof. [Source references](formalization.yaml)
