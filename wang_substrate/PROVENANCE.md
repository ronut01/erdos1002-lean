# Vendored substrate, provenance

Everything under `Erdos1002/` in this directory is **Shouqiao Wang's work**,
not ours. It is vendored here under the MIT License he applied to his
repository, at his explicit invitation, so that the Kwon formalization can
build on shared infrastructure instead of rebuilding it.

- Source: <https://github.com/ShouqiaoW/erdos>
- Pin: `d28713ac8245ca86a686b8c67370a8d19d81b242` (the commit that adds the
  MIT LICENSE; its parent `61325b1…` is the commit we audited, the two
  differ only by the LICENSE file, so the vendored code is byte-identical
  to the audited artifact)
- Original path of each file: `1002/lean/Erdos1002/<Module>.lean`
- Modification: a provenance header prepended to each file, plus the
  changes listed under "Changes since vendoring" below. Module names and
  namespaces are unchanged.

## What was vendored, and why only this

35 modules (~12,900 lines) were vendored, computed as the transitive
`import` closure within `Erdos1002.*` of the modules Kwon's §3 and §5
need. 31 of them remain; see "Changes since vendoring".

- continued fractions and cylinder counting
  (`ContinuedFractionCylinderCounting`, `GaussCylinderContraction`)
- the Gauss transfer operator (`GaussTransferAdjoint`,
  `GaussTransferContraction`, `GaussTransferCorrelation`,
  `GaussLebesgueTransfer`) and Gauss dynamics/digit statistics
- mixing (`PsiMixing`, `RareEventMixing`)
- the torus coordinate (`UnitTorus`)
- the Poisson limit chain (`CompoundPoisson`, `ContinuousCompoundPoisson`,
  `PoissonFactorialConvergence`, `MultivariatePoisson`) and
  `LevyContinuity`

Wang's development is ~146,500 lines in total. His route-specific
machinery, the `GaussPrefix*` (≈53K), `NearResonant*` (≈18K) and
`FixedAway*` (≈18K) clusters implementing his own L² shot-noise
architecture, is deliberately **not** vendored: Kwon's proof takes a
different route, and importing it would add nothing while blurring whose
work is whose.

Fixes or generalizations we make to any file here are sent upstream to
Wang, per our agreement with him.

## Changes since vendoring

The vendored files were byte-identical to Wang's originals, header aside,
until the port to Lean and Mathlib v4.35.0. They no longer all are.

- **Proof repairs in 18 modules.** Mathlib renamed lemmas and `simpa`
  became stricter, so some proof lines changed. No statement changed,
  with one exception: the body of `rotationLaw` in
  `ProbabilityFoundations` passes the function to `ProbabilityMeasure.map`
  directly, as the new signature requires; the measure it denotes is the
  same. The modules are: `CompoundPoisson`, `ContinuousCompoundPoisson`, `FactorialEventExpansion`, `GaussApproximationCoordinate`, `GaussDigitQuasiBernoulli`, `GaussDynamics`, `GaussFactorialTupleReplacement`, `GaussLebesgueTransfer`, `GaussRareDigitWindow`, `GaussTransferAdjoint`, `GaussTransferContraction`, `GaussTransferCorrelation`, `LevyContinuity`, `MarkedResonances`, `PoissonFactorialConvergence`, `ProbabilityFoundations`, `PsiMixing`, `Sawtooth`.
  Each carries a header line saying it was modified.
- **One file added that is not Wang's.** `PoissonCompat.lean` restores the
  `poissonPMFReal` and `poissonPMF` definitions that Mathlib removed and
  proves that the new `poissonMeasure` equals the old one. It is ours.
- **Four modules removed** because nothing in the Kwon development uses
  them: `ContinuedFractions`, `GaussDigitAsymptotics`, `RamanujanSums`,
  `ResonanceCellMeasure`.

To compare a modified module with its original, diff against the pinned
commit above.
