module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# Poisson PMF compatibility layer

Not part of Shouqiao Wang's original development. Added in the port to
Mathlib `v4.35.0`.

Mathlib `v4.27.0` defined `poissonMeasure r` as `(poissonPMF r).toMeasure`, with
`poissonPMFReal` the real-valued mass function. Later Mathlib defines
`poissonMeasure` directly as a sum of Dirac masses and removes `poissonPMFReal`
and `poissonPMF`. This file restores those two definitions, with their
`v4.27.0` bodies, and proves that the new `poissonMeasure` is the measure of the
restored `poissonPMF`. The vendored files use that equation where they
previously unfolded `poissonMeasure`.
-/

open scoped ENNReal NNReal Nat
open MeasureTheory Real

namespace ProbabilityTheory

/-- The pmf of the Poisson distribution depending on its rate, as a function to ℝ. -/
noncomputable def poissonPMFReal (r : ℝ≥0) (n : ℕ) : ℝ := exp (-r) * r ^ n / n !

lemma poissonPMFRealSum (r : ℝ≥0) : HasSum (fun n ↦ poissonPMFReal r n) 1 :=
  hasSum_one_poissonMeasure r

lemma poissonPMFReal_pos {r : ℝ≥0} {n : ℕ} (hr : 0 < r) : 0 < poissonPMFReal r n := by
  rw [poissonPMFReal]
  positivity

lemma poissonPMFReal_nonneg {r : ℝ≥0} {n : ℕ} : 0 ≤ poissonPMFReal r n := by
  unfold poissonPMFReal
  positivity

/-- The pmf of the Poisson distribution depending on its rate, as a PMF. -/
noncomputable def poissonPMF (r : ℝ≥0) : PMF ℕ := by
  refine ⟨fun n ↦ ENNReal.ofReal (poissonPMFReal r n), ?_⟩
  apply ENNReal.hasSum_coe.mpr
  rw [← toNNReal_one]
  exact (poissonPMFRealSum r).toNNReal (fun n ↦ poissonPMFReal_nonneg)

/-- The Poisson measure is the measure of the Poisson PMF. This was the definition of
`poissonMeasure` in Mathlib `v4.27.0`. -/
lemma poissonMeasure_eq_toMeasure (r : ℝ≥0) :
    poissonMeasure r = (poissonPMF r).toMeasure := by
  refine Measure.ext_of_singleton fun n => ?_
  rw [poissonMeasure_singleton,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  rfl

end ProbabilityTheory
