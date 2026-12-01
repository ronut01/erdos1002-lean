module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

/-!
# Erdős Problem 1002: the advertised statements

For `0 < α < 1` let
`f(α, n) = (1 / log n) * ∑_{1 ≤ k ≤ n} (1/2 - {α k})`,
where `{x}` is the fractional part. Erdős asked whether `f(α, n)` has an
asymptotic distribution function: a nondecreasing `g` with `g(-∞) = 0`,
`g(∞) = 1` and `|{α ∈ (0,1) : f(α, n) ≤ c}| → g(c)` for every `c`.

Two statements are advertised.

* `Erdos1002.erdos_1002` is the problem as posed. It is copied verbatim from
  `Erdos1002.erdos_1002` in `google-deepmind/formal-conjectures`,
  `FormalConjectures/ErdosProblems/1002.lean`.
* `Erdos1002.erdos_1002_cauchy` is the explicit answer: the limit is the
  Cauchy distribution function `1/2 + (1/π) arctan(2π c)`.

Everything here is stated with Mathlib definitions only: `Real.log`,
`Int.fract`, Lebesgue measure `volume` on `ℝ`, `Real.arctan` and `Real.pi`.
-/

open Real Set Filter Finset MeasureTheory Topology

namespace Erdos1002

/-- **Erdős Problem 1002.** The statistic
`f(α, n) = (1 / log n) * ∑_{k=1}^{n} (1/2 - {α k})` has an asymptotic
distribution function on `α ∈ (0,1)` under Lebesgue measure. -/
theorem erdos_1002 :
    ∃ g : ℝ → ℝ, Monotone g ∧
    Tendsto g atBot (𝓝 0) ∧
    Tendsto g atTop (𝓝 1) ∧
    letI f :=  fun (α : ℝ) (n : ℕ) ↦
      (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
    ∀ c : ℝ, Tendsto (fun (n : ℕ) ↦ (volume { α | α ∈ Ioo (0 : ℝ) 1 ∧ f α n ≤ c }).toReal)
      atTop (𝓝 (g c)) := by
  sorry

/-- **The limit law.** The asymptotic distribution function of the statistic
of Erdős Problem 1002 is the Cauchy distribution function of scale `1/(2π)`. -/
theorem erdos_1002_cauchy :
    ∀ c : ℝ, Tendsto (fun (n : ℕ) ↦ (volume { α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
        (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k)) ≤ c }).toReal)
      atTop (𝓝 (1 / 2 + (1 / π) * arctan (2 * π * c))) := by
  sorry

end Erdos1002
