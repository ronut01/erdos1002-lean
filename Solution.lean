module

public import Kwon1002.FormalConjectures

public section

/-!
# Erdős Problem 1002: the proved statements

The two declarations of `Challenge.lean`, with the same names and the same
statements, proved from the development in `Kwon1002/`. Comparator checks
that each has exactly the statement of its counterpart in `Challenge.lean`
and depends only on the permitted axioms.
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
      atTop (𝓝 (g c)) :=
  Kwon1002.FormalConjectures.erdos_1002

/-- **The limit law.** The asymptotic distribution function of the statistic
of Erdős Problem 1002 is the Cauchy distribution function of scale `1/(2π)`. -/
theorem erdos_1002_cauchy :
    ∀ c : ℝ, Tendsto (fun (n : ℕ) ↦ (volume { α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
        (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k)) ≤ c }).toReal)
      atTop (𝓝 (1 / 2 + (1 / π) * arctan (2 * π * c))) :=
  Kwon1002.FormalConjectures.erdos_1002_cauchy

end Erdos1002
