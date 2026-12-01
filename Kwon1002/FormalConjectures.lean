module

public import Kwon1002.ProofComplete
public import Mathlib.Util.AssertNoSorry

@[expose] public section

/-!
# Erdős Problem 1002 in the Formal Conjectures phrasing

`google-deepmind/formal-conjectures` states the problem in
`FormalConjectures/ErdosProblems/1002.lean` as `Erdos1002.erdos_1002`, with the
statistic written `(1 / log n) * ∑ k ∈ Icc 1 n, (1 / 2 - Int.fract (α * k))`.
This repository's `Kwon1002.Erdos1002Official` writes the same quantity as
`(∑ k ∈ Icc 1 n, (1 / 2 - Int.fract (k * α))) / log n`.  The two are equal but
not syntactically the same Lean term, so this file restates the upstream
theorem and proves it from `Kwon1002.ProofComplete.erdos1002Official`.

* `erdos_1002` is the upstream statement, copied verbatim (statement text and
  `open` line) from formal-conjectures commit `0cad5b9`; the file is unchanged
  at `687ae93`.
* `erdos_1002_cauchy` is the stronger explicit form: the limiting distribution
  function is the Cauchy CDF `1/2 + (1/π) arctan(2πc)`.

No mathematical content is added here; both proofs are a rewriting of the
statistic followed by the theorems of `Kwon1002.ProofComplete`.
-/

open Real Set Filter Finset MeasureTheory Topology

namespace Kwon1002.FormalConjectures

/-- The Formal Conjectures statistic is `Kwon1002.normalizedRotationSum`. -/
theorem fc_statistic_eq (α : ℝ) (n : ℕ) :
    (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
      = Kwon1002.normalizedRotationSum n α := by
  unfold Kwon1002.normalizedRotationSum Kwon1002.rotationSum Kwon1002.sawtooth
  rw [one_div, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

/-- **Erdős Problem 1002**, in the exact form of
`Erdos1002.erdos_1002` in `google-deepmind/formal-conjectures`. -/
theorem erdos_1002 :
    ∃ g : ℝ → ℝ, Monotone g ∧
    Tendsto g atBot (𝓝 0) ∧
    Tendsto g atTop (𝓝 1) ∧
    letI f :=  fun (α : ℝ) (n : ℕ) ↦
      (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
    ∀ c : ℝ, Tendsto (fun (n : ℕ) ↦ (volume { α | α ∈ Ioo (0 : ℝ) 1 ∧ f α n ≤ c }).toReal)
      atTop (𝓝 (g c)) := by
  obtain ⟨g, hmono, hbot, htop, hlim⟩ := Kwon1002.ProofComplete.erdos1002Official
  refine ⟨g, hmono, hbot, htop, ?_⟩
  intro c
  simp only [fc_statistic_eq]
  exact hlim c

/-- The explicit form: the asymptotic distribution function of the Formal
Conjectures statistic is the Cauchy CDF of scale `1/(2π)`. -/
theorem erdos_1002_cauchy :
    ∀ c : ℝ, Tendsto (fun (n : ℕ) ↦ (volume { α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
        (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k)) ≤ c }).toReal)
      atTop (𝓝 (1 / 2 + (1 / π) * arctan (2 * π * c))) := by
  intro c
  simp only [fc_statistic_eq]
  exact Kwon1002.ProofComplete.erdos1002Conclusion c

assert_no_sorry erdos_1002
assert_no_sorry erdos_1002_cauchy

end Kwon1002.FormalConjectures
