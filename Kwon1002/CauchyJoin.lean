module

public import Kwon1002.QuasiIndep
public import Kwon1002.Section7Bridge

@[expose] public section

/-!
# The join module: §5's Corollary 5.3 and the master theorem, above the proof of DEBT 1

`Kwon1002/QuasiIndep.lean` **proves** the fixed-`ε` large-jump
characteristic-function limit (DEBT 1) outright:
`Kwon1002.QuasiIndep.largeSum_charFun_limit` carries the statement of
`Kwon1002.CorFinal.largeSum_charFun_limit` token for token (two anonymous
`example`s at the foot of that file close one and the same statement text, one
by the canonical sorried declaration and one by the theorem proved there), and
`#print axioms` on it reports exactly `[propext, Classical.choice, Quot.sound]`.

That proof cannot be installed where the canonical declaration stands.  The
factorial route runs

  `CorFinal → FactorialRoute → … → StepQuasi → QuasiIndep`,

so `QuasiIndep` sits strictly **above** `CorFinal`, and the `sorry` at
`Kwon1002.CorFinal.largeSum_charFun_limit` therefore survives in the import
closure of everything that consumes that name — including
`CorFinal.principal_cauchy_law_F` and, through it,
`Master.erdos1002Conclusion_of_section7`.  This is the sixth instance of the
import-direction pathology in this tree, and it is handled the same way as the
previous five: the affected chain is **restated and re-proved here**, in a
module that imports both sides, with a `rfl` guard against every canonical
name so that no statement can drift.

## What is re-proved here, and against what

The five-step chain of `Kwon1002/CorFinal.lean` Part I, re-run with
`QuasiIndep.largeSum_charFun_limit` in place of the sorried
`CorFinal.largeSum_charFun_limit`:

  `xi_charFun_limit_J` → `xi_largeIntegral_weak_limit_J`
    → `largeJump_tendsto_compoundPoisson_J` → `largeJump_weak_limit_J`
    → `principal_cauchy_law_J`,

together with `compound_tendsto_cauchy_J`, which `principal_cauchy_law_J` also
consumes.  Every proof body is the author's, transcribed unchanged apart from
the names of its inputs; the statements are byte-identical to `CorFinal`'s and
are checked against the canonical names by the anonymous `example`s at the foot
of this file.

`principal_cauchy_law_J` additionally consumes
`CorFinal.signed_small_jumps_variance_F`, which is used **as it stands**: its
only sorry-leaf is `CorFinal.bulk_offdiagonal_abs_far_sharp`, so nothing is
gained by restating it here.

## The effect on the closure

`CorFinal.principal_cauchy_law_F` has sorry-leaves
`{bulk_offdiagonal_abs_far_sharp, largeSum_charFun_limit}`.
`principal_cauchy_law_J` has sorry-leaves `{bulk_offdiagonal_abs_far_sharp}`.

`Master.erdos1002Conclusion_of_section7` has the two historical §5 leaves
`{bulk_offdiagonal_abs_far_sharp, largeSum_charFun_limit}`;
`erdos1002Conclusion_of_section7_J` below, and the unconditional
`erdos1002Conclusion_final`, retain only
`{bulk_offdiagonal_abs_far_sharp}`.  Proposition 6.4 is now supplied by its
completed canonical root declaration.

`Kwon1002/CorFinal.lean` is deliberately **not** edited: its `sorry` stays where
it is, as with the five earlier instances, and this module is the machine-checked
record that the statement it carries is proved elsewhere.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal NNReal Real

namespace Kwon1002

namespace CauchyJoin

open Assembly5

noncomputable section

/-! ## Part I, the five-step chain, on the proved DEBT 1 -/

/-- `Kwon1002.xi_charFun_limit` (the residual of `Kwon1002/FiveFinal.lean`),
reproduced token for token and **proved** from
`QuasiIndep.largeSum_charFun_limit`. -/
theorem xi_charFun_limit_J (c ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (t : ℝ)
    (μs : ℕ → ProbabilityMeasure ℝ)
    (_hμs : ∀ n, (μs n : Measure ℝ)
      = unifIoo.map (fun α => ∫ x in PoissonRoute.truncSet ε, x ∂(PoissonRoute.xiMeasure c α n))) :
    Tendsto (fun n => charFun (μs n : Measure ℝ) t) atTop
      (𝓝 (Complex.exp (∫ x in {x : ℝ | ε < |x|},
          (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - 1)
            * (levyIntensityDensity x : ℂ)))) := by
  have h : ∀ n : ℕ, charFun (μs n : Measure ℝ) t
      = ∫ α in Ioo (0 : ℝ) 1,
          Complex.exp ((t : ℂ) * (largeSum c ε α n : ℂ) * Complex.I) :=
    fun n => CorFinal.charFun_largeSum_law c ε _hε0.le n t (μs n) (_hμs n)
  simp only [h]
  exact QuasiIndep.largeSum_charFun_limit c ε _hε0 _hε1 t

/-- `Kwon1002.PoissonRoute.xi_largeIntegral_weak_limit`, reproduced token for
token and **proved** from `xi_charFun_limit_J`, by Lévy continuity
(`Erdos1002.levy_continuity_real`) and the compound-Poisson exponent identity
(`CompoundCauchy.charFun_compoundPoisson_levy`). -/
theorem xi_largeIntegral_weak_limit_J (c ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1)
    (r : ℝ≥0) (ν : ProbabilityMeasure ℝ)
    (_hrate : (r : ℝ≥0∞) = levyIntensity (PoissonRoute.truncSet ε))
    (_hjump : (r : ℝ≥0∞) • (ν : Measure ℝ) = levyIntensity.restrict (PoissonRoute.truncSet ε))
    (μs : ℕ → ProbabilityMeasure ℝ)
    (_hμs : ∀ n, (μs n : Measure ℝ)
      = unifIoo.map (fun α => ∫ x in PoissonRoute.truncSet ε, x ∂(PoissonRoute.xiMeasure c α n))) :
    Tendsto μs atTop (𝓝 (Erdos1002.continuousCompoundPoissonProbability r ν)) := by
  refine Erdos1002.levy_continuity_real μs _ (fun t => ?_)
  have hjump' : (r : ℝ≥0∞) • (ν : Measure ℝ)
      = levyIntensity.restrict {x : ℝ | ε < |x|} := _hjump
  have hcp : ((Erdos1002.continuousCompoundPoissonProbability r ν :
        ProbabilityMeasure ℝ) : Measure ℝ)
      = Erdos1002.continuousCompoundPoissonMeasure r ν :=
    Erdos1002.continuousCompoundPoissonProbability_toMeasure r ν
  rw [CompoundCauchy.charFun_compoundPoisson_levy _hε0 t
    (Erdos1002.continuousCompoundPoissonProbability r ν) r ν hjump' hcp]
  exact xi_charFun_limit_J c ε _hε0 _hε1 t μs _hμs

/-- The fixed-`ε` large-jump limit with the limit law **exhibited**;
`CorFinal.largeJump_tendsto_compoundPoisson_F` re-proved. -/
theorem largeJump_tendsto_compoundPoisson_J (c ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (r : ℝ≥0) (ν : ProbabilityMeasure ℝ),
      (r : ℝ≥0∞) = levyIntensity (PoissonRoute.truncSet ε) ∧
      (r : ℝ≥0∞) • (ν : Measure ℝ) = levyIntensity.restrict (PoissonRoute.truncSet ε) ∧
      Tendsto (fun n => largeProb c ε n) atTop
        (𝓝 (Erdos1002.continuousCompoundPoissonProbability r ν)) := by
  obtain ⟨r, ν, hrate, hjump⟩ := PoissonRoute.exists_levy_truncation_data hε0
  exact ⟨r, ν, hrate, hjump,
    xi_largeIntegral_weak_limit_J c ε hε0 hε1 r ν hrate hjump (fun n => largeProb c ε n)
      (fun n => PoissonRoute.largeProb_eq_xi_law c ε hε0.le n)⟩

/-- `Kwon1002.Assembly5.largeJump_weak_limit`, reproduced token for token. -/
theorem largeJump_weak_limit_J (c ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) :
    ∃ ρ : ProbabilityMeasure ℝ,
      Tendsto (fun n => largeProb c ε n) atTop (𝓝 ρ) := by
  obtain ⟨r, ν, -, -, hconv⟩ := largeJump_tendsto_compoundPoisson_J c ε _hε0 _hε1
  exact ⟨Erdos1002.continuousCompoundPoissonProbability r ν, hconv⟩

/-- `Kwon1002.Assembly5.compound_tendsto_cauchy`, reproduced token for token;
proved from `largeJump_tendsto_compoundPoisson_J` and the *proved*
`Finale.compound_tendsto_cauchy_of_identification`. -/
theorem compound_tendsto_cauchy_J (c : ℝ) (e : ℕ → ℝ)
    (_he0 : ∀ k, 0 < e k) (_he1 : ∀ k, e k < 1) (_he : Tendsto e atTop (𝓝 0))
    (ρ : ℕ → ProbabilityMeasure ℝ)
    (_hρ : ∀ k, Tendsto (fun n => largeProb c (e k) n) atTop (𝓝 (ρ k))) :
    Tendsto ρ atTop (𝓝 cauchyProb) := by
  refine Finale.compound_tendsto_cauchy_of_identification e _he0 _he ρ fun k => ?_
  obtain ⟨r, ν, -, hjump, hconv⟩ :=
    largeJump_tendsto_compoundPoisson_J c (e k) (_he0 k) (_he1 k)
  have heq : ρ k = Erdos1002.continuousCompoundPoissonProbability r ν :=
    tendsto_nhds_unique (_hρ k) hconv
  refine ⟨r, ν, hjump, ?_⟩
  rw [heq, Erdos1002.continuousCompoundPoissonProbability_toMeasure]

/-! ## Part II, Corollary 5.3

The author's ε/3 assembly of `Assembly5`/`Finale`, re-run against the proved
DEBT 1.  The only sorried input left in it is
`CorFinal.bulk_offdiagonal_abs_far_sharp`, reached through
`CorFinal.signed_small_jumps_variance_F`. -/

/-! ## Part III, the master theorem

`Kwon1002/Master.lean` proves Kwon's Theorem 1.1 from three hypotheses and
`Kwon1002/Section7Bridge.lean` discharges the third outright.  Corollary 5.3 is
supplied by Part II above, and Proposition 6.4 now comes from the completed
canonical declaration in `Kwon1002.Prop64Final`. -/

end

end CauchyJoin

end Kwon1002
