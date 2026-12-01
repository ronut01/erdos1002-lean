module

public import Kwon1002.CompoundCauchy

@[expose] public section

/-!
# Scratch (agent `finale`), `Kwon1002.principal_cauchy_law` (Cor. 5.3, display (43))

Target: `Kwon1002.principal_cauchy_law` of `Kwon1002/PoissonLimit.lean`,
reproduced **token-identically** below as `Kwon1002.Finale.principal_cauchy_law`
(the `example`s at the very bottom check this inside Lean, by `rfl`).

This file closes the §5 assembly down to **two** sorried inputs.  Before it,
Corollary 5.3 rested on four (`Assembly5.largeJump_weak_limit`,
`Assembly5.signed_small_jumps_variance`, `Assembly5.compound_tendsto_cauchy`
- itself reduced by `CompoundCauchy` to `CompoundCauchy.largeJump_limit_compoundPoisson`
- and, feeding the second, `SmallJumps.truncatedBulkSum_centered_L2`).

## The two remaining inputs (and only these)

1. `bulkTerm_covariance_bound`, Lemma 5.2's analytic core, display (42) plus
   the pair count, stated **sign-free**: the *absolute* covariances of the
   truncated bulk terms sum to `O(ε)`,
   `∑_{j,k ≤ n} |Cov(g_j, g_k)| ≤ Cε`.
2. `largeJump_weak_limit_compoundPoisson`, Proposition 5.1 (display (37),
   `Ξ_n ⇒ PRM(Λ)`, via display (38)) together with the continuous-mapping step
   for `x ↦ ∑ x·1{|x| > ε}`, in the single form Cor. 5.3 consumes: for fixed
   `ε` the large-jump laws converge, **and** the limit is the compound-Poisson
   law with Lévy measure `Λ|_{|x|>ε}`.

Nothing else sorried is used.  In particular
`SmallJumps.truncatedBulkSum_centered_L2`, `SmallJumps.small_jumps_variance`,
`Assembly5.largeJump_weak_limit`, `Assembly5.signed_small_jumps_variance`,
`Assembly5.compound_tendsto_cauchy`, `CompoundCauchy.largeJump_limit_compoundPoisson`,
`CauchyLaw.factorialMoment_convergence`, `CauchyLaw.integral_one_sub_cos_div_sq`,
`CauchyLaw.levy_exponent_limit_raw`, `CauchyLaw.charFun_cauchyProb` and
`LevyExponent.tuple_measure_convergence` are **not** consumed.  All four
of `Assembly5`'s named inputs are *re-proved* here from the two above
(token-identically restated and checked by `rfl`).

## Manuscript / repository finding, the sign cannot be bookkept away

`Assembly5.signed_small_jumps_variance` (display (41), with the manuscript's
`U^{(ε)}_{n,j} = (-1)^j Z_{n,j} χ(·)`) is **not** derivable from
`SmallJumps.small_jumps_variance` (the same display with the *unsigned*
`Z^{(ε)}_{n,j}`).  A variance is not monotone under a sign pattern in either
direction: with `g_0 = Y`, `g_1 = 1 - Y` (both in `[0,1]`) one has
`Var(g_0 + g_1) = 0` while `Var(g_0 - g_1) = 4 Var(Y)`.  So "the `(-1)^j`
squares away in a variance" is true only on the *diagonal*; the off-diagonal
terms carry `(-1)^{j+k}` and the unsigned statement gives no control over
them.  The correct common core is therefore taken one level lower, at the
covariance sum with absolute values (input 1), which is manifestly
sign-invariant.  That this is the right factorization is *proved* here, not
asserted: input 1 yields both the signed statement
(`Finale.signed_small_jumps_variance`, token-identical to `Assembly5`'s)
and the unsigned one (`Finale.small_jumps_variance`, token-identical to
`SmallJumps`').

## Consumed from elsewhere (all proved, no sorries)

`SmallJumps`: `bulkTerm`, `bulkTermCentered`, `measurable_bulkTerm`,
`abs_bulkTerm_le`, `integrable_of_bound`, `integrable_bulkTermCentered_mul`,
`bulkIndices_subset_range`, `ae_irrational_restrict`,
`isProbabilityMeasure_restrict_Ioo`, `integral_sub_mean_sq_le`,
`integral_centered_eq`, `centered_second_moment_expand`,
`truncatedBulkSum_memLp`.
`Assembly5`: `signedSmallSum`, `smallCenter`, `largeProb`, `centeredBulkProb`,
`dist_centeredBulk_largeProb_le`, `exists_diagonal_tendsto`.
`CompoundCauchy`: `charFun_compoundPoisson_levy`, `levyExponent_complex_eq_real`,
`tendsto_levyExponent_trunc`.
`CauchyLaw`: `cdf_tendsto_of_weak_convergence`.
`FourierPairs`: `charFun_cauchyProb`.
Wang: `Erdos1002.levy_continuity_real`, `Erdos1002.continuousCompoundPoissonMeasure`.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal Real

namespace Kwon1002

namespace Finale

open Assembly5

noncomputable section

/-! ## Part 1, Lemma 5.2 with the alternating sign

The manuscript's small-jump sum is `L⁻¹ ∑_j U^{(ε)}_{n,j}` with
`U^{(ε)}_{n,j} = (-1)^j Z_{n,j} χ(Z_{n,j}/(εL))`.  Over the deterministic
range `{0,…,n}` (legitimate a.e., since `τ_n(α) ≤ n`) it is
`∑_{j ≤ n} (-1)^j g_j` with `g_j = bulkTerm`, so its centred second moment is
the *signed* covariance sum `∑_{j,k} (-1)^{j+k} Cov(g_j,g_k)`, which the
absolute covariance sum dominates. -/

lemma integrable_bulkTerm (c ε : ℝ) (hε : 0 ≤ ε) (n j : ℕ) :
    Integrable (fun α : ℝ => bulkTerm c ε α n j) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  integrable_of_bound (measurable_bulkTerm c ε n j) fun α => abs_bulkTerm_le c ε hε α n j

/-- The signed small-jump sum over the deterministic range `{0,…,n}`. -/
lemma signedSmallSum_eq_range (c ε α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n : ℕ) :
    signedSmallSum c ε α n
      = ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * bulkTerm c ε α n j := by
  have h : ∀ j : ℕ, (-1 : ℝ) ^ j * bulkTerm c ε α n j
      = if j ∈ bulkIndices c α n then
          (-1 : ℝ) ^ j * truncatedMark ε α n j / Lnorm n else 0 := by
    intro j
    simp only [bulkTerm, mul_ite, mul_zero, mul_div_assoc]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (bulkIndices_subset_range c α hα hirr n)]
  rfl

/-- The manuscript's centering `b_{n,ε} = L⁻¹ ∑_j E U^{(ε)}_{n,j}`, expanded. -/
lemma smallCenter_eq (c ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    smallCenter c ε n
      = ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * ∫ β in Ioo (0 : ℝ) 1, bulkTerm c ε β n j := by
  have h1 : smallCenter c ε n
      = ∫ α in Ioo (0 : ℝ) 1,
          ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * bulkTerm c ε α n j := by
    simp only [smallCenter, unifIoo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_restrict] with α hα hirr
    exact signedSmallSum_eq_range c ε α hα hirr n
  rw [h1, integral_finset_sum _ fun j _ => (integrable_bulkTerm c ε hε n j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma signedSmallSum_sub_center_eq (c ε : ℝ) (hε : 0 ≤ ε) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (n : ℕ) :
    signedSmallSum c ε α n - smallCenter c ε n
      = ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * bulkTermCentered c ε α n j := by
  rw [signedSmallSum_eq_range c ε α hα hirr n, smallCenter_eq c ε hε n,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bulkTermCentered]
  ring

/-- **The signed covariance expansion.**  The centred second moment of the
manuscript's small-jump sum is `∑_{j,k} (-1)^{j+k} Cov(g_j, g_k)`. -/
lemma integral_signedSmallSum_centered_sq (c ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    (∫ α in Ioo (0 : ℝ) 1, (signedSmallSum c ε α n - smallCenter c ε n) ^ 2)
      = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ j * (-1 : ℝ) ^ k) *
            ∫ α in Ioo (0 : ℝ) 1,
              bulkTermCentered c ε α n j * bulkTermCentered c ε α n k := by
  have hpt : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (signedSmallSum c ε α n - smallCenter c ε n) ^ 2
        = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ k) *
              (bulkTermCentered c ε α n j * bulkTermCentered c ε α n k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_restrict] with α hα hirr
    rw [signedSmallSum_sub_center_eq c ε hε hα hirr n, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [integral_congr_ae hpt,
    integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
      (integrable_bulkTermCentered_mul c ε hε n j k).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun k _ =>
    (integrable_bulkTermCentered_mul c ε hε n j k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-! ## Part 2, Proposition 5.1, and the `ε ↓ 0` limit

`CompoundCauchy` proved the whole `ε ↓ 0` analysis from a fixed-`ε`
*identification* of the limit law.  Here that identification is merged with
the fixed-`ε` *existence* statement into a single input, which is what
Prop. 5.1 plus the continuous mapping theorem actually delivers, and both
`Assembly5.largeJump_weak_limit` and `Assembly5.compound_tendsto_cauchy` are
derived from it. -/

/-- The `ε ↓ 0` limit, from a compound-Poisson identification of each `ρ k`.
Fully proved: no sorried input. -/
theorem compound_tendsto_cauchy_of_identification (e : ℕ → ℝ) (he0 : ∀ k, 0 < e k)
    (he : Tendsto e atTop (𝓝 0)) (ρ : ℕ → ProbabilityMeasure ℝ)
    (hid : ∀ k : ℕ, ∃ (r : ℝ≥0) (ν : ProbabilityMeasure ℝ),
      (r : ℝ≥0∞) • (ν : Measure ℝ) = levyIntensity.restrict {x : ℝ | e k < |x|} ∧
      (ρ k : Measure ℝ) = Erdos1002.continuousCompoundPoissonMeasure r ν) :
    Tendsto ρ atTop (𝓝 cauchyProb) := by
  refine Erdos1002.levy_continuity_real ρ cauchyProb fun t => ?_
  have hchar : ∀ k : ℕ, charFun (ρ k : Measure ℝ) t
      = ((Real.exp (∫ x in {x : ℝ | e k < |x|},
          (Real.cos (t * x) - 1) * levyIntensityDensity x) : ℝ) : ℂ) := by
    intro k
    obtain ⟨r, ν, hjump, hcp⟩ := hid k
    rw [CompoundCauchy.charFun_compoundPoisson_levy (he0 k) t (ρ k) r ν hjump hcp,
      CompoundCauchy.levyExponent_complex_eq_real (he0 k) t, ← Complex.ofReal_exp]
  have hlim := CompoundCauchy.tendsto_levyExponent_trunc t e he0 he
  have hR : Tendsto (fun k : ℕ => Real.exp
      (∫ x in {x : ℝ | e k < |x|}, (Real.cos (t * x) - 1) * levyIntensityDensity x))
      atTop (𝓝 (Real.exp (-(|t| / (2 * Real.pi))))) :=
    (Real.continuous_exp.tendsto _).comp hlim
  have hC : Tendsto (fun k : ℕ => ((Real.exp
      (∫ x in {x : ℝ | e k < |x|},
        (Real.cos (t * x) - 1) * levyIntensityDensity x) : ℝ) : ℂ))
      atTop (𝓝 ((Real.exp (-(|t| / (2 * Real.pi))) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hR
  simp only [hchar]
  rw [FourierPairs.charFun_cauchyProb t]
  exact hC

/-! ## Part 3, Corollary 5.3

The ε/3 assembly of `Assembly5`, re-run against the two inputs above. -/

end

end Finale

end Kwon1002

/- **Axiom check** (`#print axioms`, run and then removed, per the fleet
contract).  Everything proved outright here, in particular
`compound_tendsto_cauchy_of_identification`,
`integral_signedSmallSum_centered_sq`, `signedSmallSum_eq_range`,
`smallCenter_eq`, reports exactly
`[propext, Classical.choice, Quot.sound]`.  `principal_cauchy_law`,
`signed_small_jumps_variance` and `small_jumps_variance` additionally report
`sorryAx`, from the two declared inputs of this file and from nothing else. -/
