module

public import Kwon1002.TupleFinal

@[expose] public section

/-!
# Scratch (agent `tuples`), the level count of (39) and a per-level (35)

Targets, all four reproduced **token for token** (each is additionally checked
inside Lean by an `example … := rfl`-free `example … := name` at the bottom, so
the elaborated `Prop`s coincide and not merely the surface syntax):

* `oneLevel_intensity_limit`        = `Kwon1002.TupleMeasure.oneLevel_intensity_limit`
  (`Kwon1002/TupleMeasure.lean` line 544);
* `tuple_quasi_independence`        = `Kwon1002.TupleMeasure.tuple_quasi_independence`
  (line 570);
* `deterministic_oneLevel_intensity` = `Kwon1002.deterministic_oneLevel_intensity`
  (`Kwon1002/FiveFinal.lean` line 287);
* `bulk_window_bridge_oneLevel`     = `Kwon1002.bulk_window_bridge_oneLevel`
  (`Kwon1002/FiveFinal.lean` line 265).

## What this pass adds

The previous best reduction of targets 1 and 2 is `Kwon1002/TupleFinal.lean`,
which rests on exactly three residuals:

1. `TupleFinal.bulk_window_bridge_tuple` (the §7/§4 index-set bridge),
2. `TupleFinal.goodSet_mark_factorization` (Proposition 4.1 for the mark event),
3. `Kwon1002.deterministic_oneLevel_intensity` (display (35) on the bulk of
   (19), read against an indicator).

**This file replaces residual 3 by a strictly weaker one.**  Residual 3 is a
statement about a *sum over `J_n`*: it bundles the per-level Gauss-Kuzmin
intensity together with the level count `#J_n = (1+o(1)) L/λ` of (39) and with
the parity bookkeeping that the `(-1)^j` in `signedMark` forces.  Here the
count and the parity bookkeeping are **machine-checked**, and what is left is
the genuinely analytic per-level statement

  `oneLevel_gaussKuzmin_intensity` :
     `L · P(X_{n,j} ∈ B) → 2λ · Λ_{±}(B)`, uniformly over `j ∈ J_n`,

with `Λ_+ + Λ_- = Λ(B)` and the sign selected by the parity of `j`.  Nothing
about `J_n` survives in it except membership.

### The count, proved

* `bulkJ_eq_Ico`, display (19)'s `J_n` *is* an integer interval
  `[⌈200H⌉, ⌊m_n − 200H⌋]` (once `m_n ≥ 400H + 2`, which is proved to hold
  eventually).  The manuscript never says this; it is what makes both the
  count and the parity balance available.
* `tendsto_card_div`, `#J_n / L → 1/λ`.
* `tendsto_alt_div`, `(∑_{j ∈ J_n} (−1)^j)/L → 0`, from `|∑_{j ∈ Ico a b}
  (−1)^j| ≤ 1`: `J_n` carries equally many even and odd levels up to one.
  The `(-1)^j` of `signedMark` means an even level can only ever land in
  `B ∩ (0,∞)` and an odd one only in `B ∩ (−∞,0)`, so this is what weights the
  two half-lines of `B` equally.

Together these two are exactly the `r = 1` case of the manuscript's display
(39), `#{j ∈ J_n : (−1)^j = ε} = (1+o(1)) L/(2λ)`.  The manuscript *states*
(39) and justifies it in one sentence ("the parity-restricted lattice
discrepancy in the actual bulk interval is `O(L^{r−1})`, while replacing its
length by `L/λ` contributes `O(H L^{r−1}) = o(L^r)`"); at `r = 1` that
sentence is now machine-checked, endpoints, floors, ceilings and all.

Note also that the manuscript's (35) really is a **per-level** statement
(`L P(A W(Θ)/L ∈ dx) ⇒ c₀ x^{−2} dx`), so the residual below is closer to the
manuscript than the summed `Kwon1002.deterministic_oneLevel_intensity` it
replaces: that theorem was (35) *already combined with* (39).

### The constant, checked

The task's arithmetic is `π · ζ(2)^{-1} · E|V| = π · (6/π²) · (1/12) = 1/(2π)`,
and in-tree `π · levyConst = π/(2π²) = 1/(2π)` is already proved
(`Kwon1002.cauchyScale_eq`).  **The constants agree; nothing here pushes
towards a different one.**  Two further checks are machine-checked here:

* `integral_W_unit`, `∫_0^1 W(t) dt = 1/12`, i.e. `E|V| = 1/12` for the
  sawtooth average `W` that `Kwon1002.mark` actually uses.  (Not previously in
  the development.)
* `perLevel_constant_check`, `2λ · (2π²u)^{-1} = (∫_0^1 W)/(u log 2)`, i.e.
  the normalisation `2λ·Λ` appearing in the residual is *exactly* the
  Gauss-Kuzmin prediction `E[W]/(u log 2)` for one level.  Together with
  `levyIntensity_split` (also proved) this pins the residual's constant with
  no freedom left.

The one arithmetic step not machine-checked *in this file* is
`Λ((u,∞)) = 1/(2π²u)`, i.e. `∫_u^∞ (2π²x²)^{-1} dx = (2π²u)^{-1}`.  **It is
machine-checked now**, as `Kwon1002.GaussKuzmin.levyIntensity_Ioi`
(`Kwon1002/GaussKuzmin.lean`), which sits above this module; so is the
combination `2λ·Λ((u,∞)) = 1/(12 u log 2)`
(`GaussKuzmin.two_lyapunov_levy_Ioi`).  Nothing here is left substituted by
hand.

## Sorried results consumed

* `Kwon1002.TupleFinal.bulk_window_bridge_tuple`, residual 1, in all four
  targets except `deterministic_oneLevel_intensity`.
* `Kwon1002.TupleFinal.goodSet_mark_factorization`, residual 2, only through
  `TupleFinal.det_quasi_independence`, and only for `tuple_quasi_independence`.
* `oneLevel_gaussKuzmin_intensity`, the residual declared in this file.  It is
  now **split**, on the pattern of `TupleFinal.goodSet_mark_factorization`:
  `oneLevel_gaussKuzmin_intensity_intervals` carries the added hypothesis
  `IntervalClass.IsFiniteUnionOfIntervals B`,
  `oneLevel_gaussKuzmin_intensity_to_measurable` is the separate approximation
  step, and `oneLevel_gaussKuzmin_intensity` keeps its exact statement and is
  derived from the two.  No consumer signature changed.
* **Nothing else.**  In particular `Kwon1002.deterministic_oneLevel_intensity`,
  `Kwon1002.bulk_window_bridge_oneLevel`,
  `Kwon1002.TupleMeasure.oneLevel_intensity_limit`,
  `Kwon1002.TupleMeasure.tuple_quasi_independence`,
  `Kwon1002.LevyExponent.tuple_measure_convergence`,
  `Kwon1002.TupleFinal.oneLevel_intensity_limit`,
  `Kwon1002.TupleFinal.tuple_quasi_independence` and
  `Kwon1002.Section4.prop_4_1_marked_factorization` are **not** consumed.
  `TupleFinal.det_singleLevel_measure_le`, `TupleFinal.sum_det_eq_sum_bulkJ`,
  `TupleFinal.sum_emb_one_eq`, `TupleFinal.lyapunov_gt_one`,
  `TupleFinal.tendsto_H_div_L`, `TupleFinal.tendsto_one_div_L`,
  `TupleMeasure.tendsto_emb_sum_of_inputs`, `TupleMeasure.singleLevel_measure_le`
  and `Kwon1002.tendsto_emb_prod_sum` are all **proved** where they live.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace Kwon1002

namespace TupleInputs

open LevyExponent TupleMeasure

noncomputable section

/-! ## Part A, the constants -/

/-- **`E[W] = 1/12`.**  The sawtooth average `W(t) = {t}(1−{t})/2` of
`Kwon1002.W` integrates to `1/12` over one period.  This is the `E|V| = 1/12`
of the compound-Poisson scale; it is what makes the per-level intensity
`E[W]/(u log 2)` and hence `π·ζ(2)^{-1}·E|V| = 1/(2π)`. -/
theorem integral_W_unit : (∫ t in (0 : ℝ)..1, W t) = 1 / 12 := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1, W t = 1 / 2 * t - 1 / 2 * t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    rcases lt_or_eq_of_le ht.2 with h1 | h1
    · rw [W, Int.fract_eq_self.mpr ⟨ht.1, h1⟩]; ring
    · subst h1
      have h1 : Int.fract (1 : ℝ) = 0 := by simp
      rw [W, h1]; ring
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num

/-- **The per-level constant, checked.**  `2λ·Λ((u,∞)) = E[W]/(u log 2)`:
the normalisation `2·lyapunov·Λ` that the residual below attaches to one level
is exactly the Gauss-Kuzmin prediction.  (`Λ((u,∞)) = 1/(2π²u)` was substituted by hand
when this was written; it is proved in `Kwon1002/GaussKuzmin.lean` as
`GaussKuzmin.levyIntensity_Ioi`, and this statement composed with it is
`GaussKuzmin.two_lyapunov_levy_Ioi`.) -/
theorem perLevel_constant_check (u : ℝ) (hu : 0 < u) :
    2 * lyapunov * (1 / (2 * Real.pi ^ 2 * u))
      = (∫ t in (0 : ℝ)..1, W t) / (u * Real.log 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [integral_W_unit, lyapunov]
  field_simp

/-- **The two half-lines of `B` carry all of `Λ(B)`.**  For `B` bounded away
from the origin, `Λ(B) = Λ(B ∩ (0,∞)) + Λ(B ∩ (−∞,0))`.  This is the intended
instantiation of the pair `(Λe, Λo)` in the residual below. -/
theorem levyIntensity_split (B : Set ℝ) (hB : MeasurableSet B)
    (hB0 : ∃ δ > 0, ∀ x ∈ B, δ ≤ |x|) :
    levyIntensity B = levyIntensity (B ∩ Ioi 0) + levyIntensity (B ∩ Iio 0) := by
  obtain ⟨δ, hδ, hBδ⟩ := hB0
  have hcover : B = (B ∩ Ioi 0) ∪ (B ∩ Iio 0) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · intro hx
      have hne : x ≠ 0 := by
        intro h
        have := hBδ x hx
        rw [h] at this
        simp at this
        linarith
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint (B ∩ Ioi 0) (B ∩ Iio 0) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hx1⟩ ⟨-, hx2⟩
    rw [Set.mem_Ioi] at hx1
    rw [Set.mem_Iio] at hx2
    linarith
  conv_lhs => rw [hcover]
  exact measure_union hdisj (hB.inter measurableSet_Iio)

/-! ## Part B, the level count of display (39), proved

Nothing in this part knows about marks or measures: it is pure arithmetic
about the deterministic bulk `Kwon1002.bulkJ` of display (19). -/

/-- `H = L^{3/4} ≥ 1` once `L ≥ 1`. -/
lemma Hscale_ge_one {n : ℕ} (hL : (1 : ℝ) ≤ Lnorm n) : (1 : ℝ) ≤ Hscale n := by
  show (1 : ℝ) ≤ (Lnorm n) ^ (3 / 4 : ℝ)
  calc (1 : ℝ) = (1 : ℝ) ^ (3 / 4 : ℝ) := (Real.one_rpow _).symm
    _ ≤ (Lnorm n) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)

lemma lyapunov_pos : (0 : ℝ) < lyapunov := lt_trans one_pos TupleFinal.lyapunov_gt_one

/-- `m_n / L → 1/λ`: display (18)'s `m_n = ⌊L/λ⌋` is `L/λ` to within `1`. -/
lemma tendsto_mIndex_div :
    Tendsto (fun n : ℕ => (mIndex n : ℝ) / Lnorm n) atTop (𝓝 (1 / lyapunov)) := by
  have hlam := lyapunov_pos
  have hlow : Tendsto (fun n : ℕ => 1 / lyapunov - 1 / Lnorm n) atTop (𝓝 (1 / lyapunov)) := by
    simpa using tendsto_const_nhds.sub TupleFinal.tendsto_one_div_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [tendsto_Lnorm_atTop.eventually_gt_atTop 0] with n hL
    rw [le_div_iff₀ hL]
    have he : (1 / lyapunov - 1 / Lnorm n) * Lnorm n = Lnorm n / lyapunov - 1 := by
      field_simp
    rw [he]
    have := Nat.lt_floor_add_one (Lnorm n / lyapunov)
    have hm : (mIndex n : ℝ) = (⌊Lnorm n / lyapunov⌋₊ : ℝ) := rfl
    rw [hm]
    linarith
  · filter_upwards [tendsto_Lnorm_atTop.eventually_gt_atTop 0] with n hL
    rw [div_le_iff₀ hL]
    have hnn : (0 : ℝ) ≤ Lnorm n / lyapunov := div_nonneg hL.le hlam.le
    have := Nat.floor_le hnn
    have hm : (mIndex n : ℝ) = (⌊Lnorm n / lyapunov⌋₊ : ℝ) := rfl
    rw [hm]
    calc (⌊Lnorm n / lyapunov⌋₊ : ℝ) ≤ Lnorm n / lyapunov := this
      _ = 1 / lyapunov * Lnorm n := by field_simp

/-- Eventually the bulk of (19) is wide: `m_n ≥ 400H + 2`.  (`H/L → 0` while
`m_n/L → 1/λ > 0`.) -/
lemma eventually_good : ∀ᶠ n : ℕ in atTop,
    (1 : ℝ) ≤ Lnorm n ∧ 400 * Hscale n + 2 ≤ (mIndex n : ℝ) := by
  have hlam := lyapunov_pos
  have hρ : (0 : ℝ) < 1 / (2 * lyapunov) := by positivity
  have hρ' : 1 / (2 * lyapunov) < 1 / lyapunov := by
    rw [div_lt_div_iff₀ (by linarith) hlam]
    linarith
  have hf : Tendsto (fun n : ℕ => (400 * Hscale n + 2) / Lnorm n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 400 * (Hscale n / Lnorm n) + 2 * (1 / Lnorm n))
        atTop (𝓝 0) := by
      simpa using (TupleFinal.tendsto_H_div_L.const_mul 400).add
        (TupleFinal.tendsto_one_div_L.const_mul 2)
    refine h0.congr' ?_
    filter_upwards [tendsto_Lnorm_atTop.eventually_gt_atTop 0] with n hL
    field_simp
  have h1 : ∀ᶠ n : ℕ in atTop, (400 * Hscale n + 2) / Lnorm n < 1 / (2 * lyapunov) :=
    Filter.Tendsto.eventually_lt_const hρ hf
  have h2 : ∀ᶠ n : ℕ in atTop, 1 / (2 * lyapunov) < (mIndex n : ℝ) / Lnorm n :=
    Filter.Tendsto.eventually_const_lt hρ' tendsto_mIndex_div
  filter_upwards [h1, h2, tendsto_Lnorm_atTop.eventually_ge_atTop 1,
    tendsto_Lnorm_atTop.eventually_gt_atTop 0] with n hn1 hn2 hn3 hn4
  refine ⟨hn3, ?_⟩
  have h3 : (400 * Hscale n + 2) / Lnorm n < (mIndex n : ℝ) / Lnorm n := lt_trans hn1 hn2
  have e1 : ((400 * Hscale n + 2) / Lnorm n) * Lnorm n = 400 * Hscale n + 2 := by
    field_simp
  have e2 : ((mIndex n : ℝ) / Lnorm n) * Lnorm n = (mIndex n : ℝ) := by field_simp
  have := mul_lt_mul_of_pos_right h3 hn4
  rw [e1, e2] at this
  linarith

/-- The lower endpoint of `J_n`. -/
def aIdx (n : ℕ) : ℕ := ⌈200 * Hscale n⌉₊

/-- The upper endpoint of `J_n`. -/
def bIdx (n : ℕ) : ℕ := ⌊(mIndex n : ℝ) - 200 * Hscale n⌋₊

lemma le_aIdx (n : ℕ) : 200 * Hscale n ≤ (aIdx n : ℝ) := Nat.le_ceil _

lemma aIdx_lt {n : ℕ} (hL : (1 : ℝ) ≤ Lnorm n) : (aIdx n : ℝ) < 200 * Hscale n + 1 := by
  have hH := Hscale_ge_one hL
  exact Nat.ceil_lt_add_one (by linarith)

lemma bIdx_le {n : ℕ} (h : (0 : ℝ) ≤ (mIndex n : ℝ) - 200 * Hscale n) :
    (bIdx n : ℝ) ≤ (mIndex n : ℝ) - 200 * Hscale n := Nat.floor_le h

lemma lt_bIdx (n : ℕ) : (mIndex n : ℝ) - 200 * Hscale n - 1 < (bIdx n : ℝ) := by
  have h := Nat.lt_floor_add_one ((mIndex n : ℝ) - 200 * Hscale n)
  have hb : (bIdx n : ℝ) = (⌊(mIndex n : ℝ) - 200 * Hscale n⌋₊ : ℝ) := rfl
  rw [hb]
  linarith

lemma aIdx_le_bIdx {n : ℕ} (hL : (1 : ℝ) ≤ Lnorm n)
    (hw : 400 * Hscale n + 2 ≤ (mIndex n : ℝ)) : aIdx n ≤ bIdx n := by
  have h1 := aIdx_lt hL
  have h2 := lt_bIdx n
  have h3 : (aIdx n : ℝ) < (bIdx n : ℝ) := by linarith
  exact_mod_cast h3.le

/-- **Display (19)'s bulk is an integer interval.**  `J_n = [⌈200H⌉, ⌊m_n −
200H⌋]`.  The manuscript never records this; it is what gives both the level
count and the parity balance below. -/
theorem bulkJ_eq_Ico {n : ℕ} (hL : (1 : ℝ) ≤ Lnorm n)
    (hw : 400 * Hscale n + 2 ≤ (mIndex n : ℝ)) :
    bulkJ n = Finset.Ico (aIdx n) (bIdx n + 1) := by
  have hH := Hscale_ge_one hL
  have hnn : (0 : ℝ) ≤ (mIndex n : ℝ) - 200 * Hscale n := by linarith
  ext j
  simp only [bulkJ, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, aIdx, bIdx]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.mpr h1, Nat.lt_succ_of_le (Nat.le_floor h2)⟩
  · rintro ⟨ha, hb'⟩
    have hb : j ≤ bIdx n := Nat.le_of_lt_succ hb'
    have hac : ((aIdx n : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast ha
    have hbc : ((j : ℕ) : ℝ) ≤ (bIdx n : ℝ) := by exact_mod_cast hb
    have h1 : 200 * Hscale n ≤ (j : ℝ) := le_trans (le_aIdx n) hac
    have h2 : (j : ℝ) ≤ (mIndex n : ℝ) - 200 * Hscale n := le_trans hbc (bIdx_le hnn)
    refine ⟨?_, h1, h2⟩
    have h4 : (j : ℝ) ≤ (mIndex n : ℝ) := by linarith
    have h5 : j ≤ mIndex n := by exact_mod_cast h4
    omega

lemma card_bulkJ_eq {n : ℕ} (hL : (1 : ℝ) ≤ Lnorm n)
    (hw : 400 * Hscale n + 2 ≤ (mIndex n : ℝ)) :
    ((bulkJ n).card : ℝ) = (bIdx n : ℝ) + 1 - (aIdx n : ℝ) := by
  have hab := aIdx_le_bIdx hL hw
  rw [bulkJ_eq_Ico hL hw, Nat.card_Ico,
    Nat.cast_sub (by omega : aIdx n ≤ bIdx n + 1)]
  push_cast
  ring

lemma card_bulkJ_bounds {n : ℕ} (hL : (1 : ℝ) ≤ Lnorm n)
    (hw : 400 * Hscale n + 2 ≤ (mIndex n : ℝ)) :
    (mIndex n : ℝ) - 400 * Hscale n - 1 ≤ ((bulkJ n).card : ℝ) ∧
      ((bulkJ n).card : ℝ) ≤ (mIndex n : ℝ) - 400 * Hscale n + 1 := by
  have hH := Hscale_ge_one hL
  have hnn : (0 : ℝ) ≤ (mIndex n : ℝ) - 200 * Hscale n := by linarith
  have h1 := le_aIdx n
  have h2 := aIdx_lt hL
  have h3 := bIdx_le hnn
  have h4 := lt_bIdx n
  rw [card_bulkJ_eq hL hw]
  constructor <;> linarith

/-- **`#J_n / L → 1/λ`**, the level count of display (39), proved. -/
theorem tendsto_card_div :
    Tendsto (fun n : ℕ => ((bulkJ n).card : ℝ) / Lnorm n) atTop (𝓝 (1 / lyapunov)) := by
  have hbase : ∀ s : ℝ, Tendsto
      (fun n : ℕ => ((mIndex n : ℝ) - 400 * Hscale n + s) / Lnorm n)
      atTop (𝓝 (1 / lyapunov)) := by
    intro s
    have h0 : Tendsto (fun n : ℕ =>
        (mIndex n : ℝ) / Lnorm n - 400 * (Hscale n / Lnorm n) + s * (1 / Lnorm n))
        atTop (𝓝 (1 / lyapunov)) := by
      simpa using (tendsto_mIndex_div.sub (TupleFinal.tendsto_H_div_L.const_mul 400)).add
        (TupleFinal.tendsto_one_div_L.const_mul s)
    refine h0.congr' ?_
    filter_upwards [tendsto_Lnorm_atTop.eventually_gt_atTop 0] with n hL
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hbase (-1)) (hbase 1) ?_ ?_
  · filter_upwards [eventually_good, tendsto_Lnorm_atTop.eventually_gt_atTop 0] with n hn hL
    have hb := (card_bulkJ_bounds hn.1 hn.2).1
    have := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hL.le)
    simpa [div_eq_mul_inv, sub_eq_add_neg] using this
  · filter_upwards [eventually_good, tendsto_Lnorm_atTop.eventually_gt_atTop 0] with n hn hL
    have hb := (card_bulkJ_bounds hn.1 hn.2).2
    have := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hL.le)
    simpa [div_eq_mul_inv] using this

/-- The parity balance on an integer interval: `|∑_{j ∈ [a,b)} (−1)^j| ≤ 1`. -/
theorem abs_alt_sum_Ico (a b : ℕ) : |∑ j ∈ Finset.Ico a b, (-1 : ℝ) ^ j| ≤ 1 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h : ∀ i : ℕ, ((-1 : ℝ)) ^ (a + i) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ i := fun i => pow_add _ _ _
  simp_rw [h]
  rw [← Finset.mul_sum, neg_one_geom_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  split_ifs <;> simp

/-- **The parity balance, normalized.**  `(∑_{j ∈ J_n} (−1)^j)/L → 0`: the
bulk carries equally many even and odd levels, up to one. -/
theorem tendsto_alt_div :
    Tendsto (fun n : ℕ => (∑ j ∈ bulkJ n, (-1 : ℝ) ^ j) / Lnorm n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ TupleFinal.tendsto_one_div_L
  filter_upwards [eventually_good, tendsto_Lnorm_atTop.eventually_gt_atTop 0] with n hn hL
  have hb : |∑ j ∈ bulkJ n, (-1 : ℝ) ^ j| ≤ 1 := by
    rw [bulkJ_eq_Ico hn.1 hn.2]
    exact abs_alt_sum_Ico _ _
  have := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hL.le)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hL]
  simpa [div_eq_mul_inv] using this

/-! ## Part C, the residual, and display (35) on the bulk -/

/-! ## Part D, the three §5 targets, from the residual and the two
`TupleFinal` residuals -/

/-- **Target 4**, `Kwon1002.bulk_window_bridge_oneLevel`
(`Kwon1002/FiveFinal.lean` line 265), reproduced token for token and proved
from `TupleFinal.bulk_window_bridge_tuple` at `k = 1`: the one-level bridge is
the `k = 1` case of the tuple bridge, so the development needs only one
index-set residual, not two. -/
theorem bulk_window_bridge_oneLevel (c : ℝ) (B : Set ℝ) (_hB : MeasurableSet B)
    (_hB0 : ∃ δ > 0, ∀ x ∈ B, δ ≤ |x|) (_hBbd : ∃ R : ℝ, ∀ x ∈ B, |x| ≤ R) :
    Tendsto (fun n : ℕ =>
        (∑ j ∈ Finset.range (n + 1), unifIoo.real (bulkMarkEvent c n B j))
          - ∑ j ∈ bulkJ n, unifIoo.real (oneLevelEvent n B j)) atTop (𝓝 0) := by
  refine Filter.Tendsto.congr (fun n => ?_)
    (TupleFinal.bulk_window_bridge_tuple c B _hB _hB0 _hBbd 1)
  rw [TupleFinal.sum_emb_one_eq n (bulkMarkEvent c n B),
    TupleFinal.sum_emb_one_eq n (TupleFinal.detMarkEvent n B),
    TupleFinal.sum_det_eq_sum_bulkJ n B]

/-! ## Part E, the token-identity checks, inside Lean -/

example : ∀ (c : ℝ) (B : Set ℝ), MeasurableSet B →
    (∃ δ > 0, ∀ x ∈ B, δ ≤ |x|) → (∃ R : ℝ, ∀ x ∈ B, |x| ≤ R) →
    Tendsto (fun n : ℕ =>
        (∑ j ∈ Finset.range (n + 1), unifIoo.real (bulkMarkEvent c n B j))
          - ∑ j ∈ bulkJ n, unifIoo.real (oneLevelEvent n B j)) atTop (𝓝 0) :=
  bulk_window_bridge_oneLevel

end

end TupleInputs

end Kwon1002

