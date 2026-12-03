# Erdős 1002 Lean Formalization

This repository contains the completed collaborative Lean 4 formalization of Sangyoon Kwon's proof of [Erdős Problem 1002](https://www.erdosproblems.com/1002).

## Status

**Erdős Problem 1002 is proved.** `Kwon1002.ProofComplete.erdos1002Conclusion`
is the manuscript's Theorem 1.1 — the distribution functions of
`S_n(α)/log n` converge pointwise to the centred Cauchy law of scale
`1/(2π)` — and it depends on exactly `propext`, `Classical.choice` and
`Quot.sound`, with no placeholder anywhere in its dependency closure.
The existential form Erdős asked for, `erdos1002Official`, is proved
alongside it. Both carry `assert_no_sorry`.

Reproduce it:

```
lake build
lake env lean scripts/closure.leanscript   # sorry-leaves: []  for both forms
lake env lean scripts/sweep.leanscript     # axiom census over the whole namespace
```

The two check scripts carry the extension `.leanscript` rather than `.lean`
because they must not be Lean modules: a module sees only the public part
of what it imports, and these scripts need the proof terms.

The theorem is stated in `Kwon1002/Statement.lean` against the problem's
own data and is not restated anywhere on the route, so there is no
paraphrase between the goal and the proof.

## Statement and Comparator check

`Challenge.lean` states the two advertised theorems and nothing else, using
only Mathlib definitions: `Erdos1002.erdos_1002`, the problem as posed and
copied verbatim from `google-deepmind/formal-conjectures`, and
`Erdos1002.erdos_1002_cauchy`, the explicit Cauchy limit. `Solution.lean`
proves the same two declarations from this development. `comparator.json`
tells [Comparator](https://github.com/leanprover/comparator) to check that
the statements match and that the proofs use only `propext`, `Quot.sound`
and `Classical.choice`.

```
python3 scripts/check-lean-sources.py   # every .lean file is a module
bash scripts/verify-comparator.sh       # Lean kernel, NanoDa and con-ron
```

Both scripts are taken from the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).
`formalization.yaml` records authorship, sources and how automation was
used.

## What the formalization found

Beyond the theorem, this project caught a class of defect that reading
does not: statements that were false as written, a class that provably
could not contain what it was assumed to contain, a duplicate declaration
whose resolution depended on import order and which the axiom checker was
structurally blind to, and a silent vacuity above one level. Several led
to revisions of the manuscript between versions 5 and 10.

They are collected, with their counterexamples and repairs, in
[FINDINGS.md](FINDINGS.md). Every counterexample cited there is itself a
proved theorem in this repository.

## Independent reverification

The completed development was rebuilt from source on a machine that had
never seen it, twice, under Lean toolchains compiled independently with
gcc and with clang: mathlib and the development built with no cache, the
project's own gates re-run, the whole environment replayed through
`lean4checker`, and olean digests compared across the two legs. Both legs
passed every stage and all 131 oleans were byte-identical. Logs and
method are in [verification/](verification/README.md).

That reverification was run on the Lean v4.27.0 tree at commit `a3a10db`.
It predates the port to Lean v4.35.0 and the removal of unused files, and
has not been repeated on the current tree.

## Chronology

- **13 July 2026.** Sangyoon Kwon makes the proof public: the manuscript
  repository
  [erdos-problem-1002-cauchy-limit](https://github.com/ronut01/erdos-problem-1002-cauchy-limit)
  is created at 06:32 UTC and its first commit,
  [`5f00aa94bc`](https://github.com/ronut01/erdos-problem-1002-cauchy-limit/commit/5f00aa94bc6a725e8e93332e0d71b17752936100),
  follows a minute later. This is the first public disclosure of a proof
  of Erdős Problem 1002.
- **21 July 2026.** Shouqiao Wang publishes an independent proof
  ([`387fa90aa7`](https://github.com/ShouqiaoW/erdos/commit/387fa90aa7797f4184c54f85b5f2c1d76ef8d536)).
- **23 July 2026.** On the erdosproblems.com forum, the moderator
  [acknowledges](https://www.erdosproblems.com/forum/thread/proof-claim:5696d3e04e534ecb9499ca740088584a#post-7996) that Kwon posted a link to his proposed
  solution on 13 July, and explains that it was not listed then because of
  a moderation policy that changed the next day. Kwon's proof claim is
  listed the same day.
- **24 July 2026.** Wang [writes](https://www.erdosproblems.com/forum/thread/proof-claim:5696d3e04e534ecb9499ca740088584a#post-8036): "I am happy to
  acknowledge that you reached the proposed answer earlier. Our proof was
  developed independently." The same day he adds a Lean 4 formalization of
  his proof
  ([`a4ae3a7cf4`](https://github.com/ShouqiaoW/erdos/commit/a4ae3a7cf494331ab5b297c4680456c95aa38a3b)).
  This is the first formalization of the result.
- **1 August 2026.** Ibby Mian and Shayaan Siddique publish an independent
  [verification report](https://github.com/ibrahimmian36/Tesserarius/blob/main/reports/erdos-1002.md)
  that records both dates and the independence of the two proofs, and a
  [referee report](https://github.com/ronut01/erdos-problem-1002-cauchy-limit/blob/revision/referee_report_2026-08-01.pdf)
  on Kwon's manuscript.
- **23 August 2026.** This formalization of Kwon's proof is complete.

The two proofs reach the same Cauchy law by different routes, and each
author has publicly acknowledged the other's independence. The forum lists
Wang's proof claim with an earlier submission time (21 July) than Kwon's
(23 July) only because Kwon's 13 July post was declined under the earlier
policy; the moderator's note linked above records this.

## Registration and archived copies

- **Palomar registry.** This formalization is registered as
  [PALOMAR-2026-12-03-000022](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000022&version=1)
  (version 1), at commit
  [`df65b95a89`](https://github.com/ronut01/erdos1002-lean/tree/df65b95a89f70893050d4c8eae554232af255519).
  Registration records that Lean's kernel, NanoDa and con-ron accepted
  `Solution` against `Challenge` at that commit and that the registry's
  editorial checks found no blocking problem; it is not an endorsement.
- **Manuscript.** Version 11, the one formalized here:
  [doi:10.5281/zenodo.24737691](https://doi.org/10.5281/zenodo.24737691).
  The original 13 July 2026 release, unmodified:
  [doi:10.5281/zenodo.24737673](https://doi.org/10.5281/zenodo.24737673).
  [doi:10.5281/zenodo.24737672](https://doi.org/10.5281/zenodo.24737672)
  always resolves to the latest version. Zenodo dates these deposits
  2 December 2026; the 13 July date rests on the manuscript repository's
  history, which Software Heritage holds as
  [`swh:1:snp:1394dfb786ea99248f80581fd8cc2aa6abdac94e`](https://archive.softwareheritage.org/swh:1:snp:1394dfb786ea99248f80581fd8cc2aa6abdac94e;origin=https://github.com/ronut01/erdos-problem-1002-cauchy-limit).
- **This repository.** Release
  [v1.0.0](https://github.com/ronut01/erdos1002-lean/releases/tag/v1.0.0)
  is archived as
  [doi:10.5281/zenodo.24774338](https://doi.org/10.5281/zenodo.24774338);
  [doi:10.5281/zenodo.24774337](https://doi.org/10.5281/zenodo.24774337)
  always resolves to the latest release. The release is the registered
  commit plus documentation; no Lean file differs. Software Heritage holds
  the registered commit as
  [`swh:1:rev:df65b95a89f70893050d4c8eae554232af255519`](https://archive.softwareheritage.org/swh:1:rev:df65b95a89f70893050d4c8eae554232af255519;origin=https://github.com/ronut01/erdos1002-lean).

## Scope and provenance

- Sangyoon Kwon's mathematical manuscript remains his separately submitted, sole-authored work.
- This repository is the separate collaborative Lean 4 companion project with Ibrahim Mian and Shayaan Siddique.
- The independent pre-collaboration audit was completed and published before this collaboration began. Subsequent review and development are collaborative work.
- This project formalizes Kwon's proof architecture and is distinct from Shouqiao Wang's independent proof and formalization.

See the [independent verification report](https://github.com/ibrahimmian36/Tesserarius/blob/main/reports/erdos-1002.md) for the dated audit record and collaboration disclosure.

## Collaboration

Repository collaborators may commit and push directly to `main`; pull requests are not required. Force-pushing to or deleting `main` should remain disabled.

## License

Apache License 2.0. See [LICENSE](LICENSE).

## Verification snapshot (2026-12-01)

The Lean development builds against Lean v4.35.0 and mathlib pinned in
`lake-manifest.json`.

**2,296 theorems, all of them axiom-clean**: every one depends on exactly
`propext`, `Classical.choice` and `Quot.sound`. No declaration in
`Kwon1002` or in the vendored `Erdos1002` uses `sorry`, and none is a
custom axiom. The exploratory and superseded statements that earlier
snapshots kept as placeholders have been removed, together with the files
the main theorem never used. Every figure here is reproducible by running
`lake env lean scripts/sweep.leanscript`.

**The large-deviation input is closed.** Display (16) is proved
(`Kwon1002/LDDeviation.lean`, `continuant_large_deviation`): for all
`r ≥ 1` and `v > 0`,

```
Leb{α ∈ (0,1) : |log q_r − λ·r| > v} ≤ C·exp(−c·min(v²/r, v/(1+log(r+1))²))
```

with `λ = π²/(12 log 2)` — and the identification of that closed form as
the Gauss mean of `−log` is itself proved
(`LDLyapunov.integral_neg_log_gauss`), so nothing is parameterized.
Display (20) follows as a **proved instance of `P42Cases.Display20`** at
every window constant: `display20_of_pos` and `display20_holds` in
`Kwon1002/LDMain.lean`. Its two conditional consumers are now
unconditional: the retained-cylinder cut
(`nonzero_mode_cut_unconditional`, step 1 of the nonzero-mode chain of
§4) and the corrected Lemma 6.3 good-cylinder selection
(`good_cylinder_selection_unconditional`).

On (16) the manuscript and the formalization take different routes to the
same estimate, by agreement with the author. The manuscript proves it
through the perturbed transfer operator, analytic perturbation of the
leading eigenvalue, and a Chernoff argument, with Vallée (Acta Arith. 81,
1997) as the Gauss-specific reference for that framework. This
development proves the same bound by a self-contained route built on the
mixing estimates already formalized here, since reproducing the full
perturbation machinery in Lean would be disproportionate. Shouqiao Wang's
vendored code is used throughout as shared Gauss-transfer infrastructure,
not as route-specific proof architecture.

The route, now carried out in `Kwon1002/LD*.lean`: the exact spine
`log q_r ≤ Σ_{i<r}(−log x_i) ≤ log q_r + log 2` from the identity
`q_{k+1}β_k + q_k β_{k+1} = 1` (`LDSpine`); the centering
`∫(−log x)dν = π²/(12 log 2)` by the alternating moment series against
Euler's `ζ(2)` (`LDLyapunov`); truncation at cap `u ≍ 4 log r` with a
dyadic-rank excess tail over the digit-tail product (`LDExcess`);
cap-uniform covariance decay by distance-dependent recapping through the
Lipschitz contraction (`LDVariance`); relative ψ-type decoupling of an
arbitrary bounded nonnegative future from the digit past through the
in-tree cylinder conditional densities (`LDPsi`); digit-window block
approximation and the two-parity exponential-moment bound (`LDBlocks`);
and the Chernoff assembly (`LDDeviation`). The proved exponent is
`min(v²/r, v/(1+log(r+1))²)`: identical to the manuscript's on the
quadratic branch, with a `log²r` loss on the linear branch that no
consumer uses — display (20) sits at `v ≍ L^{3/4}`, `r ≤ 2m_n ≍ L`,
where both branches deliver the required `e^{−c√L}` with margin. The
verbatim linear branch `e^{−cv}` for `v ≳ r/log²r` is a spectral-gap
statement and is deliberately not claimed.

Section 2 is formalized. Section 3 is formalized apart from Lemma 3.1(i),
which this development does not use. The conditional multi-block mixing
estimate is obtained instead by taking Shouqiao Wang's Lipschitz contraction
from the vendored substrate (rate `527/540`) and transferring it to bounded
variation by an explicit mollification, giving a spectral gap at rate
`√(527/540)` with the constant depending on the BV norm as Lemma 3.2
requires. A BV Lasota-Yorke inequality, `Var(Lf) ≤ (3/4)·Var f + ‖f‖₁`, is
separately proved here but is deliberately not on that critical path; it is
used for its variation lemmas. Lemma 3.3 comes through the word-reversal
argument.
Section 5's analytic core is formalized, including the characteristic
function of the limit law; the scale 1/(2π) is confirmed by three
independent routes inside Lean.

The natural extension of section 6 is now fully constructed and its
dynamics proved: the base measure is a probability measure with both
coordinate marginals the Gauss measure; the extension map, its inverse,
and the Gauss-torus skew product all preserve it; **the skew product is
mixing (Lemma 6.2), proved for arbitrary measurable sets**, with the
cylinder-character class shown dense in L²; the system is ergodic; the
no-reset probability tends to zero; and the invariant carry graph of
display (56) exists with the absolute bound `D = 9`. Lemma 6.1, the window
laws, the resonance obstruction (50), and the event-truncation step of
Proposition 6.4 are proved. The corrected Lemma 6.3 selection and the
§4 retained-cylinder cut are now unconditional consequences of the proved
display (20).

**Section 4 is complete.** Proposition 4.1 (display (27)) and
Proposition 4.2 (display (34)) are both proved unconditionally and
axiom-clean, each pinned to the manuscript's own statement by a
machine-checked identity guard. The last two steps to fall were the
Lebesgue-conditional stationary-mean replacement, which turns on the
observation that the Gauss density ratio is Lipschitz and so constant to
the order of a retained cylinder's diameter, and the super-resonance
branch of case 3.

**Section 7 is complete**, and the main theorem is proved as a
conditional. `Section7.section7Bridge_holds` discharges the stopping-time
and index-set analysis outright, and
`Master.erdos1002Conclusion_of` assembles Erdős 1002 from its hypotheses,
axiom-clean. The centering is removed with no hypotheses at all, using
the exact symmetry `S_N(1−α) = −S_N(α)` against the strict crossing of
the Cauchy distribution function at one half.

**Section 5 is complete.** Corollary 5.3
(`TailTransferCauchy.principal_cauchy_law_T`, pinned to the canonical
`Kwon1002.principal_cauchy_law` by a machine-checked identity) is proved
unconditionally. The route: the characteristic function of the large-jump
part is expanded by `Finset.prod_add` into layers, each layer's limit
obtained from a multi-set tuple factorization proved against Proposition
4.1, with the deterministic Lamé cap supplying a `(8C)^k/k!` domination
uniform in `n`; a one-sided Beurling–Selberg bracket carries the
one-level law from the symbol class of display (24) to indicators, which
that class provably cannot contain; and the off-diagonal covariance is
transferred from the random stopping-time index set to the deterministic
bulk by a window bridge in covariance currency, converted from event
currency by a layer-cake argument.

**Section 6 is complete.** Proposition 6.4 was proved by the manuscript's
author and merged at `d514e0b`, closing the last input to Theorem 1.1.

`wang_substrate/` contains Shouqiao Wang's MIT-licensed infrastructure,
vendored verbatim at commit `d28713ac8245` with a provenance header added to
each file, and used with his explicit agreement. See `wang_substrate/PROVENANCE.md`.

`manuscript/` holds every version of the manuscript received, pinned by
sha256 in `manuscript/PROVENANCE.md`. The current target is **version 11**
(August 25, 2026), the arXiv submission version. No theorem statement,
numbered equation, or constant changed between the reconciled v8 target and
v11, so the completed v8 reconciliation (`RECONCILIATION_V8.md`) carries over
unchanged. See `manuscript/PROVENANCE.md` for the version-by-version record.
