<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Theorem 1.1 and versions of all 10 numbered supporting statements (Lemmas 2.1, 2.2(i)–(ii), Propositions 2.3–2.4, Proposition 3.1, Lemmas 3.2–3.3, Lemmas 4.1–4.2, and Proposition 4.3) are proved in `ContinuumAnalyticMass`: 3 statements (`lemma_2_1_domain`/`lemma_2_1_slit`, `lemma_2_2_ising_pos`, and `lemma_4_2`) without external hypothesis structures and the remaining statements given explicit typed theorem parameters (`ContinuumQFTInputs`, `IsingGrowthInputs`, zero custom Lean axioms) covering cited continuum Ising/`φ⁴` literature results as well as unformalized steps of this paper's own proof. The main headline result (`theorem_1_1`) is compared with Comparator in `RegistryChallenge.lean`; the 10 supporting statements are proved in `ContinuumAnalyticMass` and omitted from the `RegistryChallenge.lean` comparison. Each theorem uses only the inputs in its statement.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the compared theorem that is proved is exactly the one we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_continuum-ising-phi4-analytic-mass/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: The Lightest Particle Mass Varies Real-Analytically in Nonzero-Field Continuum 2D/3D Ising and 2D/Above-Critical 3D φ⁴, Growing Strictly in Ising

Theorem numbers as in version 1 of the paper.

3 statements (`lemma_2_1_domain` / `lemma_2_1_slit`, `lemma_2_2_ising_pos`, `lemma_4_2`) in `ContinuumAnalyticMass/Paper/Statements.lean` are proved without external hypothesis structures, and the remaining statements (`theorem_1_1`, `lemma_2_2_complex_schwinger`, `proposition_2_3`, `proposition_2_4`, `proposition_3_1`, `lemma_3_2`, `lemma_3_3`, `lemma_4_1`, `proposition_4_3`) are proved given explicit typed theorem parameters (not custom Lean axioms) that package both cited continuum Ising/`φ⁴` literature inputs and unformalized operator/measure-theoretic/rescaling steps argued in the paper itself. The main theorem (`theorem_1_1`) is compared by Comparator in `RegistryChallenge.lean` / `comparator.json`; the 10 supporting statements are proved in `ContinuumAnalyticMass` and omitted from the `RegistryChallenge.lean` comparison. Each theorem uses only the inputs in its statement.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_continuum-ising-phi4-analytic-mass).

## What is proved

Theorem 1.1 and versions of all 10 numbered supporting statements of version 1 are proved in `ContinuumAnalyticMass/Paper/Statements.lean` (exported through `RegistrySolution.lean`), with zero `sorry` in `ContinuumAnalyticMass` and zero custom `axiom` declarations. The background real-analytic implicit function theorem is proved in `ContinuumAnalyticMass/External/AnalyticImplicit.lean` (adapted under Apache-2.0 from Google DeepMind `PaperLib`).

### Compared with Comparator (1 statement in `RegistryChallenge.lean` / `comparator.json`)

1. **`ContinuumAnalyticMass.Paper.theorem_1_1`** — Theorem 1.1 (`thm:main`): for every model family label `F` among `(A)` `planarIsing c`, `(B)` `phi4Two lam hlam mu` (`0 < lam`), `(C)` `phi4Three lam mu mu_c hlam hmu` (`0 < lam`, `mu_c < mu`, where `mu_c` is any real number below `mu` and Lean does not define the critical mass `μ_c(λ)`), and `(D)` `ising3D regime`, and any mass function `m = qft.m` supplied with `qft : ContinuumQFTInputs F` and `ig : IsingGrowthInputs F qft.m`, `m` is real-analytic and nondecreasing on `(0, ∞)`, even (`m(-u) = m(u)`, directly from the assumed field `qft.m_even`), and real-analytic and nonincreasing on `(-∞, 0)`. Moreover, when `F.isIsing = true` (families `(A)` and `(D)`), `m(u) → ∞` as `|u| → ∞`, and `m` is strictly increasing on `(0, ∞)` and strictly decreasing on `(-∞, 0)`.

### Also proved in `ContinuumAnalyticMass` (not compared in `RegistryChallenge.lean`)

- **Without external hypothesis structures (`ContinuumAnalyticMass/Paper/Statements.lean`):**
  - `lemma_2_1_domain`, `lemma_2_1_slit` (Lemma 2.1, general-domain and exact slit-disc two-constants theorems, eqs. (2.1)–(2.2)).
  - `lemma_2_2_ising_pos` (Lemma 2.2(i), finite-graph ferromagnetic Ising Lee–Yang positivity via Asano contraction; the lattice `φ⁴` half of Lemma 2.2(i) is not formalized).
  - `lemma_4_2` (Lemma 4.2, elementary cross lemma in `ℂ × ℂ` for compact `K ⊆ D`; does not require `D₀` to be connected).
- **Given explicit typed input structures (`ContinuumAnalyticMass/Paper/Statements.lean`):**
  - `lemma_2_2_complex_schwinger` (Lemma 2.2(ii), uniform complex analytic continuation and compact-set bounds on `ℍ_+` for connected `n`-point Schwinger functions over the abstract test-function type `sw.TestFun`).
  - `proposition_2_3` (Proposition 2.3, complex analyticity and uniform exponential decay of `G_u(n, y)` and `k_u(n)`).
  - `proposition_2_4` (Proposition 2.4, GHS monotonicity, continuity on `(0, ∞)`, and exact slit-disc Hölder-`1/2` bound `slitTheta (δ / r) * m u₀ ≤ m (u₀ - δ) ≤ m u₀` for `0 < δ < r < u₀`, eq. (2.8), given `hm_pos` and `ts`).
  - `lemma_3_2` (Lemma 3.2, uniform static one-particle localization lower bound globally and on momentum fibers for strict `√(s_+² + δ₀²) < y`, choosing `L_*`, `ρ`, `c`, taking `η → 0`, and applying `wavepacket_limit`).
  - `lemma_3_3` (Lemma 3.3, asserting existence of cutoff `r`, rank `N ≥ 1`, bounded `X_val`, and `G_mat` such that the 3-term Hilbert–Schmidt remainder of `hs.hsNormSq_K R u` lies in `[0, ε²]` near `u₀` for large `R` — without asserting in the conclusion that `X_val` and `G_mat` are concrete conditional expectations or Gram matrices — while proving interior-tilted `L¹`/`L²` density convergence, denominator-free trace convergence, and bilinear/Gram remainder assembly from `HilbertSchmidtInputs`).
  - `proposition_3_1` (Proposition 3.1, uniform local upper mass gap `σ(M^{(u)}) ∩ (m(u), m(u) + 3 κ) = ∅`, proving the Markov good-set bound on `B_{δ₀}`, variational Courant–Fischer `secondEigenvalue` lower bound, explicit `d`-dimensional Fejér kernel Fourier identification, Stone–Weierstrass convergence using the assumed spectral polynomial pairing estimate, dominated convergence, finite `ε`-net uniform convergence, and rank-1 contradiction from `fiber_gram_data` together with Lemmas 3.2 and 3.3).
  - `lemma_4_1` (Lemma 4.1, uniform real-parameter analytic continuation of `1 / g_u(z)` across `m(u)` via Stieltjes representation in `w = cosh z`, given `hm_pos`, `ts`, and the local spectral-gap hypothesis on `σ_u` proved in Proposition 3.1).
  - `proposition_4_3` (Proposition 4.3, given `qft`, `ig`, and real analyticity of `m` on `(0, ∞)` proved in Theorem 1.1: unbounded growth `m(u) → ∞` and strict monotonicity in Ising families `(A)` and `(D)`, plus monotonicity and the strict-monotonicity-iff-nonconstant dichotomy for all families including `(B)` and `(C)`).

## What is assumed (explicit theorem parameters; zero custom axioms) and what is not in Lean

Lean does not construct the continuum Euclidean QFT measures, the Osterwalder–Schrader Hilbert spaces, or their direct-integral momentum-fiber decompositions from scratch. All inputs are passed explicitly as typed structure parameters defined in `ContinuumAnalyticMass/Defs/Core.lean` (`ContinuumQFTInputs F` and `IsingGrowthInputs F qft.m`), with zero custom Lean axioms. These structures package both cited published/companion results and unformalized steps argued in the paper itself:

- **`ContinuumQFTInputs F`**: positivity `m_pos` (`m(u) > 0` for `u > 0`, cited from companion papers) and evenness `m_even` (`m(-u) = m(u)`, reflecting the `ℤ₂` spin-flip symmetry noted in Theorem 1.1).
- **`LatticeSchwingerInputs F`**: abstract test-function type `TestFun` (Lean does not model `C_c^∞` test functions or unit-ball supports directly) and finite-volume complex-field approximations `M_approx` with analyticity, `Re M_approx > 0` (packaging Lee–Yang / Griffiths–Simon positivity rather than wiring `lemma_2_2_ising_pos` into concrete lattice graphs or formalizing the lattice `φ⁴` Griffiths–Simon step), uniform real-axis bound `M_approx_real_bound`, and cumulant convergence `M_approx_deriv_tendsto` (packaging both cited continuum limits and the real-axis/cumulant steps argued in Lemma 2.2(ii)).
- **`TimeSliceInputs F sw m`**: abstract map `pairTest : ℤ → (Fin d → ℝ) → (Fin 2 → TestFun)` (Lean does not construct `f`, time reflection `Θ`, or separated supports), measurability, GHS monotonicity, single-parameter exponential decay, and the `P = 0` spectral measure `σ_u` with spectral representation `σ_u_repr` and atom positivity `σ_u_atom_pos`.
- **`TowerLocalizationInputs F m`**: abstract Hilbert spaces `H_u`, `FiberH`, localization operators `T_rho`, `T_rho_fiber` (one family `T_rho` serves every compact interval, whereas in the paper the operator uses a cutoff chosen after the interval), multiscale tower bounds `tower_bounds` (packaging the paper's Section 3.2 multiscale tower assembly from companion estimates, with per-scale operator bound `C_T` depending on `L_*`), and `wavepacket_limit` (for strict `√(s_+² + |P₀|²) < y`, packaging the wavepacket step of Lemma 3.2).
- **`HilbertSchmidtInputs F u₀ ρ_ball`** and **`SpectralGapInputs F sw m ts tl`**: abstract probability spaces and densities indexed by cutoff radius `r : ℕ`, packaging the Step 1 tail bound (`hs_tail_bound`, choosing `r` after `δ`), Step 2 finite-reading factoring bound (`finite_reading`, assumed for every `r` and `δ > 0`, whereas the paper proves it for an `r` with tail `≤ δ` and a box `K₀` also depending on `δ`), Step 3 interior-tilted sandwich (`tilt_sandwich`, assumed pointwise on `ρ_loc`, which is stronger than the paper's sandwich after restriction to `K₀`) and uniform exponential moments, Step 5 Bayes `L¹` and Gram bounds, discreteness below `2 m(u)`, a number `m_sharp u₀ > m(u₀)` (uniqueness enters through the rank-one clause of `fiber_gram_data`), and `fiber_gram_data` (which packages the Section 3.4 SVD/Tonelli momentum-fiber decomposition, fiber operator inequality, convergence of Euclidean correlations, `PartTwo` Lemmas 6.1–6.2 Gram equicontinuity, and rank-1 fiber limit at `u₀` for sequences with `s_seq → m(u₀)` and `√((m u₀ + η/4)² + δ₀²) < m u₀ + η/2`, with existential finite rank `N ≥ 1`; because its premise does not bind `X_val` and `G_mat` to the model, `fiber_gram_data` also contains the finite-rank approximation of Lemma 3.3).
- **`PlanarIsingScalingInputs c m`** (Family `(A)`) and **`Ising3DScalingInputs regime m`** (Family `(D)`): package the 2D rescaling identity `scaling_id` and uniform lower bound `unif_lower` (argued in Section 4.3 from Griffiths II and `PartFour`), and the 3D normalization ratio bounds `ratio_bound`, `S_comparable`, and rescaled-unit decay bound `rescaled_mass_lower` (argued in Section 4.3 from `PartEight`, `Ordered`, `Hot`, `Huang`, `DSS`).

A toy non-vacuity witness in `ContinuumAnalyticMass/Proofs/Witness.lean` (`witnessQFT`, `witnessIsingGrowth`) shows that the inputs can hold together for `ModelFamily.planarIsing 0` (`c = 0` only) with `m(u) = |u|^{8/15}`, one-dimensional Hilbert spaces `ℂ`, and `T_rho = id` (where `fiber_gram_data` holds vacuously because a one-dimensional space has no two orthonormal vectors); it does not construct the physical QFT models or witness `c ≠ 0` or families `(B)`, `(C)`, `(D)` or `Ising3DScalingInputs`.

## Guide and claim map

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the file map, proof guide, and verification details, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the theorem-by-theorem mapping.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves the exact statement in `RegistryChallenge` (running Lean's kernel and `nanoda`):

```bash
lake comparator --config comparator.json
```

Expected final line:

```text
Your solution is okay!
```

To inspect axioms directly for Theorem 1.1, all 10 numbered supporting statements, and the toy non-vacuity witness:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE` and `../NOTICE` (which documents `ContinuumAnalyticMass/External/AnalyticImplicit.lean` adapted under Apache-2.0 from Google DeepMind `PaperLib`).
