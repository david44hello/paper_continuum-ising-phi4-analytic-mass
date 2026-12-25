-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core
public import ContinuumAnalyticMass.Proofs.TwoConstants
public import ContinuumAnalyticMass.Proofs.LeeYang
public import ContinuumAnalyticMass.Proofs.ComplexPairCont
public import ContinuumAnalyticMass.Proofs.SpectralGap
public import ContinuumAnalyticMass.Proofs.ReciprocalStieltjes
public import ContinuumAnalyticMass.Proofs.CrossLemma
public import ContinuumAnalyticMass.Proofs.MainTheorem

@[expose] public section

/-!
# Numbered Statements of the Paper (Version 1)

Exposes **Theorem 1.1 (`thm:main`)** and **all 10 numbered supporting statements** of:
*The Lightest Particle Mass Varies Real-Analytically in Nonzero-Field Continuum 2D/3D Ising and
2D/Above-Critical 3D φ⁴, Growing Strictly in Ising* (version 1):

- `theorem_1_1` — Theorem 1.1 (`thm:main`)
- `lemma_2_1_domain`, `lemma_2_1_slit` — Lemma 2.1 (`cmp:two`, eqs. `cmp:twobd`, `cmp:slit`)
- `lemma_2_2_ising_pos`, `lemma_2_2_complex_schwinger` — Lemma 2.2 (`cmp:ly`)
- `proposition_2_3` — Proposition 2.3 (`cmp:kn`)
- `proposition_2_4` — Proposition 2.4 (`cmp:cont`, eq. `cmp:holder`)
- `proposition_3_1` — Proposition 3.1 (`gap:main`, eq. `gap:eq`)
- `lemma_3_2` — Lemma 3.2 (`gap:loc`, eqs. `gap:Tlb`, `gap:Tfiber`)
- `lemma_3_3` — Lemma 3.3 (`gap:hs`, eqs. `gap:lp`, `gap:tr`, `gap:hsbd`)
- `lemma_4_1` — Lemma 4.1 (`ana:recip`)
- `lemma_4_2` — Lemma 4.2 (`ana:cross`)
- `proposition_4_3` — Proposition 4.3 (`ana:mono`)
-/

namespace ContinuumAnalyticMass.Paper

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

/-- **Theorem 1.1 (`thm:main`):**
For every relativistic continuum QFT family `F` among:
- (A) planar 2D Ising scaling limits (`ModelFamily.planarIsing c`),
- (B) 2D `φ⁴` (`ModelFamily.phi4Two`),
- (C) above-critical 3D `φ⁴` (`ModelFamily.phi4Three`),
- (D) 3D Ising scaling limits (`ModelFamily.ising3D regime`),
given its published external inputs (`qft : ContinuumQFTInputs F`, `ig : IsingGrowthInputs F qft.m`),
the lightest particle mass `m = qft.m` is real-analytic and nondecreasing on `(0, ∞)`, even
(`m(-u) = m(u)`), and real-analytic and nonincreasing on `(-∞, 0)`. Moreover, in the Ising
families (A) and (D) (`F.isIsing = true`), `m(u) → ∞` as `|u| → ∞`, and `m` is strictly
increasing on `(0, ∞)` and strictly decreasing on `(-∞, 0)`. -/
theorem theorem_1_1 {F : ModelFamily}
    (qft : ContinuumQFTInputs F) (ig : IsingGrowthInputs F qft.m) :
    AnalyticOnNhd ℝ qft.m (Set.Ioi 0) ∧
    MonotoneOn qft.m (Set.Ioi 0) ∧
    (∀ u : ℝ, qft.m (-u) = qft.m u) ∧
    AnalyticOnNhd ℝ qft.m (Set.Iio 0) ∧
    AntitoneOn qft.m (Set.Iio 0) ∧
    (F.isIsing = true →
      Tendsto qft.m atTop atTop ∧
      StrictMonoOn qft.m (Set.Ioi 0) ∧
      Tendsto qft.m atBot atTop ∧
      StrictAntiOn qft.m (Set.Iio 0)) :=
  thm_1_1_real_analytic_and_strict_mono qft ig

/-- **Lemma 2.1 (`cmp:two`, eq. `cmp:twobd`, unconditional):**
General-domain two-constants lemma for bounded analytic functions on a connected open set
`Ω ⊆ ℂ` containing a real interval `[a, b]`. -/
theorem lemma_2_1_domain {Ω K : Set ℂ} {a b : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hab : a < b)
    (hI_sub : ∀ x ∈ Set.Icc a b, (x : ℂ) ∈ Ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ ω_K : ℝ, ω_K ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ {M ε : ℝ} {f : ℂ → ℂ},
        0 < ε → ε ≤ M →
        DifferentiableOn ℂ f Ω →
        (∀ u ∈ Ω, ‖f u‖ ≤ M) →
        (∀ x ∈ Set.Icc a b, ‖f (x : ℂ)‖ ≤ ε) →
        ∀ u ∈ K, ‖f u‖ ≤ M ^ (1 - ω_K) * ε ^ ω_K :=
  ContinuumAnalyticMass.lemma_2_1_domain hΩ_open hΩ_conn hab hI_sub hK_comp hK_sub

/-- **Lemma 2.1 (`cmp:two`, eq. `cmp:slit`, unconditional):**
Exact slit-disc two-constants lemma with explicit harmonic-measure exponent
`slitTheta (δ / r) = 1 - (4 / π) * arctan √(δ / r)`. -/
theorem lemma_2_1_slit {u₀ r δ M ε : ℝ}
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hε : 0 < ε) (hεM : ε ≤ M)
    {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (u₀ : ℂ) r))
    (hf_bd : ∀ z ∈ Metric.ball (u₀ : ℂ) r, ‖f z‖ ≤ M)
    (hf_real : ∀ t : ℝ, u₀ ≤ t → t < u₀ + r → ‖f (t : ℂ)‖ ≤ ε) :
    ‖f ((u₀ - δ : ℝ) : ℂ)‖ ≤ M ^ (1 - slitTheta (δ / r)) * ε ^ (slitTheta (δ / r)) :=
  ContinuumAnalyticMass.lemma_2_1_slit hr hδ0 hδr hε hεM hf_diff hf_bd hf_real

/-- **Lemma 2.2(i) (`cmp:ly`, unconditional):**
Lee–Yang positivity for finite ferromagnetic Ising graphs: on any finite simple graph `G` with
`J ≥ 0` and complex site fields `Re h_v > 0`, the partition function `isingComplexZ G J h` is
nonzero and every site magnetization `isingComplexSpinMean G J h v` has strictly positive real
part. -/
theorem lemma_2_2_ising_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : Sym2 V → ℝ) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e)
    (h : V → ℂ) (hh : ∀ v : V, 0 < (h v).re) :
    isingComplexZ G β h ≠ 0 ∧ ∀ x : V, 0 < (isingComplexSpinMean G β h x).re :=
  ContinuumAnalyticMass.lemma_2_2_ising_pos G β hβ h hh

/-- **Lemma 2.2(ii) (`cmp:ly`):**
Uniform complex analytic continuation and bounds on `ℍ_+` for all connected `n`-point Schwinger
functions `S_conn` (`n ≥ 1`), with Cauchy-type growth `C_n(K)` on every compact `K ⊆ ℍ_+`. -/
theorem lemma_2_2_complex_schwinger {F : ModelFamily} (sw : LatticeSchwingerInputs F)
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ b : Fin n → sw.TestFun,
      ∃ S_ext : ℂ → ℂ,
        DifferentiableOn ℂ S_ext rightHalfPlane ∧
        (∀ u : ℝ, 0 < u → S_ext (u : ℂ) = (sw.S_conn n hn b u : ℂ)) ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
          ∃ C : ℝ, 0 < C ∧ ∀ u ∈ K, ‖S_ext u‖ ≤ C) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
      ∃ C : ℝ, 0 < C ∧ ∀ (b : Fin n → sw.TestFun) (S_ext : ℂ → ℂ),
        DifferentiableOn ℂ S_ext rightHalfPlane →
        (∀ u : ℝ, 0 < u → S_ext (u : ℂ) = (sw.S_conn n hn b u : ℂ)) →
        ∀ u ∈ K, ‖S_ext u‖ ≤ C) :=
  ContinuumAnalyticMass.lemma_2_2_complex_schwinger sw n hn

/-- **Proposition 2.3 (`cmp:kn`):**
Complex analytic continuation and uniform exponential decay of `G_u(n, y)` and the integrated
time-slice correlation `k_u(n)` on `ℍ_+`. -/
theorem proposition_2_3 {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (ts : TimeSliceInputs F sw m) :
    ∃ (G_ext : ℤ → (Fin F.spatialDim → ℝ) → ℂ → ℂ) (k_ext : ℤ → ℂ → ℂ),
      (∀ (n : ℤ) (y : Fin F.spatialDim → ℝ),
        DifferentiableOn ℂ (G_ext n y) rightHalfPlane ∧
        ∀ u : ℝ, 0 < u → G_ext n y (u : ℂ) = (pairCorr ts u n y : ℂ)) ∧
      (∀ (n : ℤ),
        DifferentiableOn ℂ (k_ext n) rightHalfPlane ∧
        ∀ u : ℝ, 0 < u → k_ext n (u : ℂ) = (timeSliceCorr ts u n : ℂ)) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane →
        ∃ C_K C'_K ν_K : ℝ, 0 < C_K ∧ 0 < C'_K ∧ 0 < ν_K ∧
          (∀ u ∈ K, ∀ (n : ℤ) (y : Fin F.spatialDim → ℝ),
            ‖G_ext n y u‖ ≤ C_K * Real.exp (-ν_K * ((|n| : ℝ) + ∑ i : Fin F.spatialDim, |y i|))) ∧
          (∀ u ∈ K, ∀ (n : ℤ),
            ‖k_ext n u‖ ≤ C'_K * Real.exp (-ν_K * (|n| : ℝ)))) :=
  prop_2_3_complex_pair_and_kn ts

/-- **Proposition 2.4 (`cmp:cont`, eq. `cmp:holder`):**
Monotonicity of `m(u)`, continuity on `(0, ∞)`, and the exact slit-disc Hölder-`1/2` bound
`slitTheta (δ / r) * m u₀ ≤ m (u₀ - δ) ≤ m u₀` (eq. `cmp:holder`). -/
theorem proposition_2_4 {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (hm_pos : ∀ u : ℝ, 0 < u → 0 < m u)
    (ts : TimeSliceInputs F sw m) :
    MonotoneOn m (Set.Ioi 0) ∧
    ContinuousOn m (Set.Ioi 0) ∧
    (∀ u₀ r δ : ℝ, 0 < u₀ → 0 < r → r < u₀ → 0 < δ → δ < r →
      slitTheta (δ / r) * m u₀ ≤ m (u₀ - δ) ∧ m (u₀ - δ) ≤ m u₀) :=
  prop_2_4_mass_continuity hm_pos ts

/-- **Proposition 3.1 (`gap:main`, eq. `gap:eq`):**
Uniform local upper mass gap `σ(M^{(u)}) ∩ (m(u), m(u) + 3 κ) = ∅` on `[u₀ - δ₁, u₀ + δ₁]`
around every `u₀ > 0`. -/
theorem proposition_3_1 {F : ModelFamily} (qft : ContinuumQFTInputs F)
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∃ δ₁ κ : ℝ, 0 < δ₁ ∧ δ₁ < u₀ ∧ 0 < κ ∧
      ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
        Disjoint (qft.spectral.massSpectrum u) (Set.Ioo (qft.m u) (qft.m u + 3 * κ)) :=
  prop_3_1_uniform_upper_gap qft hu₀

/-- **Lemma 3.2 (`gap:loc`, eqs. `gap:Tlb` & `gap:Tfiber`):**
Uniform static one-particle localization lower bound below `2 m(u_-)`, both globally on
`H^{(u)} ≤ y` and on momentum fibers `M^{(u)} ≤ s_+` with `√(s_+² + |P|²) ≤ y`. -/
theorem lemma_3_2 {F : ModelFamily} {m : ℝ → ℝ}
    (tl : TowerLocalizationInputs F m)
    {u_min u_max y y' : ℝ}
    (hu_min : 0 < u_min) (hu_le : u_min ≤ u_max)
    (hy_gt : m u_min < y) (hyy' : y < y') (hy'_lt : y' < 2 * m u_min) :
    ∃ ρ c : ℝ, 1 ≤ ρ ∧ 0 < c ∧
      (∀ u ∈ Set.Icc u_min u_max,
        ∀ v : tl.H_u u, ‖v‖ = 1 → v ∈ tl.inEnergySubspace u y →
          c ≤ (@inner ℂ _ _ v (tl.T_rho u ρ v)).re) ∧
      (∀ s_plus δ₀ : ℝ, 0 < s_plus → 0 < δ₀ →
        Real.sqrt (s_plus ^ 2 + δ₀ ^ 2) < y →
        ∀ u ∈ Set.Icc u_min u_max,
        ∀ P : Fin F.spatialDim → ℝ, (∑ i : Fin F.spatialDim, (P i) ^ 2) ≤ δ₀ ^ 2 →
        ∀ ψ : tl.FiberH u, ‖ψ‖ = 1 → ψ ∈ tl.inMassSubspace u s_plus →
          c ≤ (@inner ℂ _ _ ψ (tl.T_rho_fiber u ρ P ψ)).re) :=
  lemma_3_2_static_localization tl hu_min hu_le hy_gt hyy' hy'_lt

/-- **Lemma 3.3 (`gap:hs`, eqs. `gap:lp`, `gap:tr`, `gap:hsbd`):**
Uniform Hilbert–Schmidt finite-rank approximation near `u₀`: for every `ε > 0`, there exist
a cutoff radius `r`, finite rank `N ≥ 1`, bounded observables `X_val`, Gram matrices `G_mat`,
`δ_u > 0`, and `R_u` such that the exact 3-term Hilbert–Schmidt remainder of `hs.hsNormSq_K R u`
lies in `[0, ε^2]` for all `u ∈ [u₀ - δ_u, u₀ + δ_u]` and `R ≥ R_u`. -/
theorem lemma_3_3 {F : ModelFamily} {u₀ ρ_ball : ℝ} (hu₀ : 0 < u₀)
    (hs : HilbertSchmidtInputs F u₀ ρ_ball) (ε : ℝ) (hε : 0 < ε) :
    ∃ (r N : ℕ) (M_bd : ℝ)
      (X_val : (R : ℕ) → ℝ → Fin N → hs.Ω R → ℝ)
      (G_mat : (R : ℕ) → ℝ → Fin N → Fin N → ℝ)
      (δ_u : ℝ) (R_u : ℕ),
      1 ≤ N ∧ 0 < M_bd ∧ 0 < δ_u ∧
      (∀ R u a ω, |X_val R u a ω| ≤ M_bd) ∧
      ∀ u ∈ Set.Icc (u₀ - δ_u) (u₀ + δ_u), ∀ R : ℕ, R_u ≤ R →
        let rem := hs.hsNormSq_K R u
          - 2 * ∑ a : Fin N, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R))
          + ∑ a : Fin N, ∑ b : Fin N,
              G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R))
        0 ≤ rem ∧ rem ≤ ε ^ 2 :=
  lemma_3_3_hilbert_schmidt hu₀ hs ε hε

/-- **Lemma 4.1 (`ana:recip`):**
Uniform real-parameter analytic continuation of `1 / g_u(z)` across `m(u)` to a common connected
open domain `D ⊇ [0, m(u₀)]`, with `F_u(m(u)) = 0` and `F_u'(m(u)) = -1 / Z_f(u) ≠ 0`. -/
theorem lemma_4_1 {F : ModelFamily} {sw : LatticeSchwingerInputs F} {m : ℝ → ℝ}
    (hm_pos : ∀ u : ℝ, 0 < u → 0 < m u)
    (ts : TimeSliceInputs F sw m)
    {u₀ δ₁_in κ : ℝ} (hu₀ : 0 < u₀) (hδ₁_in : 0 < δ₁_in) (hδ₁_in_lt : δ₁_in < u₀) (hκ : 0 < κ)
    (hgap_in : ∀ u ∈ Set.Icc (u₀ - δ₁_in) (u₀ + δ₁_in),
      ts.σ_u u (Set.Ioo (m u) (m u + 3 * κ)) = 0) :
    ∃ (δ₁ : ℝ) (D : Set ℂ) (M₁ : ℝ) (F_u : ℝ → ℂ → ℂ),
      0 < δ₁ ∧ δ₁ ≤ δ₁_in ∧
      IsOpen D ∧ IsConnected D ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (m u₀), (t : ℂ) ∈ D) ∧
      0 < M₁ ∧
      ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
        DifferentiableOn ℂ (F_u u) D ∧
        (∀ z ∈ D, ‖F_u u z‖ ≤ M₁) ∧
        (∀ z ∈ D, |z.re| < m u →
          F_u u z = (stieltjesSeries (fun n => (timeSliceCorr ts u n : ℂ)) z)⁻¹) ∧
        (m u : ℂ) ∈ D ∧
        F_u u (m u : ℂ) = 0 ∧
        deriv (F_u u) (m u : ℂ) = -((ts.σ_u u {m u}).toReal : ℂ)⁻¹ :=
  lemma_4_1_reciprocal_stieltjes hm_pos ts hu₀ hδ₁_in hδ₁_in_lt hκ hgap_in

/-- **Lemma 4.2 (`ana:cross`, unconditional):**
Elementary cross lemma in `ℂ × ℂ`: joint analytic continuation across a real cross
`(U × D₀) ∪ (I × D)` to a neighborhood `U_K × D_K` of any compact `K ⊆ D`. -/
theorem lemma_4_2 {u₀ r_u M : ℝ} {D₀ D K : Set ℂ}
    (hr_u : 0 < r_u) (hM : 0 ≤ M)
    (hD₀_open : IsOpen D₀) (hD₀_ne : D₀.Nonempty)
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hD₀_sub : D₀ ⊆ D)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ D)
    (F : ℂ → ℂ → ℂ)
    (hF_joint : DifferentiableOn ℂ (Function.uncurry F) (Metric.ball (u₀ : ℂ) r_u ×ˢ D₀))
    (hF_bdd_joint : ∀ u ∈ Metric.ball (u₀ : ℂ) r_u, ∀ z ∈ D₀, ‖F u z‖ ≤ M)
    (hF_real_holo : ∀ x : ℝ, |x - u₀| < r_u → DifferentiableOn ℂ (F (x : ℂ)) D)
    (hF_real_bdd : ∀ x : ℝ, |x - u₀| < r_u → ∀ z ∈ D, ‖F (x : ℂ) z‖ ≤ M) :
    ∃ (r_K : ℝ) (D_K : Set ℂ) (F_ext : ℂ → ℂ → ℂ),
      0 < r_K ∧ r_K ≤ r_u ∧
      IsOpen D_K ∧ K ⊆ D_K ∧ D_K ⊆ D ∧
      DifferentiableOn ℂ (Function.uncurry F_ext) (Metric.ball (u₀ : ℂ) r_K ×ˢ D_K) ∧
      (∀ u ∈ Metric.ball (u₀ : ℂ) r_K, ∀ z ∈ D₀ ∩ D_K, F_ext u z = F u z) ∧
      (∀ x : ℝ, |x - u₀| < r_K → ∀ z ∈ D_K, F_ext (x : ℂ) z = F (x : ℂ) z) :=
  lemma_4_2_cross hr_u hM hD₀_open hD₀_ne hD_open hD_conn hD₀_sub hK_comp hK_sub F
    hF_joint hF_bdd_joint hF_real_holo hF_real_bdd

/-- **Proposition 4.3 (`ana:mono`):**
Unbounded growth `m(u) → ∞` as `|u| → ∞` and strict monotonicity on `(0, ∞)` (strict
antitonicity on `(-∞, 0)`) in the Ising families (A) and (D), and monotonicity plus the
strict-monotonicity dichotomy (`StrictMonoOn m (Ioi 0) ↔ ¬ constant`) in all families
(including (B) and (C)), given real analyticity on `(0, ∞)`. -/
theorem proposition_4_3 {F : ModelFamily}
    (qft : ContinuumQFTInputs F) (ig : IsingGrowthInputs F qft.m)
    (hana : AnalyticOnNhd ℝ qft.m (Set.Ioi 0)) :
    (F.isIsing = true →
      Tendsto qft.m atTop atTop ∧
      StrictMonoOn qft.m (Set.Ioi 0) ∧
      Tendsto qft.m atBot atTop ∧
      StrictAntiOn qft.m (Set.Iio 0)) ∧
    (MonotoneOn qft.m (Set.Ioi 0) ∧
      (StrictMonoOn qft.m (Set.Ioi 0) ↔ ¬ ∃ c : ℝ, ∀ u ∈ Set.Ioi (0 : ℝ), qft.m u = c)) :=
  prop_4_3_growth_and_strict_mono qft ig hana

end ContinuumAnalyticMass.Paper
