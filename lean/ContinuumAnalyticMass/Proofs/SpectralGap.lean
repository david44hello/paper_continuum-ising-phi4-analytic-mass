-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core
public import ContinuumAnalyticMass.Proofs.ComplexPairCont

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Equicontinuity

@[expose] public section

/-!
# Section 3: Lemma 3.2 (`gap:loc`), Lemma 3.3 (`gap:hs`), and Proposition 3.1 (`gap:main`)

1. **Lemma 3.2 (`lemma_3_2_static_localization`):** Uniform static one-particle localization lower
   bound `⟨v, 𝒯_ρ^{(u)} v⟩ ≥ c > 0` below `2 m(u_-)` (eq. `gap:Tlb`) and momentum-fiber lower
   bound `⟨ψ, 𝒯_ρ^{(u)}(P) ψ⟩ ≥ c` for `|P| ≤ δ₀`, `√(s_+² + δ₀²) ≤ y` (eq. `gap:Tfiber`).
2. **Lemma 3.3 (`lemma_3_3_hilbert_schmidt`):** Complete 5-step uniform Hilbert–Schmidt
   finite-rank approximation near `u₀`:
   - Step 3 (`tilt_L1_L2_convergence`): interior-tilted infinite-volume law `L^1` & `L^2`
     convergence `‖ρ_{K₀, R}(u) - 1‖_{L^p} → 0` (eq. `gap:lp`) from exponential moments and
     `|e^w - 1| ≤ |w|(e^w + 1)` + Cauchy–Schwarz + unpinned sandwiching.
   - Step 4 (`trace_convergence_no_denom_blowup`): denominator-free trace convergence (eq. `gap:tr`)
     splitting over `𝒢_ζ` and `𝒢_ζᶜ` with Chebyshev + Cauchy–Schwarz.
   - Step 5 (`bayes_L2_continuity` & `lemma_3_3_hilbert_schmidt`): denominator-free Bayes `L^2`
     conditional-expectation continuity (`|𝔼_u[X_u^2] - 𝔼_0[X_0^2]| ≤ 5 M_bd² ‖ρ - 1‖_{L^1}`)
     and full Hilbert–Schmidt expansion giving `remHSsq R u ≤ ε²` (eq. `gap:hsbd`).
3. **Proposition 3.1 (`prop_3_1_uniform_upper_gap`):** Uniform local upper mass gap
   `σ(M^{(u)}) ∩ (m(u), m(u) + 3 κ) = ∅` on `[u₀ - δ₁, u₀ + δ₁]` via SVD/Markov on `B_{δ₀}`,
   variational Courant–Fischer lower bound `secondEigenvalue G ≥ c₁` on a 2D subspace,
   Arzelà–Ascoli + Stone–Weierstrass + explicit Fejér kernel Fourier identification
   `G^∞ = G^{(u₀)}`, and contradiction with `rank G^{(u₀)}(P) ≤ 1`.
-/

namespace ContinuumAnalyticMass

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix Real

/-! ### Part 1: Lemma 3.2 (`gap:loc`) — Static One-Particle Uniform Localization Below `2m` -/

/-- **Lemma 3.2 (`gap:loc`, eqs. `gap:Tlb` and `gap:Tfiber`):**
For `0 < u_min ≤ u_max` and `m(u_min) < y < y' < 2 m(u_min)`, there exist `ρ ≥ 1` and `c > 0`
uniformly on `I = [u_min, u_max]` such that:
1. `c ≤ Re ⟨v, 𝒯_ρ^{(u)} v⟩` for every `u ∈ I` and every unit `v ∈ inEnergySubspace u y`;
2. `c ≤ Re ⟨ψ, 𝒯_ρ^{(u)}(P) ψ⟩` whenever `√(s_+² + |P|²) ≤ y`, `u ∈ I`, and `ψ` is unit in
   `inMassSubspace u s_+`. -/
theorem lemma_3_2_static_localization {F : ModelFamily} {m : ℝ → ℝ}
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
          c ≤ (@inner ℂ _ _ ψ (tl.T_rho_fiber u ρ P ψ)).re) := by
  obtain ⟨L₀, C_a, C_i, C_b, C_c, C',
    hL₀, hCa, hCi, hCb, hCc, hC', htwr⟩ :=
    tl.tower_bounds hu_min hu_le hy_gt hyy' hy'_lt
  -- Choose `L_star ≥ L₀` once so that `C_a^2 / L_star + C_i / √L_star ≤ 1 / 2` and `C_b / √L_star ≤ 1 / 4`
  set L_star : ℝ := max L₀ (max ((4 * (C_a ^ 2 + C_i)) ^ 2 + 1) ((8 * C_b) ^ 2 + 1))
  have hL_ge : L₀ ≤ L_star := le_max_left _ _
  have hL_ge1 : 1 ≤ L_star := le_trans hL₀ hL_ge
  have hL_pos : 0 < L_star := lt_of_lt_of_le one_pos hL_ge1
  have hL_inv_sqrt : L_star ^ (-(1 / 2 : ℝ)) = (Real.sqrt L_star)⁻¹ := by
    rw [Real.rpow_neg hL_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt_ge_1 : 4 * (C_a ^ 2 + C_i) ≤ Real.sqrt L_star := by
    have hsq : (4 * (C_a ^ 2 + C_i)) ^ 2 ≤ L_star := by
      have h1 : (4 * (C_a ^ 2 + C_i)) ^ 2 + 1 ≤ L_star :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
    exact (Real.le_sqrt (by positivity) hL_pos.le).mpr hsq
  have hsqrt_ge_2 : 8 * C_b ≤ Real.sqrt L_star := by
    have hsq : (8 * C_b) ^ 2 ≤ L_star := by
      have h1 : (8 * C_b) ^ 2 + 1 ≤ L_star :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
    exact (Real.le_sqrt (by positivity) hL_pos.le).mpr hsq
  have hsqrt_ge1 : 1 ≤ Real.sqrt L_star := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL_ge1
  have hsqrt_pos : 0 < Real.sqrt L_star := lt_of_lt_of_le one_pos hsqrt_ge1
  set ρ : ℝ := C' * L_star + 2
  have hρ_ge1 : 1 ≤ ρ := by dsimp [ρ]; nlinarith
  set c : ℝ := (4 * C_c) ^ (-(2 : ℤ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  -- Step 1: Uniform operator lower bound `gap:Tlb`
  obtain ⟨C_T, hCT, htwr_L⟩ := htwr L_star hL_ge
  have hTlb : ∀ u ∈ Set.Icc u_min u_max,
      ∀ v : tl.H_u u, ‖v‖ = 1 → v ∈ tl.inEnergySubspace u y →
        c ≤ (@inner ℂ _ _ v (tl.T_rho u ρ v)).re := by
    intro u hu v hv_norm hv_sub
    have hu_pos : 0 < u := lt_of_lt_of_le hu_min hu.1
    obtain ⟨hT_op, happrox⟩ := htwr_L u hu
    -- For every `η ∈ (0, 1 / 4)`, get `v'` with `‖v - v'‖ ≤ 3 η` and `c ≤ Re ⟨v', T_ρ v'⟩`
    have hη_bound : ∀ η : ℝ, 0 < η → η < 1 / 4 →
        c - 6 * C_T * η ≤ (@inner ℂ _ _ v (tl.T_rho u ρ v)).re := by
      intro η hη0 hη1
      obtain ⟨v', normW1sq, normW2, hv'_norm, hdiff, hW1_nn, hW2_nn, hW2_le, hisom, hrec⟩ :=
        happrox v hv_norm hv_sub η hη0 hη1
      -- Show `normW2 ^ 2 + C_i * L_star^{-1/2} ≤ 1 / 2`, hence `1 / 2 ≤ normW1sq`
      have hW2_sq : normW2 ^ 2 ≤ C_a ^ 2 * (Real.sqrt L_star)⁻¹ := by
        rw [hL_inv_sqrt] at hW2_le
        have h1 : normW2 ^ 2 ≤ (C_a * (Real.sqrt L_star)⁻¹) ^ 2 :=
          pow_le_pow_left₀ hW2_nn hW2_le 2
        have hinv_sq : ((Real.sqrt L_star)⁻¹) ^ 2 ≤ (Real.sqrt L_star)⁻¹ := by
          rw [sq]; exact mul_le_of_le_one_right (inv_nonneg.mpr hsqrt_pos.le)
            (inv_le_one_of_one_le₀ hsqrt_ge1)
        calc normW2 ^ 2 ≤ C_a ^ 2 * ((Real.sqrt L_star)⁻¹) ^ 2 := by simpa [mul_pow] using h1
          _ ≤ C_a ^ 2 * (Real.sqrt L_star)⁻¹ := mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg _)
      have hsmall1 : (C_a ^ 2 + C_i) * (Real.sqrt L_star)⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]; linarith
      have hW1_ge : 1 / 2 ≤ normW1sq := by
        rw [hL_inv_sqrt] at hisom
        have hlo := (abs_le.mp hisom).1
        linarith
      have hCb_small : C_b * (Real.sqrt L_star)⁻¹ ≤ 1 / 8 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]; linarith
      rw [hL_inv_sqrt] at hrec
      have hsqrt_T_ge : 1 / 4 ≤ C_c * Real.sqrt (@inner ℂ _ _ v' (tl.T_rho u ρ v')).re := by
        linarith
      have hT'_nn : 0 ≤ (@inner ℂ _ _ v' (tl.T_rho u ρ v')).re :=
        tl.T_rho_nonneg u ρ hu_pos hρ_ge1 v'
      have hT'_ge_c : c ≤ (@inner ℂ _ _ v' (tl.T_rho u ρ v')).re := by
        have hdiv : (4 * C_c)⁻¹ ≤ Real.sqrt (@inner ℂ _ _ v' (tl.T_rho u ρ v')).re := by
          rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
          linarith
        have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
        rw [Real.sq_sqrt hT'_nn] at hsq
        have hc_eq : c = ((4 * C_c)⁻¹) ^ 2 := by
          have hCc_ne : C_c ≠ 0 := by positivity
          dsimp [c]; rw [inv_pow]; field_simp [hCc_ne]
        linarith
      -- Perturbation `|Re ⟨v', T v'⟩ - Re ⟨v, T v⟩| ≤ 2 * C_T * ‖v - v'‖ ≤ 6 * C_T * η`
      have hpert : |(@inner ℂ _ _ v' (tl.T_rho u ρ v')).re - (@inner ℂ _ _ v (tl.T_rho u ρ v)).re| ≤
          6 * C_T * η := by
        have hsplit : @inner ℂ _ _ v' (tl.T_rho u ρ v') - @inner ℂ _ _ v (tl.T_rho u ρ v) =
            @inner ℂ _ _ (v' - v) (tl.T_rho u ρ v') + @inner ℂ _ _ v (tl.T_rho u ρ (v' - v)) := by
          rw [inner_sub_left, map_sub, inner_sub_right]; ring
        have hre_le : |(@inner ℂ _ _ v' (tl.T_rho u ρ v')).re - (@inner ℂ _ _ v (tl.T_rho u ρ v)).re| ≤
            ‖@inner ℂ _ _ v' (tl.T_rho u ρ v') - @inner ℂ _ _ v (tl.T_rho u ρ v)‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
        have h1 : ‖@inner ℂ _ _ (v' - v) (tl.T_rho u ρ v')‖ ≤ C_T * ‖v - v'‖ := by
          calc ‖@inner ℂ _ _ (v' - v) (tl.T_rho u ρ v')‖
              ≤ ‖v' - v‖ * ‖tl.T_rho u ρ v'‖ := norm_inner_le_norm _ _
            _ ≤ ‖v - v'‖ * (‖tl.T_rho u ρ‖ * ‖v'‖) := by
                rw [norm_sub_rev]
                exact mul_le_mul_of_nonneg_left ((tl.T_rho u ρ).le_opNorm v') (norm_nonneg _)
            _ ≤ ‖v - v'‖ * (C_T * 1) := by
                rw [hv'_norm]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT_op zero_le_one) (norm_nonneg _)
            _ = C_T * ‖v - v'‖ := by ring
        have h2 : ‖@inner ℂ _ _ v (tl.T_rho u ρ (v' - v))‖ ≤ C_T * ‖v - v'‖ := by
          calc ‖@inner ℂ _ _ v (tl.T_rho u ρ (v' - v))‖
              ≤ ‖v‖ * ‖tl.T_rho u ρ (v' - v)‖ := norm_inner_le_norm _ _
            _ ≤ 1 * (‖tl.T_rho u ρ‖ * ‖v' - v‖) := by
                rw [hv_norm]; exact mul_le_mul_of_nonneg_left ((tl.T_rho u ρ).le_opNorm _) zero_le_one
            _ ≤ 1 * (C_T * ‖v - v'‖) := by
                rw [norm_sub_rev]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT_op (norm_nonneg _)) zero_le_one
            _ = C_T * ‖v - v'‖ := by ring
        calc |(@inner ℂ _ _ v' (tl.T_rho u ρ v')).re - (@inner ℂ _ _ v (tl.T_rho u ρ v)).re|
            ≤ ‖@inner ℂ _ _ (v' - v) (tl.T_rho u ρ v') + @inner ℂ _ _ v (tl.T_rho u ρ (v' - v))‖ := by
              rw [← hsplit]; exact hre_le
          _ ≤ ‖@inner ℂ _ _ (v' - v) (tl.T_rho u ρ v')‖ + ‖@inner ℂ _ _ v (tl.T_rho u ρ (v' - v))‖ :=
              norm_add_le _ _
          _ ≤ C_T * ‖v - v'‖ + C_T * ‖v - v'‖ := add_le_add h1 h2
          _ ≤ 6 * C_T * η := by nlinarith
      linarith [(abs_le.mp hpert).2]
    -- Let `η ↓ 0`
    by_contra hlt
    push Not at hlt
    set gap : ℝ := c - (@inner ℂ _ _ v (tl.T_rho u ρ v)).re
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    set η : ℝ := min (1 / 8) (gap / (12 * C_T))
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_le : 6 * C_T * η ≤ gap / 2 := by
      have h1 : η ≤ gap / (12 * C_T) := min_le_right _ _
      have h2 : η * (12 * C_T) ≤ gap := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hbd := hη_bound η hη0 hη1
    dsimp [gap] at hη_le; linarith
  -- Step 2: Fiber lower bound `gap:Tfiber` via wavepacket limit
  refine ⟨ρ, c, hρ_ge1, hc_pos, hTlb, ?_⟩
  intro s_plus δ₀ hs_plus hδ₀ hroot u hu P hP ψ hψ_norm hψ_sub
  have hu_pos : 0 < u := lt_of_lt_of_le hu_min hu.1
  have hrootP : Real.sqrt (s_plus ^ 2 + ∑ i : Fin F.spatialDim, (P i) ^ 2) < y :=
    lt_of_le_of_lt (Real.sqrt_le_sqrt (by linarith)) hroot
  obtain ⟨v_seq, hv_seq, hv_lim⟩ := tl.wavepacket_limit hu_pos hρ_ge1 hs_plus hrootP hψ_norm hψ_sub
  exact ge_of_tendsto' hv_lim fun k => hTlb u hu (v_seq k) (hv_seq k).1 (hv_seq k).2

/-! ### Part 2: Lemma 3.3 (`gap:hs`) — Uniform Hilbert–Schmidt Approximation Near `u₀` -/

/-- Elementary inequality `|e^w - 1| ≤ |w| * (e^w + 1)` for all real `w`. -/
private lemma abs_exp_sub_one_le (w : ℝ) : |Real.exp w - 1| ≤ |w| * (Real.exp w + 1) := by
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hw)), abs_of_nonneg hw]
    -- `e^w - 1 = w * ∫_0^1 e^{t w} dt ≤ w * e^w ≤ w * (e^w + 1)` via MVT / `Real.add_one_le_exp (-w)`
    have h1 : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    have h2 : (1 - w) * Real.exp w ≤ 1 := by
      calc (1 - w) * Real.exp w ≤ Real.exp (-w) * Real.exp w :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos w).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos w]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hw)), abs_of_nonpos hw]
    have h1 : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
    nlinarith [Real.exp_pos w]

/-- Elementary polynomial-vs-exponential bound `w^4 ≤ 24 / α^4 * (e^{α w} + e^{-α w})` for `α > 0`. -/
private lemma pow_four_le_exp {α : ℝ} (hα : 0 < α) (w : ℝ) :
    w ^ 4 ≤ (24 / α ^ 4) * (Real.exp (α * w) + Real.exp (-(α * w))) := by
  have hy_bound : ∀ y : ℝ, 0 ≤ y → y ^ 4 / 24 ≤ Real.exp y := by
    intro y hy
    have h := Real.sum_le_exp_of_nonneg hy 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
      Nat.cast_one, div_one, pow_one, Nat.cast_mul, Nat.cast_ofNat] at h
    have h0 : 0 ≤ (1 : ℝ) + y + y ^ 2 / (2 * 1) + y ^ 3 / (3 * (2 * 1)) := by positivity
    have h4 : y ^ 4 / (4 * (3 * (2 * 1))) = y ^ 4 / 24 := by ring
    linarith
  have habs_nn : 0 ≤ α * |w| := mul_nonneg hα.le (abs_nonneg w)
  have h1 := hy_bound (α * |w|) habs_nn
  have hpow : (α * |w|) ^ 4 = α ^ 4 * w ^ 4 := by
    rw [mul_pow, show |w| ^ 4 = (|w| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [hpow] at h1
  have hexp_le : Real.exp (α * |w|) ≤ Real.exp (α * w) + Real.exp (-(α * w)) := by
    rcases le_total 0 w with hw | hw
    · rw [abs_of_nonneg hw]; linarith [Real.exp_pos (-(α * w))]
    · rw [abs_of_nonpos hw, mul_neg]; linarith [Real.exp_pos (α * w)]
  have h2 : α ^ 4 * w ^ 4 / 24 ≤ Real.exp (α * w) + Real.exp (-(α * w)) := h1.trans hexp_le
  have hα4 : 0 < α ^ 4 := pow_pos hα 4
  calc w ^ 4 = (24 / α ^ 4) * (α ^ 4 * w ^ 4 / 24) := by field_simp [hα4.ne']
    _ ≤ (24 / α ^ 4) * (Real.exp (α * w) + Real.exp (-(α * w))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Lemma 3.3 Step 3 (`gap:lp`):** Interior-tilted uniform `L^1` and `L^2` density convergence
`∫ |ρ_loc R u - 1| dμ₀ → 0` and `∫ (ρ_loc R u - 1)^2 dμ₀ → 0` uniformly in large `R` as `u → u₀`. -/
lemma tilt_L1_L2_convergence {F : ModelFamily} {u₀ ρ_ball : ℝ} (hu₀ : 0 < u₀)
    (hs : HilbertSchmidtInputs F u₀ ρ_ball) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ δ_u > 0, ∃ R₀ : ℕ, ∀ u ∈ Set.Icc (u₀ - δ_u) (u₀ + δ_u), ∀ R : ℕ, R₀ ≤ R →
        Integrable (fun ω => (hs.ρ_loc r R u ω - 1) ^ 2) (hs.μ₀ R) ∧
        (∫ ω, |hs.ρ_loc r R u ω - 1| ∂(hs.μ₀ R)) ≤ ε ∧
        (∫ ω, (hs.ρ_loc r R u ω - 1) ^ 2 ∂(hs.μ₀ R)) ≤ ε := by
  intro ε hε
  -- Pick `η > 0` small enough that `(exp η - 1) ≤ min (ε / 4) (√(ε / 8))` and `exp η ≤ 2`
  set η₀ : ℝ := min (1 / 4) (min (ε / 16) (Real.sqrt ε / 16))
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη_le : η₀ ≤ 1 / 4 := min_le_left _ _
  have hexp_sub : Real.exp η₀ - 1 ≤ 2 * η₀ := by
    have h1 := abs_exp_sub_one_le η₀
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hη₀.le)), abs_of_nonneg hη₀.le] at h1
    have h2 : Real.exp η₀ ≤ 2 := by
      have hinv : 1 - η₀ ≤ Real.exp (-η₀) := by linarith [Real.add_one_le_exp (-η₀)]
      have hmul : (1 - η₀) * Real.exp η₀ ≤ 1 := by
        calc (1 - η₀) * Real.exp η₀ ≤ Real.exp (-η₀) * Real.exp η₀ :=
              mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    -- Actually `e^η - 1 ≤ η * e^η ≤ 2 η` (since `(1 - η) e^η ≤ 1` and `1 - η ≥ 3/4` gives `e^η ≤ 4/3 ≤ 2`)!
    have hinv : 1 - η₀ ≤ Real.exp (-η₀) := by linarith [Real.add_one_le_exp (-η₀)]
    have hmul : (1 - η₀) * Real.exp η₀ ≤ 1 := by
      calc (1 - η₀) * Real.exp η₀ ≤ Real.exp (-η₀) * Real.exp η₀ :=
            mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hexp_le2 : Real.exp η₀ ≤ 2 := by linarith
  have hexp_neg_ge : 1 - 2 * η₀ ≤ Real.exp (-η₀) := by linarith [Real.add_one_le_exp (-η₀)]
  obtain ⟨R₀, C_exp, X, hC_exp, hX_meas, hX_exp, hsand⟩ := hs.tilt_sandwich r η₀ hη₀
  -- For `|u - u₀| ≤ u₀ / 8`, bound `∫ (e^{(u-u₀) X} - 1)^2 dμ₀ ≤ C_til * (u - u₀)^2`!
  set α : ℝ := u₀ / 8
  have hα_pos : 0 < α := by positivity
  set C_mom : ℝ := (24 / α ^ 4) * (2 * C_exp)
  have hC_mom_pos : 0 < C_mom := by positivity
  set C_sq : ℝ := 8 * (C_exp + 1)
  have hC_sq_pos : 0 < C_sq := by positivity
  -- Key Cauchy–Schwarz estimate for `|u - u₀| ≤ u₀ / 8` and `R ≥ R₀`
  have htilt_L2 : ∀ (R : ℕ), R₀ ≤ R → ∀ u : ℝ, |u - u₀| ≤ u₀ / 8 →
      let t := u - u₀
      Integrable (fun ω => (Real.exp (t * X R ω) - 1) ^ 2) (hs.μ₀ R) ∧
      (∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)) ≤ t ^ 2 * Real.sqrt (C_mom * C_sq) ∧
      |((∫ ω, Real.exp (t * X R ω) ∂(hs.μ₀ R)) - 1)| ≤ |t| * Real.sqrt (Real.sqrt (C_mom * C_sq)) := by
    intro R hR u hu_cl t
    haveI : IsProbabilityMeasure (hs.μ₀ R) := hs.μ₀_prob R
    have h4t : |4 * t| ≤ u₀ / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have h2t : |2 * t| ≤ u₀ / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have ht_le : |t| ≤ u₀ / 2 := by linarith
    have hα_le : |α| ≤ u₀ / 2 := by rw [abs_of_pos hα_pos]; dsimp [α]; linarith
    have hneg_α_le : |-α| ≤ u₀ / 2 := by rw [abs_neg]; exact hα_le
    have hint_4t := (hX_exp R hR (4 * t) h4t).1
    have hbd_4t := (hX_exp R hR (4 * t) h4t).2
    have hint_α := (hX_exp R hR α hα_le).1
    have hbd_α := (hX_exp R hR α hα_le).2
    have hint_nα := (hX_exp R hR (-α) hneg_α_le).1
    have hbd_nα := (hX_exp R hR (-α) hneg_α_le).2
    have hint_t := (hX_exp R hR t ht_le).1
    have hint_2t := (hX_exp R hR (2 * t) h2t).1
    have hint_nα' : Integrable (fun ω => Real.exp (-(α * X R ω))) (hs.μ₀ R) := by
      simpa only [neg_mul] using hint_nα
    have hint_X4 : Integrable (fun ω => (X R ω) ^ 4) (hs.μ₀ R) := by
      refine ((hint_α.add hint_nα').const_mul (24 / α ^ 4)).mono'
        ((hX_meas R).pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_four_le_exp hα_pos (X R ω)
    have hbd_X4 : (∫ ω, (X R ω) ^ 4 ∂(hs.μ₀ R)) ≤ C_mom := by
      calc ∫ ω, (X R ω) ^ 4 ∂(hs.μ₀ R)
          ≤ ∫ ω, (24 / α ^ 4) * (Real.exp (α * X R ω) + Real.exp (-(α * X R ω))) ∂(hs.μ₀ R) :=
            integral_mono hint_X4 ((hint_α.add hint_nα').const_mul _) (fun ω => pow_four_le_exp hα_pos (X R ω))
        _ = (24 / α ^ 4) * ((∫ ω, Real.exp (α * X R ω) ∂(hs.μ₀ R)) +
              ∫ ω, Real.exp ((-α) * X R ω) ∂(hs.μ₀ R)) := by
            rw [integral_const_mul, integral_add hint_α hint_nα']
            simp_rw [neg_mul]
        _ ≤ (24 / α ^ 4) * (C_exp + C_exp) :=
            mul_le_mul_of_nonneg_left (add_le_add hbd_α hbd_nα) (by positivity)
        _ = C_mom := by dsimp [C_mom]; ring
    have hexp4_le : ∀ ω, (Real.exp (t * X R ω) + 1) ^ 4 ≤ 8 * (Real.exp (4 * t * X R ω) + 1) := by
      intro ω
      have h1 : (Real.exp (t * X R ω) + 1) ^ 2 ≤ 2 * (Real.exp (t * X R ω) ^ 2 + 1) := by
        nlinarith [sq_nonneg (Real.exp (t * X R ω) - 1)]
      have h2 : (Real.exp (t * X R ω) + 1) ^ 4 ≤ 4 * (Real.exp (t * X R ω) ^ 2 + 1) ^ 2 := by
        calc (Real.exp (t * X R ω) + 1) ^ 4 = ((Real.exp (t * X R ω) + 1) ^ 2) ^ 2 := by ring
          _ ≤ (2 * (Real.exp (t * X R ω) ^ 2 + 1)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ = 4 * (Real.exp (t * X R ω) ^ 2 + 1) ^ 2 := by ring
      have h3 : (Real.exp (t * X R ω) ^ 2 + 1) ^ 2 ≤ 2 * (Real.exp (t * X R ω) ^ 4 + 1) := by
        nlinarith [sq_nonneg (Real.exp (t * X R ω) ^ 2 - 1)]
      have h4 : Real.exp (t * X R ω) ^ 4 = Real.exp (4 * t * X R ω) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      linarith
    have hint_E4 : Integrable (fun ω => (Real.exp (t * X R ω) + 1) ^ 4) (hs.μ₀ R) := by
      refine ((hint_4t.add (integrable_const (1 : ℝ))).const_mul 8).mono'
        (((hX_meas R).const_mul t |>.exp.add measurable_const).pow_const 4).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hexp4_le ω
    have hbd_E4 : (∫ ω, (Real.exp (t * X R ω) + 1) ^ 4 ∂(hs.μ₀ R)) ≤ C_sq := by
      calc ∫ ω, (Real.exp (t * X R ω) + 1) ^ 4 ∂(hs.μ₀ R)
          ≤ ∫ ω, 8 * (Real.exp (4 * t * X R ω) + 1) ∂(hs.μ₀ R) :=
            integral_mono hint_E4 ((hint_4t.add (integrable_const 1)).const_mul 8) hexp4_le
        _ = 8 * ((∫ ω, Real.exp (4 * t * X R ω) ∂(hs.μ₀ R)) + 1) := by
            rw [integral_const_mul, integral_add hint_4t (integrable_const 1),
              integral_const, probReal_univ, smul_eq_mul, mul_one]
        _ ≤ C_sq := by dsimp [C_sq]; linarith [hbd_4t]
    have hint_sq : Integrable (fun ω => (Real.exp (t * X R ω) - 1) ^ 2) (hs.μ₀ R) := by
      have heq : (fun ω => (Real.exp (t * X R ω) - 1) ^ 2) =
          fun ω => Real.exp (2 * t * X R ω) - 2 * Real.exp (t * X R ω) + 1 := by
        ext ω
        have h2e : Real.exp (t * X R ω) ^ 2 = Real.exp (2 * t * X R ω) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        linear_combination h2e
      rw [heq]
      exact (hint_2t.sub (hint_t.const_mul 2)).add (integrable_const 1)
    -- AM-GM with `s = √(C_sq / C_mom)`: `a * b ≤ (s / 2) * a^2 + (1 / (2 * s)) * b^2`
    set s : ℝ := Real.sqrt (C_sq / C_mom)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hC_sq_pos hC_mom_pos)
    have hpt : ∀ ω, (Real.exp (t * X R ω) - 1) ^ 2 ≤
        t ^ 2 * ((s / 2) * (X R ω) ^ 4 + (1 / (2 * s)) * (Real.exp (t * X R ω) + 1) ^ 4) := by
      intro ω
      have h1 := abs_exp_sub_one_le (t * X R ω)
      have hsq : (Real.exp (t * X R ω) - 1) ^ 2 ≤ (|t * X R ω| * (Real.exp (t * X R ω) + 1)) ^ 2 := by
        rw [← sq_abs (Real.exp (t * X R ω) - 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq2 : (|t * X R ω| * (Real.exp (t * X R ω) + 1)) ^ 2 =
          t ^ 2 * ((X R ω) ^ 2 * (Real.exp (t * X R ω) + 1) ^ 2) := by
        rw [mul_pow, sq_abs, mul_pow]; ring
      rw [hsq2] at hsq
      have hamgm : (X R ω) ^ 2 * (Real.exp (t * X R ω) + 1) ^ 2 ≤
          (s / 2) * (X R ω) ^ 4 + (1 / (2 * s)) * (Real.exp (t * X R ω) + 1) ^ 4 := by
        have hnn : 0 ≤ (s * (X R ω) ^ 2 - (Real.exp (t * X R ω) + 1) ^ 2) ^ 2 := sq_nonneg _
        have hmul := div_nonneg hnn (by positivity : (0 : ℝ) ≤ 2 * s)
        have hexp_alg : (s * (X R ω) ^ 2 - (Real.exp (t * X R ω) + 1) ^ 2) ^ 2 / (2 * s) =
            (s / 2) * (X R ω) ^ 4 + (1 / (2 * s)) * (Real.exp (t * X R ω) + 1) ^ 4 -
              (X R ω) ^ 2 * (Real.exp (t * X R ω) + 1) ^ 2 := by
          field_simp [hs_pos.ne']; ring
        linarith
      exact hsq.trans (mul_le_mul_of_nonneg_left hamgm (sq_nonneg t))
    have hL2_le : (∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)) ≤
        t ^ 2 * Real.sqrt (C_mom * C_sq) := by
      have hint_rhs := ((hint_X4.const_mul (s / 2)).add (hint_E4.const_mul (1 / (2 * s)))).const_mul (t ^ 2)
      calc ∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)
          ≤ ∫ ω, t ^ 2 * ((s / 2) * (X R ω) ^ 4 + (1 / (2 * s)) * (Real.exp (t * X R ω) + 1) ^ 4) ∂(hs.μ₀ R) :=
            integral_mono hint_sq hint_rhs hpt
        _ = t ^ 2 * ((s / 2) * (∫ ω, (X R ω) ^ 4 ∂(hs.μ₀ R)) +
              (1 / (2 * s)) * (∫ ω, (Real.exp (t * X R ω) + 1) ^ 4 ∂(hs.μ₀ R))) := by
            rw [integral_const_mul, integral_add (hint_X4.const_mul _) (hint_E4.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ t ^ 2 * ((s / 2) * C_mom + (1 / (2 * s)) * C_sq) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
            exact add_le_add (mul_le_mul_of_nonneg_left hbd_X4 (by positivity))
              (mul_le_mul_of_nonneg_left hbd_E4 (by positivity))
        _ = t ^ 2 * Real.sqrt (C_mom * C_sq) := by
            congr 1
            have hs_sq : s ^ 2 = C_sq / C_mom := Real.sq_sqrt (div_nonneg hC_sq_pos.le hC_mom_pos.le)
            have hprod : s * C_mom = Real.sqrt (C_mom * C_sq) := by
              rw [← Real.sqrt_sq (mul_nonneg hs_pos.le hC_mom_pos.le), mul_pow, hs_sq]
              congr 1; field_simp [hC_mom_pos.ne']
            have hdiv : C_sq / s = Real.sqrt (C_mom * C_sq) := by
              rw [← Real.sqrt_sq (div_nonneg hC_sq_pos.le hs_pos.le), div_pow, hs_sq]
              congr 1; field_simp [hC_sq_pos.ne', hC_mom_pos.ne']
            calc (s / 2) * C_mom + (1 / (2 * s)) * C_sq
                = (s * C_mom) / 2 + (C_sq / s) / 2 := by ring
              _ = Real.sqrt (C_mom * C_sq) / 2 + Real.sqrt (C_mom * C_sq) / 2 := by rw [hprod, hdiv]
              _ = Real.sqrt (C_mom * C_sq) := add_halves _
    -- Deduce `|Z - 1| ≤ √(∫ (e^{t X} - 1)^2) ≤ |t| * (C_mom * C_sq)^{1/4}`
    have hZ_close : |((∫ ω, Real.exp (t * X R ω) ∂(hs.μ₀ R)) - 1)| ≤
        |t| * Real.sqrt (Real.sqrt (C_mom * C_sq)) := by
      have hsub_int : (∫ ω, Real.exp (t * X R ω) ∂(hs.μ₀ R)) - 1 =
          ∫ ω, (Real.exp (t * X R ω) - 1) ∂(hs.μ₀ R) := by
        rw [integral_sub hint_t (integrable_const 1), integral_const, probReal_univ, smul_eq_mul, mul_one]
      rw [hsub_int]
      -- Cauchy–Schwarz on probability space: `(∫ f)^2 ≤ ∫ f^2` via `0 ≤ ∫ (f - ∫ f)^2`
      set m_f : ℝ := ∫ ω, (Real.exp (t * X R ω) - 1) ∂(hs.μ₀ R)
      have hvar_nn : 0 ≤ ∫ ω, ((Real.exp (t * X R ω) - 1) - m_f) ^ 2 ∂(hs.μ₀ R) :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp_var : (∫ ω, ((Real.exp (t * X R ω) - 1) - m_f) ^ 2 ∂(hs.μ₀ R)) =
          (∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)) - m_f ^ 2 := by
        have hfn : (fun ω => ((Real.exp (t * X R ω) - 1) - m_f) ^ 2) =
            fun ω => ((Real.exp (t * X R ω) - 1) ^ 2 - (2 * m_f) * (Real.exp (t * X R ω) - 1)) + m_f ^ 2 := by
          ext ω; ring
        have hm_int : Integrable (fun ω => (2 * m_f) * (Real.exp (t * X R ω) - 1)) (hs.μ₀ R) :=
          (hint_t.sub (integrable_const 1)).const_mul (2 * m_f)
        rw [hfn,
          integral_add (f := fun ω => (Real.exp (t * X R ω) - 1) ^ 2 - (2 * m_f) * (Real.exp (t * X R ω) - 1))
            (g := fun _ => m_f ^ 2) (hint_sq.sub hm_int) (integrable_const (m_f ^ 2)),
          integral_sub hint_sq hm_int,
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
        change (∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)) - 2 * m_f * m_f + m_f ^ 2 = _
        ring
      have hmsq : m_f ^ 2 ≤ t ^ 2 * Real.sqrt (C_mom * C_sq) := by linarith
      have hsqrt_le := Real.sqrt_le_sqrt hmsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs] at hsqrt_le
      exact hsqrt_le
    exact ⟨hint_sq, hL2_le, hZ_close⟩
  -- Now choose `δ_u > 0` small enough that both `L^1` and `L^2` errors of `ρ_loc` are `≤ ε`!
  set K_bd : ℝ := Real.sqrt (C_mom * C_sq) + 1
  have hK_pos : 0 < K_bd := by positivity
  set δ_u : ℝ := min (min (u₀ - hs.u_min) (hs.u_max - u₀))
    (min (u₀ / 8) (min (1 / (4 * Real.sqrt K_bd)) (min (Real.sqrt ε / (16 * Real.sqrt K_bd)) (ε / (16 * Real.sqrt K_bd)))))
  have hδ_u_pos : 0 < δ_u := by
    dsimp [δ_u]
    refine lt_min (lt_min (sub_pos.mpr hs.hu₀_mem.1) (sub_pos.mpr hs.hu₀_mem.2))
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨δ_u, hδ_u_pos, R₀, fun u hu R hR => ?_⟩
  haveI : IsProbabilityMeasure (hs.μ₀ R) := hs.μ₀_prob R
  have hu_I : u ∈ Set.Icc hs.u_min hs.u_max := by
    have h1 : δ_u ≤ u₀ - hs.u_min := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ_u ≤ hs.u_max - u₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu_cl : |u - u₀| ≤ u₀ / 8 := by
    have h1 : δ_u ≤ u₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    rw [abs_le]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨hint_sq, hL2_e, hZ_cl⟩ := htilt_L2 R hR u hu_cl
  set t : ℝ := u - u₀
  set Z : ℝ := ∫ ω, Real.exp (t * X R ω) ∂(hs.μ₀ R)
  have ht_le_K : |t| * Real.sqrt K_bd ≤ min (1 / 4) (min (Real.sqrt ε / 16) (ε / 16)) := by
    have ht_le : |t| ≤ δ_u := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine le_min ?_ (le_min ?_ ?_)
    · have h1 : δ_u ≤ 1 / (4 * Real.sqrt K_bd) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt K_bd)).mp (ht_le.trans h1)
      linarith
    · have h1 : δ_u ≤ Real.sqrt ε / (16 * Real.sqrt K_bd) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.sqrt K_bd)).mp (ht_le.trans h1)
      linarith
    · have h1 : δ_u ≤ ε / (16 * Real.sqrt K_bd) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.sqrt K_bd)).mp (ht_le.trans h1)
      linarith
  have hZ_diff_le : |Z - 1| ≤ |t| * Real.sqrt K_bd := by
    have hK_ge : Real.sqrt (C_mom * C_sq) ≤ K_bd := by dsimp [K_bd]; linarith
    have h1 : Real.sqrt (Real.sqrt (C_mom * C_sq)) ≤ Real.sqrt K_bd := Real.sqrt_le_sqrt hK_ge
    exact hZ_cl.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg t))
  have hZ_ge_half : (1 / 2 : ℝ) ≤ Z := by
    have : |Z - 1| ≤ 1 / 4 := hZ_diff_le.trans (ht_le_K.trans (min_le_left _ _))
    linarith [(abs_le.mp this).1]
  have hZ_pos : 0 < Z := by linarith
  -- Pointwise sandwich gives `|ρ_loc R u ω - 1| ≤ 2 * |e^{t X}/Z - 1| + 2 * η₀`
  have hpt_rho : ∀ ω, |hs.ρ_loc r R u ω - 1| ≤
      4 * |Real.exp (t * X R ω) - 1| + 4 * |Z - 1| + 2 * η₀ := by
    intro ω
    have hsω := hsand R hR u hu_I ω
    set r_til : ℝ := Real.exp (t * X R ω) / Z
    have hr_til_nn : 0 ≤ r_til := div_nonneg (Real.exp_pos _).le hZ_pos.le
    have hdiff_til : |r_til - 1| ≤ 2 * |Real.exp (t * X R ω) - 1| + 2 * |Z - 1| := by
      have h1 : r_til - 1 = ((Real.exp (t * X R ω) - 1) - (Z - 1)) / Z := by
        dsimp [r_til]; field_simp [hZ_pos.ne']; ring
      rw [h1, abs_div, abs_of_pos hZ_pos]
      calc |(Real.exp (t * X R ω) - 1) - (Z - 1)| / Z
          ≤ (|Real.exp (t * X R ω) - 1| + |Z - 1|) / (1 / 2) :=
            div_le_div₀ (by positivity) (abs_sub _ _) (by norm_num) hZ_ge_half
        _ = 2 * |Real.exp (t * X R ω) - 1| + 2 * |Z - 1| := by ring
    -- From `e^{-η₀} r_til ≤ ρ_loc ≤ e^{η₀} r_til`:
    -- `ρ_loc - 1 ≤ e^{η₀} (r_til - 1) + (e^{η₀} - 1) ≤ 2 |r_til - 1| + 2 η₀`
    -- `1 - ρ_loc ≤ e^{-η₀} (1 - r_til) + (1 - e^{-η₀}) ≤ |r_til - 1| + 2 η₀`
    rw [abs_le]
    constructor
    · have h1 : Real.exp (-η₀) * r_til - 1 ≤ hs.ρ_loc r R u ω - 1 := by linarith [hsω.1]
      have h2 : Real.exp (-η₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h3 : -|r_til - 1| ≤ r_til - 1 := neg_abs_le _
      have h4 : -|r_til - 1| ≤ Real.exp (-η₀) * (r_til - 1) := by
        nlinarith [Real.exp_pos (-η₀), abs_nonneg (r_til - 1)]
      have h5 : Real.exp (-η₀) * r_til - 1 = Real.exp (-η₀) * (r_til - 1) + (Real.exp (-η₀) - 1) := by ring
      linarith [hdiff_til, hexp_neg_ge, abs_nonneg (Real.exp (t * X R ω) - 1), abs_nonneg (Z - 1)]
    · have h1 : hs.ρ_loc r R u ω - 1 ≤ Real.exp η₀ * r_til - 1 := by linarith [hsω.2]
      have h2 : Real.exp η₀ * r_til - 1 = Real.exp η₀ * (r_til - 1) + (Real.exp η₀ - 1) := by ring
      have h3 : Real.exp η₀ * (r_til - 1) ≤ 2 * |r_til - 1| := by
        have : r_til - 1 ≤ |r_til - 1| := le_abs_self _
        nlinarith [Real.exp_pos η₀, hexp_le2, abs_nonneg (r_til - 1)]
      linarith [hdiff_til, hexp_sub]
  -- Integrate `|ρ_loc - 1|^2` and `|ρ_loc - 1|`!
  have hsq_pt : ∀ ω, (hs.ρ_loc r R u ω - 1) ^ 2 ≤
      48 * (Real.exp (t * X R ω) - 1) ^ 2 + 48 * (Z - 1) ^ 2 + 12 * η₀ ^ 2 := by
    intro ω
    have h1 := hpt_rho ω
    have h2 : (hs.ρ_loc r R u ω - 1) ^ 2 ≤ (4 * |Real.exp (t * X R ω) - 1| + 4 * |Z - 1| + 2 * η₀) ^ 2 := by
      rw [← sq_abs (hs.ρ_loc r R u ω - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have h4 := h3 (4 * |Real.exp (t * X R ω) - 1|) (4 * |Z - 1|) (2 * η₀)
    have h5 : 3 * (4 * |Real.exp (t * X R ω) - 1|) ^ 2 + 3 * (4 * |Z - 1|) ^ 2 + 3 * (2 * η₀) ^ 2 =
        48 * (Real.exp (t * X R ω) - 1) ^ 2 + 48 * (Z - 1) ^ 2 + 12 * η₀ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    linarith
  have hint_rho_sq : Integrable (fun ω => (hs.ρ_loc r R u ω - 1) ^ 2) (hs.μ₀ R) := by
    refine (((hint_sq.const_mul 48).add (integrable_const (48 * (Z - 1) ^ 2 + 12 * η₀ ^ 2)))).mono'
      (((hs.ρ_loc_meas r R u).sub measurable_const).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change (hs.ρ_loc r R u ω - 1) ^ 2 ≤ 48 * (Real.exp (t * X R ω) - 1) ^ 2 + (48 * (Z - 1) ^ 2 + 12 * η₀ ^ 2)
        linarith [hsq_pt ω])
  have hint_e_abs : Integrable (fun ω => |Real.exp (t * X R ω) - 1|) (hs.μ₀ R) :=
    ((hX_exp R hR t (by dsimp [t]; linarith [hu_cl, hu₀])).1.sub (integrable_const 1)).abs
  have hint_rho_abs : Integrable (fun ω => |hs.ρ_loc r R u ω - 1|) (hs.μ₀ R) := by
    refine ((hint_e_abs.const_mul 4).add (integrable_const (4 * |Z - 1| + 2 * η₀))).mono'
      (continuous_abs.measurable.comp ((hs.ρ_loc_meas r R u).sub measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        change |hs.ρ_loc r R u ω - 1| ≤ 4 * |Real.exp (t * X R ω) - 1| + (4 * |Z - 1| + 2 * η₀)
        linarith [hpt_rho ω])
  have hL2_rho : (∫ ω, (hs.ρ_loc r R u ω - 1) ^ 2 ∂(hs.μ₀ R)) ≤ ε := by
    have hint_rhs := (hint_sq.const_mul 48).add (integrable_const (48 * (Z - 1) ^ 2 + 12 * η₀ ^ 2))
    have h1 : (∫ ω, (hs.ρ_loc r R u ω - 1) ^ 2 ∂(hs.μ₀ R)) ≤
        48 * (∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)) + 48 * (Z - 1) ^ 2 + 12 * η₀ ^ 2 := by
      calc ∫ ω, (hs.ρ_loc r R u ω - 1) ^ 2 ∂(hs.μ₀ R)
          ≤ ∫ ω, (48 * (Real.exp (t * X R ω) - 1) ^ 2 + (48 * (Z - 1) ^ 2 + 12 * η₀ ^ 2)) ∂(hs.μ₀ R) :=
            integral_mono hint_rho_sq hint_rhs (fun ω => by linarith [hsq_pt ω])
        _ = 48 * (∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)) + (48 * (Z - 1) ^ 2 + 12 * η₀ ^ 2) := by
            rw [integral_add (hint_sq.const_mul 48) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ = _ := by ring
    have h2 : t ^ 2 * Real.sqrt (C_mom * C_sq) ≤ ε / 256 := by
      have htk : |t| * Real.sqrt K_bd ≤ Real.sqrt ε / 16 :=
        ht_le_K.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hsq := pow_le_pow_left₀ (by positivity) htk 2
      rw [mul_pow, sq_abs, Real.sq_sqrt hK_pos.le, div_pow, Real.sq_sqrt hε.le] at hsq
      have hK_ge : Real.sqrt (C_mom * C_sq) ≤ K_bd := by dsimp [K_bd]; linarith
      calc t ^ 2 * Real.sqrt (C_mom * C_sq) ≤ t ^ 2 * K_bd := mul_le_mul_of_nonneg_left hK_ge (sq_nonneg t)
        _ ≤ ε / 16 ^ 2 := hsq
        _ = ε / 256 := by norm_num
    have h3 : (Z - 1) ^ 2 ≤ ε / 256 := by
      have htk : |Z - 1| ≤ Real.sqrt ε / 16 :=
        hZ_diff_le.trans (ht_le_K.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htk 2
      rw [sq_abs, div_pow, Real.sq_sqrt hε.le] at hsq
      linarith
    have h4 : η₀ ^ 2 ≤ ε / 256 := by
      have hη_sq : η₀ ≤ Real.sqrt ε / 16 := (min_le_right _ _).trans (min_le_right _ _)
      have hsq := pow_le_pow_left₀ hη₀.le hη_sq 2
      rw [div_pow, Real.sq_sqrt hε.le] at hsq
      linarith
    linarith
  have hL1_rho : (∫ ω, |hs.ρ_loc r R u ω - 1| ∂(hs.μ₀ R)) ≤ ε := by
    have hL1_e : (∫ ω, |Real.exp (t * X R ω) - 1| ∂(hs.μ₀ R)) ≤ |t| * Real.sqrt K_bd := by
      set m_e : ℝ := ∫ ω, |Real.exp (t * X R ω) - 1| ∂(hs.μ₀ R)
      have hvar_nn : 0 ≤ ∫ ω, (|Real.exp (t * X R ω) - 1| - m_e) ^ 2 ∂(hs.μ₀ R) :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp_var : (∫ ω, (|Real.exp (t * X R ω) - 1| - m_e) ^ 2 ∂(hs.μ₀ R)) =
          (∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)) - m_e ^ 2 := by
        have hfn : (fun ω => (|Real.exp (t * X R ω) - 1| - m_e) ^ 2) =
            fun ω => ((Real.exp (t * X R ω) - 1) ^ 2 - (2 * m_e) * |Real.exp (t * X R ω) - 1|) + m_e ^ 2 := by
          ext ω; rw [sub_sq, sq_abs]; ring
        have hm_int : Integrable (fun ω => (2 * m_e) * |Real.exp (t * X R ω) - 1|) (hs.μ₀ R) :=
          hint_e_abs.const_mul (2 * m_e)
        rw [hfn,
          integral_add (f := fun ω => (Real.exp (t * X R ω) - 1) ^ 2 - (2 * m_e) * |Real.exp (t * X R ω) - 1|)
            (g := fun _ => m_e ^ 2) (hint_sq.sub hm_int) (integrable_const (m_e ^ 2)),
          integral_sub hint_sq hm_int,
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
        change (∫ ω, (Real.exp (t * X R ω) - 1) ^ 2 ∂(hs.μ₀ R)) - 2 * m_e * m_e + m_e ^ 2 = _
        ring
      have hmsq : m_e ^ 2 ≤ t ^ 2 * K_bd := by
        have hK_ge : Real.sqrt (C_mom * C_sq) ≤ K_bd := by dsimp [K_bd]; linarith
        linarith [mul_le_mul_of_nonneg_left hK_ge (sq_nonneg t)]
      have hsqrt_le := Real.sqrt_le_sqrt hmsq
      rw [Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _), Real.sqrt_mul (sq_nonneg t),
        Real.sqrt_sq_eq_abs] at hsqrt_le
      exact hsqrt_le
    have h1 : (∫ ω, |hs.ρ_loc r R u ω - 1| ∂(hs.μ₀ R)) ≤
        4 * (∫ ω, |Real.exp (t * X R ω) - 1| ∂(hs.μ₀ R)) + (4 * |Z - 1| + 2 * η₀) := by
      calc ∫ ω, |hs.ρ_loc r R u ω - 1| ∂(hs.μ₀ R)
          ≤ ∫ ω, (4 * |Real.exp (t * X R ω) - 1| + (4 * |Z - 1| + 2 * η₀)) ∂(hs.μ₀ R) :=
            integral_mono hint_rho_abs ((hint_e_abs.const_mul 4).add (integrable_const _))
              (fun ω => by linarith [hpt_rho ω])
        _ = 4 * (∫ ω, |Real.exp (t * X R ω) - 1| ∂(hs.μ₀ R)) + (4 * |Z - 1| + 2 * η₀) := by
            rw [integral_add (hint_e_abs.const_mul 4) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
    have htk_eps : |t| * Real.sqrt K_bd ≤ ε / 16 :=
      ht_le_K.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hη_eps : η₀ ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  exact ⟨hint_rho_sq, hL1_rho, hL2_rho⟩

/-- Probability-space Cauchy–Schwarz: if `f^2` is integrable on a probability space, then `|f|`
is integrable and `(∫ |f|)^2 ≤ ∫ f^2` (so `∫ |f| ≤ √(∫ f^2)`). -/
private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun ω => (f ω) ^ 2) μ) :
    Integrable (fun ω => |f ω|) μ ∧
    (∫ ω, |f ω| ∂μ) ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  have hf_abs : Integrable (fun ω => |f ω|) μ := by
    refine (hf_sq.add (integrable_const (1 : ℝ))).mono' (continuous_abs.measurable.comp hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    change |f ω| ≤ (f ω) ^ 2 + 1
    have hsq_nn : 0 ≤ (|f ω| - 1) ^ 2 := sq_nonneg _
    have hsq_eq : (|f ω| - 1) ^ 2 = (f ω) ^ 2 - 2 * |f ω| + 1 := by rw [sub_sq, sq_abs]; ring
    linarith [abs_nonneg (f ω)]
  refine ⟨hf_abs, ?_⟩
  set m_f : ℝ := ∫ ω, |f ω| ∂μ
  have hvar_nn : 0 ≤ ∫ ω, (|f ω| - m_f) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : (∫ ω, (|f ω| - m_f) ^ 2 ∂μ) = (∫ ω, (f ω) ^ 2 ∂μ) - m_f ^ 2 := by
    have hfn : (fun ω => (|f ω| - m_f) ^ 2) = fun ω => ((f ω) ^ 2 - (2 * m_f) * |f ω|) + m_f ^ 2 := by
      ext ω; rw [sub_sq, sq_abs]; ring
    have hm_int : Integrable (fun ω => (2 * m_f) * |f ω|) μ := hf_abs.const_mul (2 * m_f)
    rw [hfn,
      integral_add (f := fun ω => (f ω) ^ 2 - (2 * m_f) * |f ω|) (g := fun _ => m_f ^ 2)
        (hf_sq.sub hm_int) (integrable_const (m_f ^ 2)),
      integral_sub hf_sq hm_int, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, (f ω) ^ 2 ∂μ) - 2 * m_f * m_f + m_f ^ 2 = _
    ring
  have hmsq : m_f ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by linarith
  have hsqrt := Real.sqrt_le_sqrt hmsq
  rwa [Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)] at hsqrt

/-- **Lemma 3.3 Step 4 (`gap:tr`):** Denominator-free trace convergence
`|‖K_R^{(u)}‖_{HS}^2 - ‖K_R^{(u₀)}‖_{HS}^2| ≤ ε^2 / 4` near `u₀` uniformly in large `R`. -/
lemma trace_convergence_no_denom_blowup {F : ModelFamily} {u₀ ρ_ball : ℝ} (hu₀ : 0 < u₀)
    (hs : HilbertSchmidtInputs F u₀ ρ_ball) :
    ∀ ε : ℝ, 0 < ε →
      ∃ δ_u > 0, ∃ R_tr : ℕ, ∀ u ∈ Set.Icc (u₀ - δ_u) (u₀ + δ_u), ∀ R : ℕ, R_tr ≤ R →
        |hs.hsNormSq_K R u - hs.hsNormSq_K R u₀| ≤ ε ^ 2 / 4 := by
  intro ε hε
  have hM : 0 < hs.M₀ := hs.M₀_pos
  obtain ⟨r, R₁, htail⟩ := hs.hs_tail_bound (ε / 4) (by positivity)
  set ζ : ℝ := min (1 / 4) (ε ^ 2 / (256 * hs.M₀))
  have hζ_pos : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ_le14 : ζ ≤ 1 / 4 := min_le_left _ _
  set η_L2 : ℝ := min ((ε ^ 2 / (32 * hs.M₀)) ^ 2) (ε ^ 2 * ζ ^ 2 / (192 * hs.M₀))
  have hη_L2_pos : 0 < η_L2 := lt_min (by positivity) (by positivity)
  obtain ⟨δ_u0, hδ_u0, R₀, hLp⟩ := tilt_L1_L2_convergence hu₀ hs r η_L2 hη_L2_pos
  set δ_u : ℝ := min δ_u0 (min (u₀ - hs.u_min) (hs.u_max - u₀))
  have hδ_u_pos : 0 < δ_u := lt_min hδ_u0 (lt_min (sub_pos.mpr hs.hu₀_mem.1) (sub_pos.mpr hs.hu₀_mem.2))
  refine ⟨δ_u, hδ_u_pos, max R₀ R₁, fun u hu R hR => ?_⟩
  haveI : IsProbabilityMeasure (hs.μ₀ R) := hs.μ₀_prob R
  have hR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hR₁ : R₁ ≤ R := le_trans (le_max_right _ _) hR
  have hδ_min : δ_u ≤ u₀ - hs.u_min := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_max : δ_u ≤ hs.u_max - u₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hu_I : u ∈ Set.Icc hs.u_min hs.u_max :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu₀_I : u₀ ∈ Set.Icc hs.u_min hs.u_max := ⟨hs.hu₀_mem.1.le, hs.hu₀_mem.2.le⟩
  have hu_u0 : u ∈ Set.Icc (u₀ - δ_u0) (u₀ + δ_u0) :=
    ⟨by linarith [hu.1, min_le_left δ_u0 (min (u₀ - hs.u_min) (hs.u_max - u₀))],
     by linarith [hu.2, min_le_left δ_u0 (min (u₀ - hs.u_min) (hs.u_max - u₀))]⟩
  obtain ⟨hint_loc_sq, _, hL2_loc⟩ := hLp u hu_u0 R hR₀
  obtain ⟨hint_B_sq, hint_B'_sq, hint_BB'_sq⟩ := hs.marginal_L2_integrable r R u hint_loc_sq
  obtain ⟨hL2_B, hL2_B', hL2_BB'⟩ := hs.marginal_L2_le r R u
  obtain ⟨hint_BB'_abs, hL1_BB'⟩ := integral_abs_le_sqrt_integral_sq
    ((hs.ρ_BB'_meas r R u).sub measurable_const) hint_BB'_sq
  -- Pointwise bound on `|ϱ^{(u)} ρ_{BB'} - ϱ^{(u₀)}|` without denominator blowup:
  -- On `𝒢_ζ = {|ρ_B - 1| ≤ ζ ∧ |ρ_B' - 1| ≤ ζ ∧ |ρ_BB' - 1| ≤ ζ}`: bounded by `16 ζ M₀`.
  -- Off `𝒢_ζ`: `((ρ_B - 1)^2 + (ρ_B' - 1)^2 + (ρ_BB' - 1)^2) / ζ^2 ≥ 1`, so bounded by
  -- `M₀ * |ρ_BB' - 1| + 2 M₀ * ((ρ_B - 1)^2 + (ρ_B' - 1)^2 + (ρ_BB' - 1)^2) / ζ^2`!!
  have hpt : ∀ ω, |hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω - hs.ϱ_joint r R u₀ ω| ≤
      16 * ζ * hs.M₀ + hs.M₀ * |hs.ρ_BB' r R u ω - 1| +
      (2 * hs.M₀ / ζ ^ 2) * ((hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2 + (hs.ρ_BB' r R u ω - 1) ^ 2) := by
    intro ω
    have hM := hs.M₀_pos
    have hϱu := hs.ϱ_joint_bounds r R u ω
    have hϱ0 := hs.ϱ_joint_bounds r R u₀ ω
    by_cases hG : |hs.ρ_B r R u ω - 1| ≤ ζ ∧ |hs.ρ_B' r R u ω - 1| ≤ ζ ∧ |hs.ρ_BB' r R u ω - 1| ≤ ζ
    · have hB_ge : 3 / 4 ≤ hs.ρ_B r R u ω := by linarith [(abs_le.mp hG.1).1]
      have hB'_ge : 3 / 4 ≤ hs.ρ_B' r R u ω := by linarith [(abs_le.mp hG.2.1).1]
      have hB_le : hs.ρ_B r R u ω ≤ 5 / 4 := by linarith [(abs_le.mp hG.1).2]
      have hB'_le : hs.ρ_B' r R u ω ≤ 5 / 4 := by linarith [(abs_le.mp hG.2.1).2]
      have hBB'_le : hs.ρ_BB' r R u ω ≤ 5 / 4 := by linarith [(abs_le.mp hG.2.2).2]
      have hBB'_ge : 3 / 4 ≤ hs.ρ_BB' r R u ω := by linarith [(abs_le.mp hG.2.2).1]
      have hbay := hs.ϱ_bayes r R u ω (by linarith) (by linarith)
      rw [hbay]
      have hfac : hs.ϱ_joint r R u₀ ω * (hs.ρ_BB' r R u ω / (hs.ρ_B r R u ω * hs.ρ_B' r R u ω)) * hs.ρ_BB' r R u ω -
          hs.ϱ_joint r R u₀ ω =
          hs.ϱ_joint r R u₀ ω * ((hs.ρ_BB' r R u ω ^ 2 - hs.ρ_B r R u ω * hs.ρ_B' r R u ω) /
            (hs.ρ_B r R u ω * hs.ρ_B' r R u ω)) := by
        field_simp [(show hs.ρ_B r R u ω ≠ 0 by linarith), (show hs.ρ_B' r R u ω ≠ 0 by linarith)]
      rw [hfac, abs_mul, abs_of_nonneg hϱ0.1, abs_div,
        abs_of_pos (mul_pos (by linarith : 0 < hs.ρ_B r R u ω) (by linarith : 0 < hs.ρ_B' r R u ω))]
      have hnum : |hs.ρ_BB' r R u ω ^ 2 - hs.ρ_B r R u ω * hs.ρ_B' r R u ω| ≤ 5 * ζ := by
        have hsplit : hs.ρ_BB' r R u ω ^ 2 - hs.ρ_B r R u ω * hs.ρ_B' r R u ω =
            (hs.ρ_BB' r R u ω - 1) * (hs.ρ_BB' r R u ω + 1) -
            (hs.ρ_B r R u ω - 1) * hs.ρ_B' r R u ω - (hs.ρ_B' r R u ω - 1) := by ring
        rw [hsplit]
        have h1 : |(hs.ρ_BB' r R u ω - 1) * (hs.ρ_BB' r R u ω + 1)| ≤ (9 / 4 : ℝ) * ζ := by
          rw [abs_mul, abs_of_pos (show 0 < hs.ρ_BB' r R u ω + 1 by linarith)]
          have hle1 : hs.ρ_BB' r R u ω + 1 ≤ 9 / 4 := by linarith
          calc |hs.ρ_BB' r R u ω - 1| * (hs.ρ_BB' r R u ω + 1)
              ≤ ζ * (9 / 4) := mul_le_mul hG.2.2 hle1 (by linarith) hζ_pos.le
            _ = (9 / 4 : ℝ) * ζ := mul_comm _ _
        have h2 : |(hs.ρ_B r R u ω - 1) * hs.ρ_B' r R u ω| ≤ (5 / 4 : ℝ) * ζ := by
          rw [abs_mul, abs_of_pos (show 0 < hs.ρ_B' r R u ω by linarith)]
          calc |hs.ρ_B r R u ω - 1| * hs.ρ_B' r R u ω
              ≤ ζ * (5 / 4) := mul_le_mul hG.1 hB'_le (by linarith) hζ_pos.le
            _ = (5 / 4 : ℝ) * ζ := mul_comm _ _
        have htri1 : |(hs.ρ_BB' r R u ω - 1) * (hs.ρ_BB' r R u ω + 1) -
            (hs.ρ_B r R u ω - 1) * hs.ρ_B' r R u ω - (hs.ρ_B' r R u ω - 1)| ≤
            |(hs.ρ_BB' r R u ω - 1) * (hs.ρ_BB' r R u ω + 1) - (hs.ρ_B r R u ω - 1) * hs.ρ_B' r R u ω| +
            |hs.ρ_B' r R u ω - 1| := abs_sub _ _
        have htri2 : |(hs.ρ_BB' r R u ω - 1) * (hs.ρ_BB' r R u ω + 1) - (hs.ρ_B r R u ω - 1) * hs.ρ_B' r R u ω| ≤
            |(hs.ρ_BB' r R u ω - 1) * (hs.ρ_BB' r R u ω + 1)| + |(hs.ρ_B r R u ω - 1) * hs.ρ_B' r R u ω| :=
          abs_sub _ _
        linarith [hG.2.1]
      have hden_ge : (1 / 2 : ℝ) ≤ hs.ρ_B r R u ω * hs.ρ_B' r R u ω := by nlinarith
      have hrat : |hs.ρ_BB' r R u ω ^ 2 - hs.ρ_B r R u ω * hs.ρ_B' r R u ω| / (hs.ρ_B r R u ω * hs.ρ_B' r R u ω) ≤ 10 * ζ := by
        calc _ ≤ (5 * ζ) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
          _ = 10 * ζ := by ring
      have hprod : hs.ϱ_joint r R u₀ ω *
          (|hs.ρ_BB' r R u ω ^ 2 - hs.ρ_B r R u ω * hs.ρ_B' r R u ω| / (hs.ρ_B r R u ω * hs.ρ_B' r R u ω)) ≤
          16 * ζ * hs.M₀ := by
        calc hs.ϱ_joint r R u₀ ω *
              (|hs.ρ_BB' r R u ω ^ 2 - hs.ρ_B r R u ω * hs.ρ_B' r R u ω| / (hs.ρ_B r R u ω * hs.ρ_B' r R u ω))
            ≤ hs.M₀ * (10 * ζ) := mul_le_mul hϱ0.2 hrat (by positivity) hM.le
          _ ≤ 16 * ζ * hs.M₀ := by nlinarith [hζ_pos, hM]
      have hrest_nn : 0 ≤ hs.M₀ * |hs.ρ_BB' r R u ω - 1| +
          (2 * hs.M₀ / ζ ^ 2) * ((hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2 + (hs.ρ_BB' r R u ω - 1) ^ 2) := by
        positivity
      exact hprod.trans (by linarith)
    · -- Off `𝒢_ζ`: at least one of the three deviations exceeds `ζ`, so sum of squares ≥ `ζ^2`
      have hsum_ge : ζ ^ 2 ≤ (hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2 + (hs.ρ_BB' r R u ω - 1) ^ 2 := by
        push Not at hG
        by_cases h1 : ζ < |hs.ρ_B r R u ω - 1|
        · have hsq1 : ζ ^ 2 ≤ (hs.ρ_B r R u ω - 1) ^ 2 := by
            rw [← sq_abs (hs.ρ_B r R u ω - 1)]; exact pow_le_pow_left₀ hζ_pos.le h1.le 2
          linarith [sq_nonneg (hs.ρ_B' r R u ω - 1), sq_nonneg (hs.ρ_BB' r R u ω - 1)]
        · push Not at h1
          by_cases h2 : ζ < |hs.ρ_B' r R u ω - 1|
          · have hsq2 : ζ ^ 2 ≤ (hs.ρ_B' r R u ω - 1) ^ 2 := by
              rw [← sq_abs (hs.ρ_B' r R u ω - 1)]; exact pow_le_pow_left₀ hζ_pos.le h2.le 2
            linarith [sq_nonneg (hs.ρ_B r R u ω - 1), sq_nonneg (hs.ρ_BB' r R u ω - 1)]
          · push Not at h2
            have h3 := hG h1 h2
            have hsq3 : ζ ^ 2 ≤ (hs.ρ_BB' r R u ω - 1) ^ 2 := by
              rw [← sq_abs (hs.ρ_BB' r R u ω - 1)]; exact pow_le_pow_left₀ hζ_pos.le h3.le 2
            linarith [sq_nonneg (hs.ρ_B r R u ω - 1), sq_nonneg (hs.ρ_B' r R u ω - 1)]
      have h1 : |hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω - hs.ϱ_joint r R u₀ ω| ≤
          hs.M₀ * |hs.ρ_BB' r R u ω - 1| + 2 * hs.M₀ := by
        have htri := abs_sub (hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω) (hs.ϱ_joint r R u₀ ω)
        rw [abs_of_nonneg (mul_nonneg hϱu.1 (hs.ρ_BB'_nonneg r R u ω)), abs_of_nonneg hϱ0.1] at htri
        have hrho_le : hs.ρ_BB' r R u ω ≤ |hs.ρ_BB' r R u ω - 1| + 1 := by linarith [le_abs_self (hs.ρ_BB' r R u ω - 1)]
        nlinarith [hϱu.1, hϱu.2, hϱ0.2, abs_nonneg (hs.ρ_BB' r R u ω - 1)]
      have h2 : 2 * hs.M₀ ≤ (2 * hs.M₀ / ζ ^ 2) *
          ((hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2 + (hs.ρ_BB' r R u ω - 1) ^ 2) := by
        have hrat : 1 ≤ ((hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2 + (hs.ρ_BB' r R u ω - 1) ^ 2) / ζ ^ 2 :=
          (one_le_div (sq_pos_of_pos hζ_pos)).mpr hsum_ge
        calc 2 * hs.M₀ ≤ (2 * hs.M₀) * (((hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2 +
              (hs.ρ_BB' r R u ω - 1) ^ 2) / ζ ^ 2) := by nlinarith [hM]
          _ = _ := by ring
      linarith [mul_pos hζ_pos hM, h1, h2]
  -- Integrate `hpt` to bound `|hsNormSq_EB'K R u - hsNormSq_EB'K R u₀| ≤ 3 ε^2 / 16`
  have hint_u : Integrable (fun ω => hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω) (hs.μ₀ R) := by
    refine ((hint_BB'_abs.add (integrable_const (1 : ℝ))).const_mul hs.M₀).mono'
      ((hs.ϱ_joint_meas r R u).mul (hs.ρ_BB'_meas r R u)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have hϱu := hs.ϱ_joint_bounds r R u ω
    rw [Real.norm_of_nonneg (mul_nonneg hϱu.1 (hs.ρ_BB'_nonneg r R u ω))]
    change hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω ≤ hs.M₀ * (|hs.ρ_BB' r R u ω - 1| + 1)
    have : hs.ρ_BB' r R u ω ≤ |hs.ρ_BB' r R u ω - 1| + 1 := by linarith [le_abs_self (hs.ρ_BB' r R u ω - 1)]
    nlinarith [hϱu.1, hϱu.2, hs.ρ_BB'_nonneg r R u ω]
  have hint_0 : Integrable (fun ω => hs.ϱ_joint r R u₀ ω) (hs.μ₀ R) := by
    refine (integrable_const hs.M₀).mono' (hs.ϱ_joint_meas r R u₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hs.ϱ_joint_bounds r R u₀ ω).1]; exact (hs.ϱ_joint_bounds r R u₀ ω).2)
  have htr_u₀ : hs.hsNormSq_EB'K r R u₀ = ∫ ω, hs.ϱ_joint r R u₀ ω ∂(hs.μ₀ R) := by
    rw [hs.hs_EB'_trace r R u₀]; simp [hs.ρ_BB'_at_u₀ r R]
  have hEB'_diff : |hs.hsNormSq_EB'K r R u - hs.hsNormSq_EB'K r R u₀| ≤ 3 * ε ^ 2 / 16 := by
    rw [hs.hs_EB'_trace r R u, htr_u₀, ← integral_sub hint_u hint_0]
    have hint_rhs := ((integrable_const (16 * ζ * hs.M₀)).add (hint_BB'_abs.const_mul hs.M₀)).add
      (((hint_B_sq.add hint_B'_sq).add hint_BB'_sq).const_mul (2 * hs.M₀ / ζ ^ 2))
    have hint_sub : Integrable (fun ω => |hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω - hs.ϱ_joint r R u₀ ω|) (hs.μ₀ R) :=
      (hint_u.sub hint_0).abs
    have h1 : |∫ ω, (hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω - hs.ϱ_joint r R u₀ ω) ∂(hs.μ₀ R)| ≤
        16 * ζ * hs.M₀ + hs.M₀ * (∫ ω, |hs.ρ_BB' r R u ω - 1| ∂(hs.μ₀ R)) +
        (2 * hs.M₀ / ζ ^ 2) * (3 * η_L2) := by
      calc |∫ ω, (hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω - hs.ϱ_joint r R u₀ ω) ∂(hs.μ₀ R)|
          ≤ ∫ ω, |hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω - hs.ϱ_joint r R u₀ ω| ∂(hs.μ₀ R) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun ω => hs.ϱ_joint r R u ω * hs.ρ_BB' r R u ω - hs.ϱ_joint r R u₀ ω)
        _ ≤ ∫ ω, (16 * ζ * hs.M₀ + hs.M₀ * |hs.ρ_BB' r R u ω - 1| +
              (2 * hs.M₀ / ζ ^ 2) * ((hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2 + (hs.ρ_BB' r R u ω - 1) ^ 2)) ∂(hs.μ₀ R) :=
            integral_mono hint_sub hint_rhs hpt
        _ = 16 * ζ * hs.M₀ + hs.M₀ * (∫ ω, |hs.ρ_BB' r R u ω - 1| ∂(hs.μ₀ R)) +
              (2 * hs.M₀ / ζ ^ 2) * ((∫ ω, (hs.ρ_B r R u ω - 1) ^ 2 ∂(hs.μ₀ R)) +
                (∫ ω, (hs.ρ_B' r R u ω - 1) ^ 2 ∂(hs.μ₀ R)) + (∫ ω, (hs.ρ_BB' r R u ω - 1) ^ 2 ∂(hs.μ₀ R))) := by
            rw [integral_add (f := fun ω => 16 * ζ * hs.M₀ + hs.M₀ * |hs.ρ_BB' r R u ω - 1|)
                (g := fun ω => (2 * hs.M₀ / ζ ^ 2) * ((hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2 + (hs.ρ_BB' r R u ω - 1) ^ 2))
                ((integrable_const _).add (hint_BB'_abs.const_mul _))
                (((hint_B_sq.add hint_B'_sq).add hint_BB'_sq).const_mul _),
              integral_add (f := fun _ => 16 * ζ * hs.M₀) (g := fun ω => hs.M₀ * |hs.ρ_BB' r R u ω - 1|)
                (integrable_const _) (hint_BB'_abs.const_mul _),
              integral_const, probReal_univ, smul_eq_mul, one_mul,
              integral_const_mul, integral_const_mul,
              integral_add (f := fun ω => (hs.ρ_B r R u ω - 1) ^ 2 + (hs.ρ_B' r R u ω - 1) ^ 2)
                (g := fun ω => (hs.ρ_BB' r R u ω - 1) ^ 2) (hint_B_sq.add hint_B'_sq) hint_BB'_sq,
              integral_add hint_B_sq hint_B'_sq]
        _ ≤ 16 * ζ * hs.M₀ + hs.M₀ * (∫ ω, |hs.ρ_BB' r R u ω - 1| ∂(hs.μ₀ R)) +
              (2 * hs.M₀ / ζ ^ 2) * (3 * η_L2) := by
            gcongr
            linarith
    have hterm1 : 16 * ζ * hs.M₀ ≤ ε ^ 2 / 16 := by
      have h1' : ζ ≤ ε ^ 2 / (256 * hs.M₀) := min_le_right _ _
      have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * hs.M₀)).mp h1'
      linarith
    have hterm2 : hs.M₀ * (∫ ω, |hs.ρ_BB' r R u ω - 1| ∂(hs.μ₀ R)) ≤ ε ^ 2 / 16 := by
      have hsq_le : (∫ ω, (hs.ρ_BB' r R u ω - 1) ^ 2 ∂(hs.μ₀ R)) ≤ (ε ^ 2 / (32 * hs.M₀)) ^ 2 :=
        (hL2_BB'.trans hL2_loc).trans (min_le_left _ _)
      have hrt := hL1_BB'.trans ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))
      have hmul := mul_le_mul_of_nonneg_left hrt hs.M₀_pos.le
      have hsimp : hs.M₀ * (ε ^ 2 / (32 * hs.M₀)) = ε ^ 2 / 32 := by field_simp [hs.M₀_pos.ne']
      rw [hsimp] at hmul
      dsimp only [Pi.sub_apply] at hmul
      have hnn : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith
    have hterm3 : (2 * hs.M₀ / ζ ^ 2) * (3 * η_L2) ≤ ε ^ 2 / 16 := by
      have h1' : η_L2 ≤ ε ^ 2 * ζ ^ 2 / (192 * hs.M₀) := min_le_right _ _
      have h2' : (2 * hs.M₀ / ζ ^ 2) * (3 * (ε ^ 2 * ζ ^ 2 / (192 * hs.M₀))) = ε ^ 2 / 32 := by
        field_simp [hs.M₀_pos.ne', hζ_pos.ne']; ring
      have h3' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 3))
        (by positivity : (0 : ℝ) ≤ 2 * hs.M₀ / ζ ^ 2)
      rw [h2'] at h3'
      have hnn : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith
    linarith
  have htail_u := htail R hR₁ u hu_I
  have htail_0 := htail R hR₁ u₀ hu₀_I
  rw [hs.hs_pythagoras r R u, hs.hs_pythagoras r R u₀]
  have hsplit : (hs.hsNormSq_EB'K r R u + hs.hsNormSq_tailK r R u) -
      (hs.hsNormSq_EB'K r R u₀ + hs.hsNormSq_tailK r R u₀) =
      (hs.hsNormSq_EB'K r R u - hs.hsNormSq_EB'K r R u₀) +
      (hs.hsNormSq_tailK r R u - hs.hsNormSq_tailK r R u₀) := by ring
  rw [hsplit]
  have htdiff : |hs.hsNormSq_tailK r R u - hs.hsNormSq_tailK r R u₀| ≤ ε ^ 2 / 16 := by
    have hu_sq : (ε / 4) ^ 2 = ε ^ 2 / 16 := by ring
    rw [abs_le]; constructor <;> linarith [htail_u.1, htail_u.2, htail_0.1, htail_0.2]
  calc |(hs.hsNormSq_EB'K r R u - hs.hsNormSq_EB'K r R u₀) + (hs.hsNormSq_tailK r R u - hs.hsNormSq_tailK r R u₀)|
      ≤ |hs.hsNormSq_EB'K r R u - hs.hsNormSq_EB'K r R u₀| + |hs.hsNormSq_tailK r R u - hs.hsNormSq_tailK r R u₀| :=
        abs_add_le _ _
    _ ≤ 3 * ε ^ 2 / 16 + ε ^ 2 / 16 := add_le_add hEB'_diff htdiff
    _ = ε ^ 2 / 4 := by ring

/-- **Lemma 3.3 (`gap:hs`, eq. `gap:hsbd`): Uniform Hilbert–Schmidt approximation near `u₀`.**
Combines Steps 1–5 (uniform tail decay, operator-norm factoring at `u₀`, interior-tilted `L^p`
density convergence, denominator-free trace convergence, and denominator-free Bayes `L^2`
conditional-expectation continuity) to produce `N ≥ 1`, `δ_u > 0`, and `R_u` such that
`remHSsq R u ≤ ε^2` for all `u ∈ [u₀ - δ_u, u₀ + δ_u]` and all `R ≥ R_u`. -/
theorem lemma_3_3_hilbert_schmidt {F : ModelFamily} {u₀ ρ_ball : ℝ} (hu₀ : 0 < u₀)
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
        0 ≤ rem ∧ rem ≤ ε ^ 2 := by
  -- Step 1 & Step 2: Cutoff radius `r` and finite reading at `u₀` with `δ = ε / (4 * (√M₀ + 1))`
  set δ_fr : ℝ := ε / (4 * (Real.sqrt hs.M₀ + 1))
  have hδ_fr : 0 < δ_fr := by positivity
  obtain ⟨r, _R₁_fr, _htail_fr⟩ := hs.hs_tail_bound δ_fr hδ_fr
  obtain ⟨N, M_bd, X_val, Y_val, G_mat, hN1, hM_bd, hXY_bd, hXY_meas, hBayes,
    hG_conv, hrem_nn, hrem_u₀⟩ := hs.finite_reading r δ_fr hδ_fr
  let remHSsq : ℕ → ℝ → ℝ := fun R u =>
    hs.hsNormSq_K R u
      - 2 * ∑ a : Fin N, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R))
      + ∑ a : Fin N, ∑ b : Fin N,
          G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R))
  have hrem_exp : ∀ R u, 0 ≤ remHSsq R u ∧ remHSsq R u =
      hs.hsNormSq_K R u
        - 2 * ∑ a : Fin N, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R))
        + ∑ a : Fin N, ∑ b : Fin N,
            G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R)) :=
    fun R u => ⟨hrem_nn R u, rfl⟩
  obtain ⟨R₂, hR₂⟩ := hrem_u₀ (ε ^ 2 / 16) (by positivity)
  -- Step 4: Trace convergence `|‖K_R^{(u)}‖_{HS}^2 - ‖K_R^{(u₀)}‖_{HS}^2| ≤ ε^2 / 4`
  obtain ⟨δ_tr, hδ_tr, R_tr, htr⟩ := trace_convergence_no_denom_blowup hu₀ hs ε hε
  -- Step 5: Denominator-free Bayes `L^2` continuity for `X_b * X_a` and Gram convergence `G_mat`
  -- Choose `η_B > 0` small enough that all `N` diagonal and `N^2` cross terms contribute `≤ ε^2 / 4`!
  set scale_N : ℝ := 20 * ((N : ℝ) + (N : ℝ) ^ 2) * (M_bd ^ 2 + M_bd ^ 4 + 1)
  have hscale_pos : 0 < scale_N := by positivity
  set η_B : ℝ := min 1 (min (ε ^ 2 / (16 * scale_N)) ((ε ^ 2 / (16 * scale_N)) ^ 2))
  have hη_B_pos : 0 < η_B := lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨δ_lp, hδ_lp, R_lp, hLp⟩ := tilt_L1_L2_convergence hu₀ hs r η_B hη_B_pos
  choose err_G herr_tend herr_bd using hG_conv
  have hRG_ex : ∃ R_G : ℕ, ∀ (a b : Fin N), ∀ R : ℕ, R_G ≤ R →
      err_G a b R ≤ min 1 (ε ^ 2 / (16 * scale_N)) := by
    have hfin : ∀ p : Fin N × Fin N, ∃ R_p : ℕ, ∀ R : ℕ, R_p ≤ R →
        err_G p.1 p.2 R ≤ min 1 (ε ^ 2 / (16 * scale_N)) := by
      intro p
      have h1 := Metric.tendsto_atTop.mp (herr_tend p.1 p.2) (min 1 (ε ^ 2 / (16 * scale_N)))
        (lt_min one_pos (by positivity))
      obtain ⟨R_p, hRp⟩ := h1
      refine ⟨R_p, fun R hR => ?_⟩
      have h2 := hRp R hR; rw [Real.dist_eq, sub_zero] at h2
      exact (le_abs_self _).trans h2.le
    choose R_p hRp using hfin
    refine ⟨Finset.univ.sup R_p, fun a b R hR => ?_⟩
    exact hRp (a, b) R (le_trans (Finset.le_sup (f := R_p) (Finset.mem_univ (a, b))) hR)
  obtain ⟨R_G, hRG⟩ := hRG_ex
  set δ_u : ℝ := min δ_tr δ_lp
  have hδ_u : 0 < δ_u := lt_min hδ_tr hδ_lp
  set R_u : ℕ := max (max R₂ R_tr) (max R_lp R_G)
  refine ⟨r, N, M_bd, X_val, G_mat, δ_u, R_u, hN1, hM_bd, hδ_u, fun R u a ω => (hXY_bd R u a ω).2, fun u hu R hR => ?_⟩
  haveI : IsProbabilityMeasure (hs.μ₀ R) := hs.μ₀_prob R
  have hR₂' : R₂ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR_tr' : R_tr ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR_lp' : R_lp ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR_G' : R_G ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hu_tr : u ∈ Set.Icc (u₀ - δ_tr) (u₀ + δ_tr) :=
    ⟨by linarith [hu.1, min_le_left δ_tr δ_lp], by linarith [hu.2, min_le_left δ_tr δ_lp]⟩
  have hu_lp : u ∈ Set.Icc (u₀ - δ_lp) (u₀ + δ_lp) :=
    ⟨by linarith [hu.1, min_le_right δ_tr δ_lp], by linarith [hu.2, min_le_right δ_tr δ_lp]⟩
  obtain ⟨hint_loc_sq, hL1_loc, hL2_loc⟩ := hLp u hu_lp R hR_lp'
  obtain ⟨hint_B_sq, _, _⟩ := hs.marginal_L2_integrable r R u hint_loc_sq
  obtain ⟨hint_B_abs, hL1_B⟩ := integral_abs_le_sqrt_integral_sq
    ((hs.ρ_B_meas r R u).sub measurable_const) hint_B_sq
  have hL1_B_le : (∫ ω, |hs.ρ_B r R u ω - 1| ∂(hs.μ₀ R)) ≤ ε ^ 2 / (16 * scale_N) := by
    have hsq : (∫ ω, (hs.ρ_B r R u ω - 1) ^ 2 ∂(hs.μ₀ R)) ≤ (ε ^ 2 / (16 * scale_N)) ^ 2 :=
      ((hs.marginal_L2_le r R u).1.trans hL2_loc).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact hL1_B.trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hL1_loc_le : (∫ ω, |hs.ρ_loc r R u ω - 1| ∂(hs.μ₀ R)) ≤ ε ^ 2 / (16 * scale_N) :=
    hL1_loc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL1_loc_le1 : (∫ ω, |hs.ρ_loc r R u ω - 1| ∂(hs.μ₀ R)) ≤ 1 :=
    hL1_loc.trans (min_le_left _ _)
  have hbilin : ∀ a b : Fin N,
      |(∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R)) -
       (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(hs.μ₀ R))| ≤
        5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N)) := by
    intro a b
    have hint_u : Integrable (fun ω => hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω)) (hs.μ₀ R) := by
      refine ((hint_B_abs.add (integrable_const (1 : ℝ))).const_mul (M_bd ^ 2)).mono'
        ((hs.ρ_B_meas r R u).mul ((hXY_meas R u b).2.mul (hXY_meas R u a).2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs.ρ_B_nonneg r R u ω), abs_mul]
      change hs.ρ_B r R u ω * (|X_val R u b ω| * |X_val R u a ω|) ≤ M_bd ^ 2 * (|hs.ρ_B r R u ω - 1| + 1)
      have h1 : |X_val R u b ω| * |X_val R u a ω| ≤ M_bd ^ 2 := by
        rw [sq]; exact mul_le_mul (hXY_bd R u b ω).2 (hXY_bd R u a ω).2 (abs_nonneg _) hM_bd.le
      have h2 : hs.ρ_B r R u ω ≤ |hs.ρ_B r R u ω - 1| + 1 := by linarith [le_abs_self (hs.ρ_B r R u ω - 1)]
      nlinarith [hs.ρ_B_nonneg r R u ω]
    have hint_0 : Integrable (fun ω => hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω)) (hs.μ₀ R) := by
      refine (integrable_const (M_bd ^ 2)).mono'
        ((hs.ρ_B_meas r R u₀).mul ((hXY_meas R u₀ b).2.mul (hXY_meas R u₀ a).2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [hs.ρ_B_at_u₀ r R ω, one_mul, Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hXY_bd R u₀ b ω).2 (hXY_bd R u₀ a ω).2 (abs_nonneg _) hM_bd.le
    rw [← integral_sub hint_u hint_0]
    have hpt_ba : ∀ ω, |hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) -
        hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω)| ≤
        M_bd * (hs.ρ_B r R u ω * |X_val R u b ω - X_val R u₀ b ω|) +
        M_bd * (hs.ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω|) +
        M_bd ^ 2 * |hs.ρ_B r R u ω - 1| := by
      intro ω
      rw [hs.ρ_B_at_u₀ r R ω, one_mul]
      have hsplit : hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) -
          X_val R u₀ b ω * X_val R u₀ a ω =
          hs.ρ_B r R u ω * ((X_val R u b ω - X_val R u₀ b ω) * X_val R u a ω) +
          hs.ρ_B r R u ω * (X_val R u₀ b ω * (X_val R u a ω - X_val R u₀ a ω)) +
          (hs.ρ_B r R u ω - 1) * (X_val R u₀ b ω * X_val R u₀ a ω) := by ring
      rw [hsplit]
      have h1 : |hs.ρ_B r R u ω * ((X_val R u b ω - X_val R u₀ b ω) * X_val R u a ω)| ≤
          M_bd * (hs.ρ_B r R u ω * |X_val R u b ω - X_val R u₀ b ω|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hs.ρ_B_nonneg r R u ω)]
        calc hs.ρ_B r R u ω * (|X_val R u b ω - X_val R u₀ b ω| * |X_val R u a ω|)
            ≤ hs.ρ_B r R u ω * (|X_val R u b ω - X_val R u₀ b ω| * M_bd) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hXY_bd R u a ω).2 (abs_nonneg _))
                (hs.ρ_B_nonneg r R u ω)
          _ = M_bd * (hs.ρ_B r R u ω * |X_val R u b ω - X_val R u₀ b ω|) := by ring
      have h2 : |hs.ρ_B r R u ω * (X_val R u₀ b ω * (X_val R u a ω - X_val R u₀ a ω))| ≤
          M_bd * (hs.ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hs.ρ_B_nonneg r R u ω)]
        calc hs.ρ_B r R u ω * (|X_val R u₀ b ω| * |X_val R u a ω - X_val R u₀ a ω|)
            ≤ hs.ρ_B r R u ω * (M_bd * |X_val R u a ω - X_val R u₀ a ω|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hXY_bd R u₀ b ω).2 (abs_nonneg _))
                (hs.ρ_B_nonneg r R u ω)
          _ = M_bd * (hs.ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω|) := by ring
      have h3 : |(hs.ρ_B r R u ω - 1) * (X_val R u₀ b ω * X_val R u₀ a ω)| ≤
          M_bd ^ 2 * |hs.ρ_B r R u ω - 1| := by
        rw [abs_mul, abs_mul]
        have hsq : |X_val R u₀ b ω| * |X_val R u₀ a ω| ≤ M_bd ^ 2 := by
          rw [sq]; exact mul_le_mul (hXY_bd R u₀ b ω).2 (hXY_bd R u₀ a ω).2 (abs_nonneg _) hM_bd.le
        nlinarith [abs_nonneg (hs.ρ_B r R u ω - 1)]
      calc _ ≤ |hs.ρ_B r R u ω * ((X_val R u b ω - X_val R u₀ b ω) * X_val R u a ω) +
              hs.ρ_B r R u ω * (X_val R u₀ b ω * (X_val R u a ω - X_val R u₀ a ω))| +
            |(hs.ρ_B r R u ω - 1) * (X_val R u₀ b ω * X_val R u₀ a ω)| := abs_add_le _ _
        _ ≤ _ := by
            have htri := abs_add_le (hs.ρ_B r R u ω * ((X_val R u b ω - X_val R u₀ b ω) * X_val R u a ω))
              (hs.ρ_B r R u ω * (X_val R u₀ b ω * (X_val R u a ω - X_val R u₀ a ω)))
            linarith
    have hint_diff_b : Integrable (fun ω => hs.ρ_B r R u ω * |X_val R u b ω - X_val R u₀ b ω|) (hs.μ₀ R) := by
      refine ((hint_B_abs.add (integrable_const (1 : ℝ))).const_mul (2 * M_bd)).mono'
        ((hs.ρ_B_meas r R u).mul (continuous_abs.measurable.comp ((hXY_meas R u b).2.sub (hXY_meas R u₀ b).2))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hs.ρ_B_nonneg r R u ω) (abs_nonneg _))]
      change hs.ρ_B r R u ω * |X_val R u b ω - X_val R u₀ b ω| ≤ (2 * M_bd) * (|hs.ρ_B r R u ω - 1| + 1)
      have h1 : |X_val R u b ω - X_val R u₀ b ω| ≤ 2 * M_bd :=
        (abs_sub _ _).trans (by linarith [(hXY_bd R u b ω).2, (hXY_bd R u₀ b ω).2])
      have h2 : hs.ρ_B r R u ω ≤ |hs.ρ_B r R u ω - 1| + 1 := by linarith [le_abs_self (hs.ρ_B r R u ω - 1)]
      nlinarith [hs.ρ_B_nonneg r R u ω]
    have hint_diff_a : Integrable (fun ω => hs.ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω|) (hs.μ₀ R) := by
      refine ((hint_B_abs.add (integrable_const (1 : ℝ))).const_mul (2 * M_bd)).mono'
        ((hs.ρ_B_meas r R u).mul (continuous_abs.measurable.comp ((hXY_meas R u a).2.sub (hXY_meas R u₀ a).2))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hs.ρ_B_nonneg r R u ω) (abs_nonneg _))]
      change hs.ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω| ≤ (2 * M_bd) * (|hs.ρ_B r R u ω - 1| + 1)
      have h1 : |X_val R u a ω - X_val R u₀ a ω| ≤ 2 * M_bd :=
        (abs_sub _ _).trans (by linarith [(hXY_bd R u a ω).2, (hXY_bd R u₀ a ω).2])
      have h2 : hs.ρ_B r R u ω ≤ |hs.ρ_B r R u ω - 1| + 1 := by linarith [le_abs_self (hs.ρ_B r R u ω - 1)]
      nlinarith [hs.ρ_B_nonneg r R u ω]
    calc |∫ ω, (hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) -
            hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω)) ∂(hs.μ₀ R)|
        ≤ ∫ ω, |hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) -
            hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω)| ∂(hs.μ₀ R) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun ω => hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) -
              hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω))
      _ ≤ M_bd * (∫ ω, hs.ρ_B r R u ω * |X_val R u b ω - X_val R u₀ b ω| ∂(hs.μ₀ R)) +
          M_bd * (∫ ω, hs.ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω| ∂(hs.μ₀ R)) +
          M_bd ^ 2 * (∫ ω, |hs.ρ_B r R u ω - 1| ∂(hs.μ₀ R)) := by
          have hint_rhs := ((hint_diff_b.const_mul M_bd).add (hint_diff_a.const_mul M_bd)).add
            (hint_B_abs.const_mul (M_bd ^ 2))
          calc _ ≤ ∫ ω, (M_bd * (hs.ρ_B r R u ω * |X_val R u b ω - X_val R u₀ b ω|) +
                M_bd * (hs.ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω|) +
                M_bd ^ 2 * |hs.ρ_B r R u ω - 1|) ∂(hs.μ₀ R) :=
              integral_mono (hint_u.sub hint_0).abs hint_rhs hpt_ba
            _ = _ := by
              rw [integral_add
                  (f := fun ω => M_bd * (hs.ρ_B r R u ω * |X_val R u b ω - X_val R u₀ b ω|) +
                    M_bd * (hs.ρ_B r R u ω * |X_val R u a ω - X_val R u₀ a ω|))
                  (g := fun ω => M_bd ^ 2 * |hs.ρ_B r R u ω - 1|)
                  ((hint_diff_b.const_mul M_bd).add (hint_diff_a.const_mul M_bd))
                  (hint_B_abs.const_mul (M_bd ^ 2)),
                integral_add (hint_diff_b.const_mul M_bd) (hint_diff_a.const_mul M_bd),
                integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ M_bd * (2 * M_bd * (∫ ω, |hs.ρ_loc r R u ω - 1| ∂(hs.μ₀ R))) +
          M_bd * (2 * M_bd * (∫ ω, |hs.ρ_loc r R u ω - 1| ∂(hs.μ₀ R))) +
          M_bd ^ 2 * (ε ^ 2 / (16 * scale_N)) := by
          have hb := hBayes R u b
          have ha := hBayes R u a
          nlinarith [hM_bd, hL1_B_le]
      _ ≤ 5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N)) := by nlinarith [hL1_loc_le]
  refine ⟨(hrem_exp R u).1, ?_⟩
  have hrem_u0_bd : remHSsq R u₀ ≤ ε ^ 2 / 8 := by
    have h1 := hR₂ R hR₂'
    have h2 : ((Real.sqrt hs.M₀ + 1) * δ_fr) ^ 2 = ε ^ 2 / 16 := by
      dsimp [δ_fr]
      have hne : Real.sqrt hs.M₀ + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  have htr_bd : |hs.hsNormSq_K R u - hs.hsNormSq_K R u₀| ≤ ε ^ 2 / 4 := htr u hu_tr R hR_tr'
  have hdiag_diff : |∑ a : Fin N, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R)) -
      ∑ a : Fin N, (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ a ω) ^ 2 ∂(hs.μ₀ R))| ≤
      (N : ℝ) * (5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N))) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ a : Fin N, ((∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R)) -
            (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ a ω) ^ 2 ∂(hs.μ₀ R)))|
        ≤ ∑ a : Fin N, |(∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R)) -
            (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ a ω) ^ 2 ∂(hs.μ₀ R))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin N, (5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N))) :=
          Finset.sum_le_sum fun a _ => by simpa [sq] using hbilin a a
      _ = (N : ℝ) * (5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N))) := by simp
  have hcross_diff : |∑ a : Fin N, ∑ b : Fin N,
        G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R)) -
      ∑ a : Fin N, ∑ b : Fin N,
        G_mat R u₀ a b * (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(hs.μ₀ R))| ≤
      (N : ℝ) ^ 2 * (15 * (M_bd ^ 2 + M_bd ^ 4 + 1) * (ε ^ 2 / (16 * scale_N))) := by
    rw [← Finset.sum_sub_distrib]
    have hterm_ab : ∀ a b : Fin N,
        |G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R)) -
         G_mat R u₀ a b * (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(hs.μ₀ R))| ≤
          15 * (M_bd ^ 2 + M_bd ^ 4 + 1) * (ε ^ 2 / (16 * scale_N)) := by
      intro a b
      set I_u : ℝ := ∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R)
      set I_0 : ℝ := ∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(hs.μ₀ R)
      have hI0_bd : |I_0| ≤ M_bd ^ 2 := by
        dsimp [I_0]
        calc |∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(hs.μ₀ R)|
            ≤ ∫ ω, |hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω)| ∂(hs.μ₀ R) := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun ω => hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω))
          _ ≤ ∫ _ω, M_bd ^ 2 ∂(hs.μ₀ R) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
              dsimp only
              rw [hs.ρ_B_at_u₀ r R ω, one_mul, abs_mul, sq]
              exact mul_le_mul (hXY_bd R u₀ b ω).2 (hXY_bd R u₀ a ω).2 (abs_nonneg _) hM_bd.le
          _ = M_bd ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hG_u_diff : |G_mat R u a b - (if a = b then 1 else 0)| ≤
          (M_bd ^ 2 + 1) * (ε ^ 2 / (16 * scale_N)) := by
        have h1 := herr_bd a b R u
        have h3 : err_G a b R ≤ ε ^ 2 / (16 * scale_N) := (hRG a b R hR_G').trans (min_le_right _ _)
        nlinarith [hL1_loc_le]
      have hG_0_diff : |G_mat R u₀ a b - (if a = b then 1 else 0)| ≤ ε ^ 2 / (16 * scale_N) := by
        have h1 := herr_bd a b R u₀
        have h0 : (∫ ω, |hs.ρ_loc r R u₀ ω - 1| ∂(hs.μ₀ R)) = 0 := by simp [hs.ρ_loc_at_u₀ r R]
        rw [h0, mul_zero, zero_add] at h1
        exact h1.trans ((hRG a b R hR_G').trans (min_le_right _ _))
      have hG_diff : |G_mat R u a b - G_mat R u₀ a b| ≤ (M_bd ^ 2 + 2) * (ε ^ 2 / (16 * scale_N)) := by
        have hsplit : G_mat R u a b - G_mat R u₀ a b =
            (G_mat R u a b - (if a = b then 1 else 0)) - (G_mat R u₀ a b - (if a = b then 1 else 0)) := by ring
        rw [hsplit]
        linarith [abs_sub (G_mat R u a b - (if a = b then 1 else 0)) (G_mat R u₀ a b - (if a = b then 1 else 0))]
      have hGu_bd : |G_mat R u a b| ≤ M_bd ^ 2 + 2 := by
        have h1 : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have h2 : |G_mat R u a b - (if a = b then 1 else 0)| ≤ M_bd ^ 2 + 1 := by
          have h3 := herr_bd a b R u
          have h4 : err_G a b R ≤ 1 := (hRG a b R hR_G').trans (min_le_left _ _)
          nlinarith [hL1_loc_le1]
        have htri := abs_sub_abs_le_abs_sub (G_mat R u a b) (if a = b then 1 else 0)
        linarith
      have hsplit : G_mat R u a b * I_u - G_mat R u₀ a b * I_0 =
          G_mat R u a b * (I_u - I_0) + (G_mat R u a b - G_mat R u₀ a b) * I_0 := by ring
      rw [hsplit]
      have hp1 : |G_mat R u a b * (I_u - I_0)| ≤
          (M_bd ^ 2 + 2) * (5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N))) := by
        rw [abs_mul]
        exact mul_le_mul hGu_bd (hbilin a b) (abs_nonneg _) (by positivity)
      have hp2 : |(G_mat R u a b - G_mat R u₀ a b) * I_0| ≤
          ((M_bd ^ 2 + 2) * (ε ^ 2 / (16 * scale_N))) * M_bd ^ 2 := by
        rw [abs_mul]
        exact mul_le_mul hG_diff hI0_bd (abs_nonneg _) (by positivity)
      have hsum := (abs_add_le _ _).trans (add_le_add hp1 hp2)
      have halg : (M_bd ^ 2 + 2) * (5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N))) +
          ((M_bd ^ 2 + 2) * (ε ^ 2 / (16 * scale_N))) * M_bd ^ 2 =
          (12 * M_bd ^ 2 + 6 * M_bd ^ 4) * (ε ^ 2 / (16 * scale_N)) := by ring
      rw [halg] at hsum
      refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith [sq_nonneg M_bd, sq_nonneg (M_bd ^ 2)]
    calc |∑ a : Fin N, ((∑ b : Fin N, G_mat R u a b * _) - (∑ b : Fin N, G_mat R u₀ a b * _))|
        ≤ ∑ a : Fin N, |(∑ b : Fin N, G_mat R u a b * _) - (∑ b : Fin N, G_mat R u₀ a b * _)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin N, ((N : ℝ) * (15 * (M_bd ^ 2 + M_bd ^ 4 + 1) * (ε ^ 2 / (16 * scale_N)))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          calc |∑ b : Fin N, _| ≤ ∑ b : Fin N, |_| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _b : Fin N, (15 * (M_bd ^ 2 + M_bd ^ 4 + 1) * (ε ^ 2 / (16 * scale_N))) :=
                Finset.sum_le_sum fun b _ => hterm_ab a b
            _ = _ := by simp
      _ = (N : ℝ) ^ 2 * (15 * (M_bd ^ 2 + M_bd ^ 4 + 1) * (ε ^ 2 / (16 * scale_N))) := by
          simp [sq, mul_assoc]
  -- Assemble `remHSsq R u ≤ remHSsq R u₀ + |remHSsq R u - remHSsq R u₀| ≤ ε^2 / 8 + ε^2 / 4 + ε^2 / 8 ≤ ε^2`
  have hrem_diff : |remHSsq R u - remHSsq R u₀| ≤ ε ^ 2 / 2 := by
    rw [(hrem_exp R u).2, (hrem_exp R u₀).2]
    have hsplit : (hs.hsNormSq_K R u - 2 * ∑ a : Fin N, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R)) +
        ∑ a : Fin N, ∑ b : Fin N, G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R))) -
      (hs.hsNormSq_K R u₀ - 2 * ∑ a : Fin N, (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ a ω) ^ 2 ∂(hs.μ₀ R)) +
        ∑ a : Fin N, ∑ b : Fin N, G_mat R u₀ a b * (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(hs.μ₀ R))) =
      (hs.hsNormSq_K R u - hs.hsNormSq_K R u₀) -
      2 * ((∑ a : Fin N, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R))) -
           (∑ a : Fin N, (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ a ω) ^ 2 ∂(hs.μ₀ R)))) +
      ((∑ a : Fin N, ∑ b : Fin N, G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R))) -
       (∑ a : Fin N, ∑ b : Fin N, G_mat R u₀ a b * (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(hs.μ₀ R)))) := by ring
    rw [hsplit]
    have hsmall : 2 * ((N : ℝ) * (5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N)))) +
        (N : ℝ) ^ 2 * (15 * (M_bd ^ 2 + M_bd ^ 4 + 1) * (ε ^ 2 / (16 * scale_N))) ≤ ε ^ 2 / 4 := by
      have hfactor : 2 * ((N : ℝ) * (5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N)))) +
          (N : ℝ) ^ 2 * (15 * (M_bd ^ 2 + M_bd ^ 4 + 1) * (ε ^ 2 / (16 * scale_N))) ≤
          scale_N * (ε ^ 2 / (16 * scale_N)) := by
        have hcoeff : 10 * (N : ℝ) * M_bd ^ 2 + 15 * (N : ℝ) ^ 2 * (M_bd ^ 2 + M_bd ^ 4 + 1) ≤ scale_N := by
          dsimp [scale_N]; nlinarith [sq_nonneg M_bd, sq_nonneg (M_bd ^ 2), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        have hrew : 2 * ((N : ℝ) * (5 * M_bd ^ 2 * (ε ^ 2 / (16 * scale_N)))) +
            (N : ℝ) ^ 2 * (15 * (M_bd ^ 2 + M_bd ^ 4 + 1) * (ε ^ 2 / (16 * scale_N))) =
            (10 * (N : ℝ) * M_bd ^ 2 + 15 * (N : ℝ) ^ 2 * (M_bd ^ 2 + M_bd ^ 4 + 1)) * (ε ^ 2 / (16 * scale_N)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have hsimp : scale_N * (ε ^ 2 / (16 * scale_N)) = ε ^ 2 / 16 := by field_simp [hscale_pos.ne']
      have hnn : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith
    have htri1 := abs_add_le ((hs.hsNormSq_K R u - hs.hsNormSq_K R u₀) -
      2 * ((∑ a : Fin N, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R))) -
           (∑ a : Fin N, (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ a ω) ^ 2 ∂(hs.μ₀ R)))))
      ((∑ a : Fin N, ∑ b : Fin N, G_mat R u a b * (∫ ω, hs.ρ_B r R u ω * (X_val R u b ω * X_val R u a ω) ∂(hs.μ₀ R))) -
       (∑ a : Fin N, ∑ b : Fin N, G_mat R u₀ a b * (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ b ω * X_val R u₀ a ω) ∂(hs.μ₀ R))))
    have htri2 := abs_sub (hs.hsNormSq_K R u - hs.hsNormSq_K R u₀)
      (2 * ((∑ a : Fin N, (∫ ω, hs.ρ_B r R u ω * (X_val R u a ω) ^ 2 ∂(hs.μ₀ R))) -
            (∑ a : Fin N, (∫ ω, hs.ρ_B r R u₀ ω * (X_val R u₀ a ω) ^ 2 ∂(hs.μ₀ R)))))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
    linarith
  have hnn : 0 ≤ ε ^ 2 := sq_nonneg ε
  linarith [(abs_le.mp hrem_diff).2]

/-! ### Part 3: Variational Gram-Matrix Eigenvalue Bounds and Fejér Kernel Identification -/

/-- Orthogonal unit vector in a 2D subspace spanned by orthonormal `φ₁, φ₂`: for any `w : 𝔥`,
there exist `α, β : ℂ` with `‖α • φ₁ + β • φ₂‖ = 1` and `⟨w, α • φ₁ + β • φ₂⟩ = 0`. -/
private lemma exists_unit_orth_in_span2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    {φ₁ φ₂ : 𝔥} (h1 : ‖φ₁‖ = 1) (h2 : ‖φ₂‖ = 1) (horth : @inner ℂ _ _ φ₁ φ₂ = 0) (w : 𝔥) :
    ∃ α β : ℂ, ‖α • φ₁ + β • φ₂‖ = 1 ∧ @inner ℂ _ _ w (α • φ₁ + β • φ₂) = 0 := by
  have hnorm_lin : ∀ a b : ℂ, ‖a • φ₁ + b • φ₂‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    intro a b
    have hinner : @inner ℂ _ _ (a • φ₁ + b • φ₂) (a • φ₁ + b • φ₂) =
        ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
      have horth2 : @inner ℂ _ _ φ₂ φ₁ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      have h11 : @inner ℂ _ _ φ₁ φ₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; simp
      have h22 : @inner ℂ _ _ φ₂ φ₂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h2]; simp
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        h11, h22, horth, horth2, mul_zero, mul_one, add_zero, zero_add]
      rw [Complex.mul_conj', Complex.mul_conj']
      push_cast; ring
    have hself : @inner ℂ _ _ (a • φ₁ + b • φ₂) (a • φ₁ + b • φ₂) =
        ((‖a • φ₁ + b • φ₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    exact Complex.ofReal_injective (hself.symm.trans hinner)
  set s : ℂ := @inner ℂ _ _ w φ₁
  set t : ℂ := @inner ℂ _ _ w φ₂
  by_cases hs : s = 0
  · refine ⟨1, 0, ?_, ?_⟩
    · simp [h1]
    · simp [inner_add_right, inner_smul_right, hs, s]
  · set R : ℝ := Real.sqrt (‖s‖ ^ 2 + ‖t‖ ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    set α : ℂ := -t / (R : ℂ)
    set β : ℂ := s / (R : ℂ)
    refine ⟨α, β, ?_, ?_⟩
    · have hsq : ‖α • φ₁ + β • φ₂‖ ^ 2 = 1 := by
        rw [hnorm_lin]
        dsimp [α, β]
        rw [norm_div, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
          div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]
        rw [add_comm, div_self (by positivity)]
      nlinarith [norm_nonneg (α • φ₁ + β • φ₂)]
    · rw [inner_add_right, inner_smul_right, inner_smul_right]
      change α * s + β * t = 0
      dsimp [α, β]; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']; ring

/-- **Variational Courant–Fischer lower bound for Gram matrices:**
If `v : Fin N → 𝔥` (`1 ≤ N`), `φ₁, φ₂` are orthonormal in `𝔥`, and every unit vector `ψ` in
`span {φ₁, φ₂}` satisfies `c₁ ≤ ∑ a : Fin N, ‖⟨ψ, v a⟩‖²` (`c₁ > 0`), then the Gram matrix
`G a b = ⟨v a, v b⟩` satisfies `c₁ ≤ secondEigenvalue G`. -/
lemma secondEigenvalue_gram_ge {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    {N : ℕ} (hN : 1 ≤ N) {φ₁ φ₂ : 𝔥} (h1 : ‖φ₁‖ = 1) (h2 : ‖φ₂‖ = 1) (horth : @inner ℂ _ _ φ₁ φ₂ = 0)
    (v : Fin N → 𝔥) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlb : ∀ ψ : 𝔥, (∃ α β : ℂ, ψ = α • φ₁ + β • φ₂) → ‖ψ‖ = 1 →
      c₁ ≤ ∑ a : Fin N, ‖@inner ℂ _ _ ψ (v a)‖ ^ 2) :
    c₁ ≤ secondEigenvalue (fun a b : Fin N => @inner ℂ _ _ (v a) (v b)) := by
  let G : Matrix (Fin N) (Fin N) ℂ := fun a b => @inner ℂ _ _ (v a) (v b)
  -- First show `2 ≤ N` (cannot have `N = 1`)
  have hN_gt1 : ¬ N ≤ 1 := by
    intro hle
    have hN1 : N = 1 := le_antisymm hle hN
    subst hN1
    obtain ⟨α, β, hnorm, horth0⟩ := exists_unit_orth_in_span2 h1 h2 horth (v 0)
    have hbd := hlb (α • φ₁ + β • φ₂) ⟨α, β, rfl⟩ hnorm
    have h0 : @inner ℂ _ _ (α • φ₁ + β • φ₂) (v 0) = 0 := by
      rw [← inner_conj_symm, horth0, map_zero]
    simp [h0] at hbd
    linarith
  unfold secondEigenvalue
  rw [if_neg hN_gt1]
  -- Nonemptiness of the upper-bound set `S`
  have hS_ne : {r : ℝ | ∃ u : EuclideanSpace ℂ (Fin N),
      ∀ x : EuclideanSpace ℂ (Fin N), ‖x‖ = 1 → @inner ℂ _ _ u x = 0 →
        (@inner ℂ _ _ x (Matrix.toEuclideanLin G x)).re ≤ r}.Nonempty := by
    refine ⟨∑ a : Fin N, ∑ b : Fin N, ‖G a b‖, 0, fun x hx _ => ?_⟩
    have hre_le : (@inner ℂ _ _ x (Matrix.toEuclideanLin G x)).re ≤
        ‖@inner ℂ _ _ x (Matrix.toEuclideanLin G x)‖ := Complex.re_le_norm _
    have hexp : @inner ℂ _ _ x (Matrix.toEuclideanLin G x) =
        ∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * G a b * x b := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RCLike.inner_apply, mul_comm]
      change starRingEnd ℂ (x a) * (G.mulVec x a) = _
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hexp]
    refine (Complex.re_le_norm _).trans ?_
    calc ‖∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * G a b * x b‖
        ≤ ∑ a : Fin N, ‖∑ b : Fin N, starRingEnd ℂ (x a) * G a b * x b‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖starRingEnd ℂ (x a) * G a b * x b‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖G a b‖ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
          have hxa : ‖x a‖ ≤ 1 := (PiLp.norm_apply_le x a).trans hx.le
          have hxb : ‖x b‖ ≤ 1 := (PiLp.norm_apply_le x b).trans hx.le
          calc ‖x a‖ * ‖G a b‖ * ‖x b‖
              ≤ 1 * ‖G a b‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hxa (norm_nonneg _)) hxb
                (norm_nonneg _) (by positivity)
            _ = ‖G a b‖ := by ring
  refine le_csInf hS_ne ?_
  rintro r ⟨u, hu⟩
  -- Construct unit `ψ ∈ span{φ₁, φ₂}` orthogonal to `w_u := ∑ a, u a • v a`
  set w_u : 𝔥 := ∑ a : Fin N, u a • v a
  obtain ⟨α, β, hψ_norm, hψ_orth⟩ := exists_unit_orth_in_span2 h1 h2 horth w_u
  set ψ : 𝔥 := α • φ₁ + β • φ₂
  let x_raw : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun a : Fin N => @inner ℂ _ _ (v a) ψ)
  have hx_orth : @inner ℂ _ _ u x_raw = 0 := by
    rw [PiLp.inner_apply]
    have hsum : ∑ a : Fin N, starRingEnd ℂ (u a) * @inner ℂ _ _ (v a) ψ = @inner ℂ _ _ w_u ψ := by
      dsimp [w_u]; rw [sum_inner]
      refine Finset.sum_congr rfl fun a _ => by rw [inner_smul_left]
    have heq : ∑ a : Fin N, @inner ℂ _ _ (u a) (x_raw a) =
        ∑ a : Fin N, starRingEnd ℂ (u a) * @inner ℂ _ _ (v a) ψ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RCLike.inner_apply, mul_comm]
    rw [heq, hsum, hψ_orth]
  have hx_norm_sq : ‖x_raw‖ ^ 2 = ∑ a : Fin N, ‖@inner ℂ _ _ ψ (v a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ‖@inner ℂ _ _ (v a) ψ‖ ^ 2 = ‖@inner ℂ _ _ ψ (v a)‖ ^ 2
    rw [← inner_conj_symm, Complex.norm_conj]
  have hx_ge : c₁ ≤ ‖x_raw‖ ^ 2 := by rw [hx_norm_sq]; exact hlb ψ ⟨α, β, rfl⟩ hψ_norm
  have hx_pos : 0 < ‖x_raw‖ := by nlinarith [norm_nonneg x_raw]
  let c_inv : ℂ := ((‖x_raw‖⁻¹ : ℝ) : ℂ)
  set x : EuclideanSpace ℂ (Fin N) := c_inv • x_raw
  have hx_unit : ‖x‖ = 1 := by
    dsimp [x]
    rw [norm_smul]
    have hc_norm : ‖c_inv‖ = ‖x_raw‖⁻¹ := by
      dsimp [c_inv]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
    rw [hc_norm, inv_mul_cancel₀ hx_pos.ne']
  have hx_orth' : @inner ℂ _ _ u x = 0 := by
    dsimp [x]; rw [inner_smul_right, hx_orth, mul_zero]
  -- Compute `⟨x_raw, G x_raw⟩ = ‖∑ a, x_raw a • v a‖^2 ≥ ‖x_raw‖^4`
  set w_x : 𝔥 := ∑ a : Fin N, x_raw a • v a
  have hGx_eq : (@inner ℂ _ _ x_raw (Matrix.toEuclideanLin G x_raw)).re = ‖w_x‖ ^ 2 := by
    have h1 : @inner ℂ _ _ x_raw (Matrix.toEuclideanLin G x_raw) = @inner ℂ _ _ w_x w_x := by
      rw [PiLp.inner_apply]
      dsimp [w_x]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum, mul_comm]
      change starRingEnd ℂ (x_raw a) * (G.mulVec x_raw a) = _
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right]; dsimp [G]; ring
    rw [h1, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hcs : ‖x_raw‖ ^ 2 ≤ ‖w_x‖ := by
    have hinner_ψ : @inner ℂ _ _ ψ w_x = ((‖x_raw‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [w_x]; rw [inner_sum, hx_norm_sq]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_smul_right]
      change @inner ℂ _ _ (v a) ψ * @inner ℂ _ _ ψ (v a) = (‖@inner ℂ _ _ ψ (v a)‖ : ℂ) ^ 2
      rw [← inner_conj_symm, Complex.conj_mul']
    have h1 : ‖x_raw‖ ^ 2 = ‖@inner ℂ _ _ ψ w_x‖ := by
      rw [hinner_ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h2 : ‖@inner ℂ _ _ ψ w_x‖ ≤ ‖ψ‖ * ‖w_x‖ := norm_inner_le_norm ψ w_x
    rw [hψ_norm, one_mul] at h2
    linarith
  have hGx_unit : (@inner ℂ _ _ x (Matrix.toEuclideanLin G x)).re = ‖w_x‖ ^ 2 / ‖x_raw‖ ^ 2 := by
    dsimp [x]
    rw [map_smul, inner_smul_left, inner_smul_right]
    have hconj : starRingEnd ℂ c_inv = c_inv := Complex.conj_ofReal _
    rw [hconj]
    have hmul : (c_inv * (c_inv * @inner ℂ _ _ x_raw (Matrix.toEuclideanLin G x_raw))).re =
        (‖x_raw‖⁻¹) ^ 2 * (@inner ℂ _ _ x_raw (Matrix.toEuclideanLin G x_raw)).re := by
      dsimp [c_inv]
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, sq]
    rw [hmul, hGx_eq, inv_pow, div_eq_inv_mul]
  have hle_r := hu x hx_unit hx_orth'
  rw [hGx_unit] at hle_r
  have hsq_ge : ‖x_raw‖ ^ 2 ≤ ‖w_x‖ ^ 2 / ‖x_raw‖ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hx_pos)]
    have := pow_le_pow_left₀ (sq_nonneg _) hcs 2
    linarith
  linarith

/-- Rank-1 Gram matrices have `secondEigenvalue G ≤ 0`. -/
lemma secondEigenvalue_rank_one_le_zero {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    {N : ℕ} (v : Fin N → 𝔥) (e₀ : 𝔥) (coeff : Fin N → ℂ) (hv : ∀ a : Fin N, v a = coeff a • e₀) :
    secondEigenvalue (fun a b : Fin N => @inner ℂ _ _ (v a) (v b)) ≤ 0 := by
  let G : Matrix (Fin N) (Fin N) ℂ := fun a b => @inner ℂ _ _ (v a) (v b)
  unfold secondEigenvalue
  split_ifs with hN
  · exact le_rfl
  · -- Bounded below by `-∑ a b, ‖G a b‖`
    have hbdd : BddBelow {r : ℝ | ∃ u : EuclideanSpace ℂ (Fin N),
        ∀ x : EuclideanSpace ℂ (Fin N), ‖x‖ = 1 → @inner ℂ _ _ u x = 0 →
          (@inner ℂ _ _ x (Matrix.toEuclideanLin G x)).re ≤ r} := by
      refine ⟨-(∑ a : Fin N, ∑ b : Fin N, ‖G a b‖), ?_⟩
      rintro r ⟨u, hu⟩
      -- Pick ANY unit `x ⊥ u` (exists since `N ≥ 2`!)
      have hN2 : 2 ≤ N := by omega
      let e1 : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
      let e2 : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨1, by omega⟩ 1
      have he1 : ‖e1‖ = 1 := by simp [e1]
      have he2 : ‖e2‖ = 1 := by simp [e2]
      have he12 : @inner ℂ _ _ e1 e2 = 0 := by
        dsimp [e1, e2]; rw [EuclideanSpace.inner_single_left]; simp
      obtain ⟨α, β, hx_norm, hx_orth⟩ := exists_unit_orth_in_span2 he1 he2 he12 u
      set x := α • e1 + β • e2
      have hle_r := hu x hx_norm hx_orth
      have hneg_le : -(∑ a : Fin N, ∑ b : Fin N, ‖G a b‖) ≤
          (@inner ℂ _ _ x (Matrix.toEuclideanLin G x)).re := by
        have habs : |(@inner ℂ _ _ x (Matrix.toEuclideanLin G x)).re| ≤
            ∑ a : Fin N, ∑ b : Fin N, ‖G a b‖ := by
          refine (Complex.abs_re_le_norm _).trans ?_
          have hexp : @inner ℂ _ _ x (Matrix.toEuclideanLin G x) =
              ∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * G a b * x b := by
            rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [RCLike.inner_apply, mul_comm]
            change starRingEnd ℂ (x a) * (G.mulVec x a) = _
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hexp]
          calc ‖∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * G a b * x b‖
              ≤ ∑ a : Fin N, ∑ b : Fin N, ‖starRingEnd ℂ (x a) * G a b * x b‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
            _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖G a b‖ := by
                refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
                rw [norm_mul, norm_mul, Complex.norm_conj]
                have hxa : ‖x a‖ ≤ 1 := (PiLp.norm_apply_le x a).trans hx_norm.le
                have hxb : ‖x b‖ ≤ 1 := (PiLp.norm_apply_le x b).trans hx_norm.le
                calc ‖x a‖ * ‖G a b‖ * ‖x b‖
                    ≤ 1 * ‖G a b‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hxa (norm_nonneg _)) hxb
                      (norm_nonneg _) (by positivity)
                  _ = ‖G a b‖ := by ring
        linarith [(abs_le.mp habs).1]
      linarith
    refine csInf_le hbdd ?_
    -- Take `u a = starRingEnd ℂ (coeff a)`: then `⟨u, x⟩ = 0 → ∑ b, coeff b * x b = 0 → ⟨x, G x⟩ = 0`!
    refine ⟨WithLp.toLp 2 (fun a : Fin N => starRingEnd ℂ (coeff a)), fun x _ hx_orth => ?_⟩
    have hsum0 : ∑ b : Fin N, coeff b * x b = 0 := by
      rw [PiLp.inner_apply] at hx_orth
      have heq : ∑ b : Fin N, @inner ℂ _ _ (starRingEnd ℂ (coeff b)) (x b) =
          ∑ b : Fin N, coeff b * x b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      exact heq.symm.trans hx_orth
    have hGx0 : @inner ℂ _ _ x (Matrix.toEuclideanLin G x) = 0 := by
      rw [PiLp.inner_apply]
      have hterm : ∀ a : Fin N,
          @inner ℂ _ _ (x a) (Matrix.toEuclideanLin G x a) = 0 := by
        intro a
        rw [RCLike.inner_apply, mul_comm]
        change starRingEnd ℂ (x a) * (G.mulVec x a) = 0
        rw [Matrix.mulVec, dotProduct]
        have hrow : ∑ b : Fin N, G a b * x b =
            (starRingEnd ℂ (coeff a) * @inner ℂ _ _ e₀ e₀) * (∑ b : Fin N, coeff b * x b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp [G]; rw [hv a, hv b, inner_smul_left, inner_smul_right]; ring
        rw [hrow, hsum0, mul_zero, mul_zero]
      exact Finset.sum_eq_zero fun a _ => hterm a
    rw [hGx0]; simp

/-- Entrywise Lipschitz continuity of `secondEigenvalue`: if `‖G₁ a b - G₂ a b‖ ≤ η` for all `a, b`,
then `|secondEigenvalue G₁ - secondEigenvalue G₂| ≤ N * η`. -/
lemma secondEigenvalue_lip {N : ℕ} (G₁ G₂ : Matrix (Fin N) (Fin N) ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hclose : ∀ a b : Fin N, ‖G₁ a b - G₂ a b‖ ≤ η) :
    |secondEigenvalue G₁ - secondEigenvalue G₂| ≤ (N : ℝ) * η := by
  have hone_side : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
      (∀ a b : Fin N, ‖A a b - B a b‖ ≤ η) →
      secondEigenvalue A ≤ secondEigenvalue B + (N : ℝ) * η := by
    intro A B hAB
    unfold secondEigenvalue
    split_ifs with hN
    · nlinarith
    · have hS_bdd : BddBelow {r : ℝ | ∃ u : EuclideanSpace ℂ (Fin N),
          ∀ x : EuclideanSpace ℂ (Fin N), ‖x‖ = 1 → @inner ℂ _ _ u x = 0 →
            (@inner ℂ _ _ x (Matrix.toEuclideanLin A x)).re ≤ r} := by
        refine ⟨-(∑ a : Fin N, ∑ b : Fin N, ‖A a b‖), ?_⟩
        rintro r ⟨u, hu⟩
        have hN2 : 2 ≤ N := by omega
        let e1 : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
        let e2 : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨1, by omega⟩ 1
        have he1 : ‖e1‖ = 1 := by simp [e1]
        have he2 : ‖e2‖ = 1 := by simp [e2]
        have he12 : @inner ℂ _ _ e1 e2 = 0 := by
          dsimp [e1, e2]; rw [EuclideanSpace.inner_single_left]; simp
        obtain ⟨α, β, hx_norm, hx_orth⟩ := exists_unit_orth_in_span2 he1 he2 he12 u
        set x := α • e1 + β • e2
        have hle_r := hu x hx_norm hx_orth
        have habs : |(@inner ℂ _ _ x (Matrix.toEuclideanLin A x)).re| ≤
            ∑ a : Fin N, ∑ b : Fin N, ‖A a b‖ := by
          refine (Complex.abs_re_le_norm _).trans ?_
          have hexp : @inner ℂ _ _ x (Matrix.toEuclideanLin A x) =
              ∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * A a b * x b := by
            rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [RCLike.inner_apply, mul_comm]
            change starRingEnd ℂ (x a) * (A.mulVec x a) = _
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hexp]
          calc ‖∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * A a b * x b‖
              ≤ ∑ a : Fin N, ∑ b : Fin N, ‖starRingEnd ℂ (x a) * A a b * x b‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
            _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖A a b‖ := by
                refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
                rw [norm_mul, norm_mul, Complex.norm_conj]
                have hxa : ‖x a‖ ≤ 1 := (PiLp.norm_apply_le x a).trans hx_norm.le
                have hxb : ‖x b‖ ≤ 1 := (PiLp.norm_apply_le x b).trans hx_norm.le
                calc ‖x a‖ * ‖A a b‖ * ‖x b‖
                    ≤ 1 * ‖A a b‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hxa (norm_nonneg _)) hxb
                      (norm_nonneg _) (by positivity)
                  _ = ‖A a b‖ := by ring
        linarith [(abs_le.mp habs).1]
      have hSB_ne : {r : ℝ | ∃ u : EuclideanSpace ℂ (Fin N),
          ∀ x : EuclideanSpace ℂ (Fin N), ‖x‖ = 1 → @inner ℂ _ _ u x = 0 →
            (@inner ℂ _ _ x (Matrix.toEuclideanLin B x)).re ≤ r}.Nonempty := by
        refine ⟨∑ a : Fin N, ∑ b : Fin N, ‖B a b‖, 0, fun x hx _ => ?_⟩
        refine (Complex.re_le_norm _).trans ?_
        have hexp : @inner ℂ _ _ x (Matrix.toEuclideanLin B x) =
            ∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * B a b * x b := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [RCLike.inner_apply, mul_comm]
          change starRingEnd ℂ (x a) * (B.mulVec x a) = _
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hexp]
        calc ‖∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * B a b * x b‖
            ≤ ∑ a : Fin N, ∑ b : Fin N, ‖starRingEnd ℂ (x a) * B a b * x b‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
          _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖B a b‖ := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_conj]
              have hxa : ‖x a‖ ≤ 1 := (PiLp.norm_apply_le x a).trans hx.le
              have hxb : ‖x b‖ ≤ 1 := (PiLp.norm_apply_le x b).trans hx.le
              calc ‖x a‖ * ‖B a b‖ * ‖x b‖
                  ≤ 1 * ‖B a b‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hxa (norm_nonneg _)) hxb
                    (norm_nonneg _) (by positivity)
                _ = ‖B a b‖ := by ring
      rw [← sub_le_iff_le_add]
      refine le_csInf hSB_ne ?_
      rintro r ⟨u, hu⟩
      rw [sub_le_iff_le_add]
      refine csInf_le hS_bdd ⟨u, fun x hx hx_orth => ?_⟩
      have hdiff : (@inner ℂ _ _ x (Matrix.toEuclideanLin A x)).re -
          (@inner ℂ _ _ x (Matrix.toEuclideanLin B x)).re ≤ (N : ℝ) * η := by
        have hsub : @inner ℂ _ _ x (Matrix.toEuclideanLin A x) -
            @inner ℂ _ _ x (Matrix.toEuclideanLin B x) =
            ∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * (A a b - B a b) * x b := by
          rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [RCLike.inner_apply, RCLike.inner_apply,
            mul_comm _ (starRingEnd ℂ (x a)), mul_comm _ (starRingEnd ℂ (x a))]
          change starRingEnd ℂ (x a) * (A.mulVec x a) - starRingEnd ℂ (x a) * (B.mulVec x a) = _
          rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [← Complex.sub_re]
        refine (Complex.re_le_norm _).trans ?_
        rw [hsub]
        have hcs : (∑ a : Fin N, ‖x a‖) ^ 2 ≤ (N : ℝ) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun a => ‖x a‖)
          have hsq : ∑ a : Fin N, ‖x a‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
          simpa [hsq] using h1
        calc ‖∑ a : Fin N, ∑ b : Fin N, starRingEnd ℂ (x a) * (A a b - B a b) * x b‖
            ≤ ∑ a : Fin N, ∑ b : Fin N, ‖starRingEnd ℂ (x a) * (A a b - B a b) * x b‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
          _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖x a‖ * η * ‖x b‖ := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_conj]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAB a b) (norm_nonneg _)) (norm_nonneg _)
          _ = η * (∑ a : Fin N, ‖x a‖) ^ 2 := by
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
          _ ≤ η * (N : ℝ) := mul_le_mul_of_nonneg_left hcs hη
          _ = (N : ℝ) * η := mul_comm _ _
      linarith [hu x hx hx_orth]
  rw [abs_le]
  constructor
  · have := hone_side G₂ G₁ (fun a b => by rw [norm_sub_rev]; exact hclose a b)
    linarith
  · have := hone_side G₁ G₂ hclose
    linarith

/-! ### Part 4: Explicit 1D/dD Fejér Kernel Identification for Fourier Pairing -/

/-- Explicit 1D Fejér tent `tent1D M x = (1 / (2 π)) * max 0 (1 - |x| / M)` and its nonnegative
integrable Fourier transform `fejer1D M t = (1 / (π M)) * (1 - cos (M t)) / t^2` (`M / (2 π)` at `0`). -/
private noncomputable def tent1D (M : ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * max 0 (1 - |x| / M)

private lemma tent1D_continuous {M : ℝ} (_hM : 0 < M) : Continuous (tent1D M) := by
  unfold tent1D; fun_prop

private noncomputable def fejer1D (M : ℝ) (t : ℝ) : ℝ :=
  if t = 0 then M / (2 * Real.pi) else (1 / (Real.pi * M)) * ((1 - Real.cos (M * t)) / t ^ 2)

private lemma fejer1D_nonneg {M : ℝ} (hM : 0 < M) (t : ℝ) : 0 ≤ fejer1D M t := by
  unfold fejer1D
  split_ifs
  · positivity
  · have h1 : 0 ≤ 1 - Real.cos (M * t) := by linarith [Real.cos_le_one (M * t)]
    exact mul_nonneg (by positivity) (div_nonneg h1 (sq_nonneg t))

private lemma fejer1D_eq_fourier {M : ℝ} (hM : 0 < M) (t : ℝ) :
    (fejer1D M t : ℂ) = ∫ x : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ) := by
  -- Supported on `[-M, M]`
  have hsupp : ∀ x : ℝ, x ∉ Set.Icc (-M) M → tent1D M x = 0 := by
    intro x hx; unfold tent1D
    have hge : M ≤ |x| := by
      rw [Set.mem_Icc, not_and_or] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have : 1 - |x| / M ≤ 0 := by linarith [(one_le_div hM).mpr hge]
    rw [max_eq_left this, mul_zero]
  have hint_eq : (∫ x : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ)) =
      ∫ x in (-M)..M, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ) := by
    rw [intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-M) M) (fun x hx => by
      by_cases hneg : x = -M
      · subst hneg; simp [tent1D, abs_of_neg (by linarith : -M < 0), div_self hM.ne']
      · have hnot : x ∉ Set.Icc (-M) M := fun h => hx ⟨lt_of_le_of_ne h.1 (Ne.symm hneg), h.2⟩
        simp [hsupp x hnot])]
  rw [hint_eq]
  have hcont_int : Continuous (fun x : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ)) :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))).mul
      (Complex.continuous_ofReal.comp (tent1D_continuous hM))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -M) (b := 0) (c := M)
    (f := fun x : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ))
    (hcont_int.intervalIntegrable (-M) 0) (hcont_int.intervalIntegrable 0 M)
  rw [← hsplit]
  by_cases ht : t = 0
  · subst ht
    unfold fejer1D; rw [if_pos rfl]
    have hL : (∫ x in (-M)..0, Complex.exp (Complex.I * (((0 : ℝ) * x : ℝ) : ℂ)) * (tent1D M x : ℂ)) =
        ((M / (4 * Real.pi) : ℝ) : ℂ) := by
      have heq : ∀ x ∈ Set.uIcc (-M) 0,
          Complex.exp (Complex.I * (((0 : ℝ) * x : ℝ) : ℂ)) * (tent1D M x : ℂ) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * (1 + (x : ℂ) / (M : ℂ)) := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, tent1D]
        rw [abs_of_nonpos hx.2, max_eq_right (by
          have h1 : -x / M ≤ 1 := (div_le_one hM).mpr (by linarith [hx.1])
          rw [neg_div] at h1
          rw [neg_div, sub_neg_eq_add]
          linarith)]
        push_cast; ring
      rw [intervalIntegral.integral_congr heq]
      have hderiv : ∀ x ∈ Set.uIcc (-M) 0,
          HasDerivAt (fun y : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((y : ℂ) + (y : ℂ) ^ 2 / (2 * (M : ℂ))))
            (((1 / (2 * Real.pi) : ℝ) : ℂ) * (1 + (x : ℂ) / (M : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
          simpa using h1.fun_pow 2
        have h3 := (h1.fun_add (h2.div_const (2 * (M : ℂ)))).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
        convert h3 using 1
        have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
        field_simp [hMC]
      have hcL : Continuous (fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * (1 + (x : ℂ) / (M : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcL.intervalIntegrable (-M) 0)]
      have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hMC, hpiC]; ring
    have hR : (∫ x in (0 : ℝ)..M, Complex.exp (Complex.I * (((0 : ℝ) * x : ℝ) : ℂ)) * (tent1D M x : ℂ)) =
        ((M / (4 * Real.pi) : ℝ) : ℂ) := by
      have heq : ∀ x ∈ Set.uIcc 0 M,
          Complex.exp (Complex.I * (((0 : ℝ) * x : ℝ) : ℂ)) * (tent1D M x : ℂ) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * (1 - (x : ℂ) / (M : ℂ)) := by
        intro x hx
        rw [Set.uIcc_of_le hM.le] at hx
        simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, tent1D]
        rw [abs_of_nonneg hx.1, max_eq_right (by linarith [(div_le_one hM).mpr hx.2])]
        push_cast; ring
      rw [intervalIntegral.integral_congr heq]
      have hderiv : ∀ x ∈ Set.uIcc 0 M,
          HasDerivAt (fun y : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((y : ℂ) - (y : ℂ) ^ 2 / (2 * (M : ℂ))))
            (((1 / (2 * Real.pi) : ℝ) : ℂ) * (1 - (x : ℂ) / (M : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
          simpa using h1.fun_pow 2
        have h3 := (h1.fun_sub (h2.div_const (2 * (M : ℂ)))).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
        convert h3 using 1
        have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
        field_simp [hMC]
      have hcR : Continuous (fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * (1 - (x : ℂ) / (M : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcR.intervalIntegrable 0 M)]
      have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hMC, hpiC]; ring
    rw [hL, hR]; push_cast; ring
  · unfold fejer1D; rw [if_neg ht]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hit : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero htC
    have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    -- Explicit antiderivatives on `[-M, 0]` and `[0, M]`
    have hL : (∫ x in (-M)..0, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (1 / (Complex.I * (t : ℂ)) - (1 - Complex.exp (-(Complex.I * (t : ℂ) * (M : ℂ)))) /
            ((M : ℂ) * (Complex.I * (t : ℂ)) ^ 2)) := by
      have heq : ∀ x ∈ Set.uIcc (-M) 0,
          Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (1 + (x : ℂ) / (M : ℂ))) := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        dsimp [tent1D]
        rw [abs_of_nonpos hx.2, max_eq_right (by
          have h1 : -x / M ≤ 1 := (div_le_one hM).mpr (by linarith [hx.1])
          rw [neg_div] at h1
          rw [neg_div, sub_neg_eq_add]
          linarith)]
        push_cast; ring_nf
      rw [intervalIntegral.integral_congr heq]
      let F_L : ℝ → ℂ := fun y => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (1 + (y : ℂ) / (M : ℂ)) / (Complex.I * (t : ℂ)) -
         Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) / ((M : ℂ) * (Complex.I * (t : ℂ)) ^ 2))
      have hderiv : ∀ x ∈ Set.uIcc (-M) 0,
          HasDerivAt F_L (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (1 + (x : ℂ) / (M : ℂ)))) x := by
        intro x _
        have hx1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        have hexp : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))
            (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (Complex.I * (t : ℂ))) x := by
          simpa [mul_one] using (hx1.const_mul (Complex.I * (t : ℂ))).cexp
        have hlin : HasDerivAt (fun y : ℝ => (1 : ℂ) + (y : ℂ) / (M : ℂ)) (1 / (M : ℂ)) x :=
          (hx1.div_const (M : ℂ)).const_add (1 : ℂ)
        have h1 := ((hexp.fun_mul hlin).div_const (Complex.I * (t : ℂ))).fun_sub
          (hexp.div_const ((M : ℂ) * (Complex.I * (t : ℂ)) ^ 2))
        convert h1.const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ) using 1
        field_simp [hit, hMC]; ring
      have hcL : Continuous (fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (1 + (x : ℂ) / (M : ℂ)))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcL.intervalIntegrable (-M) 0)]
      dsimp [F_L]
      have he0 : Complex.I * (t : ℂ) * 0 = 0 := mul_zero _
      have heM : Complex.I * (t : ℂ) * ((-M : ℝ) : ℂ) = -(Complex.I * (t : ℂ) * (M : ℂ)) := by
        push_cast; ring
      rw [he0, heM, Complex.exp_zero]
      push_cast; field_simp [hit, hMC, hpiC]; ring
    have hR : (∫ x in (0 : ℝ)..M, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (-(1 / (Complex.I * (t : ℂ))) - (1 - Complex.exp (Complex.I * (t : ℂ) * (M : ℂ))) /
            ((M : ℂ) * (Complex.I * (t : ℂ)) ^ 2)) := by
      have heq : ∀ x ∈ Set.uIcc 0 M,
          Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (1 - (x : ℂ) / (M : ℂ))) := by
        intro x hx
        rw [Set.uIcc_of_le hM.le] at hx
        dsimp [tent1D]
        rw [abs_of_nonneg hx.1, max_eq_right (by linarith [(div_le_one hM).mpr hx.2])]
        push_cast; ring_nf
      rw [intervalIntegral.integral_congr heq]
      let F_R : ℝ → ℂ := fun y => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (1 - (y : ℂ) / (M : ℂ)) / (Complex.I * (t : ℂ)) +
         Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) / ((M : ℂ) * (Complex.I * (t : ℂ)) ^ 2))
      have hderiv : ∀ x ∈ Set.uIcc 0 M,
          HasDerivAt F_R (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (1 - (x : ℂ) / (M : ℂ)))) x := by
        intro x _
        have hx1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        have hexp : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))
            (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (Complex.I * (t : ℂ))) x := by
          simpa [mul_one] using (hx1.const_mul (Complex.I * (t : ℂ))).cexp
        have hlin : HasDerivAt (fun y : ℝ => (1 : ℂ) - (y : ℂ) / (M : ℂ)) (-(1 / (M : ℂ))) x :=
          (hx1.div_const (M : ℂ)).const_sub (1 : ℂ)
        have h1 := ((hexp.fun_mul hlin).div_const (Complex.I * (t : ℂ))).fun_add
          (hexp.div_const ((M : ℂ) * (Complex.I * (t : ℂ)) ^ 2))
        convert h1.const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ) using 1
        field_simp [hit, hMC]; ring
      have hcR : Continuous (fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (1 - (x : ℂ) / (M : ℂ)))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcR.intervalIntegrable 0 M)]
      dsimp [F_R]
      have he0 : Complex.I * (t : ℂ) * 0 = 0 := mul_zero _
      rw [he0, Complex.exp_zero]
      push_cast; field_simp [hit, hMC, hpiC]; ring
    rw [hL, hR]
    have hcos_eq : (Real.cos (M * t) : ℂ) =
        (Complex.exp (Complex.I * (t : ℂ) * (M : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ) * (M : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : ((M * t : ℝ) : ℂ) * Complex.I = Complex.I * (t : ℂ) * (M : ℂ) := by push_cast; ring
      have h2 : -((M * t : ℝ) : ℂ) * Complex.I = -(Complex.I * (t : ℂ) * (M : ℂ)) := by push_cast; ring
      rw [h1, h2]
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_sub, hcos_eq]
    push_cast
    have hI2 : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
    rw [hI2]
    field_simp [hit, htC, hMC, hpiC]
    ring

private lemma fejer1D_continuous {M : ℝ} (hM : 0 < M) : Continuous (fejer1D M) := by
  have heq : (fun t : ℝ => (fejer1D M t : ℂ)) =
      fun t => ∫ x in (-M)..M, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) * (tent1D M x : ℂ) := by
    ext t
    rw [fejer1D_eq_fourier hM t, intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
    have hsupp : ∀ x : ℝ, x ∉ Set.Icc (-M) M → tent1D M x = 0 := by
      intro x hx; unfold tent1D
      have hge : M ≤ |x| := by
        rw [Set.mem_Icc, not_and_or] at hx
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      rw [max_eq_left (by linarith [(one_le_div hM).mpr hge]), mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-M) M) (fun x hx => by
      by_cases hneg : x = -M
      · subst hneg; simp [tent1D, abs_of_neg (by linarith : -M < 0), div_self hM.ne']
      · simp [hsupp x (fun h => hx ⟨lt_of_le_of_ne h.1 (Ne.symm hneg), h.2⟩)])]
  have hcontC : Continuous (fun t : ℝ => (fejer1D M t : ℂ)) := by
    rw [heq]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-M) M
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))).mul
      (Complex.continuous_ofReal.comp ((tent1D_continuous hM).comp continuous_snd))
  have hre : fejer1D M = fun t => ((fejer1D M t : ℂ)).re := by ext t; simp
  rw [hre]
  exact Complex.continuous_re.comp hcontC

private lemma fejer1D_integrable_and_bounds {M : ℝ} (hM : 1 ≤ M) :
    Integrable (fejer1D M) volume ∧
    (∀ δ : ℝ, 1 / M ≤ δ → (1 / (4 * Real.pi)) ≤ ∫ t in Set.Icc (-δ) δ, fejer1D M t) ∧
    (∀ δ : ℝ, 0 < δ → (∫ t in (Set.Icc (-δ) δ)ᶜ, fejer1D M t) ≤ 4 / (Real.pi * M * δ)) := by
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM
  have hle_M : ∀ t : ℝ, fejer1D M t ≤ M / (2 * Real.pi) := by
    intro t
    unfold fejer1D
    split_ifs with ht
    · exact le_rfl
    · -- `1 - cos(M t) ≤ (M t)^2 / 2`!
      have h1mc : 1 - Real.cos (M * t) ≤ (M * t) ^ 2 / 2 := by
        have := Real.one_sub_sq_div_two_le_cos (x := M * t); linarith
      calc (1 / (Real.pi * M)) * ((1 - Real.cos (M * t)) / t ^ 2)
          ≤ (1 / (Real.pi * M)) * (((M * t) ^ 2 / 2) / t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1mc (sq_nonneg t)) (by positivity)
        _ = M / (2 * Real.pi) := by
            have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
            field_simp [ht2, hM_pos.ne', Real.pi_ne_zero]
  have hle_tail : ∀ t : ℝ, t ≠ 0 → fejer1D M t ≤ (2 / (Real.pi * M)) * t ^ (-(2 : ℤ)) := by
    intro t ht
    unfold fejer1D; rw [if_neg ht]
    have h1mc : 1 - Real.cos (M * t) ≤ 2 := by linarith [Real.neg_one_le_cos (M * t)]
    calc (1 / (Real.pi * M)) * ((1 - Real.cos (M * t)) / t ^ 2)
        ≤ (1 / (Real.pi * M)) * (2 / t ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1mc (sq_nonneg t)) (by positivity)
      _ = (2 / (Real.pi * M)) * t ^ (-(2 : ℤ)) := by rw [zpow_neg, zpow_two]; ring
  -- Integrability on `ℝ`: bounded on `[-1, 1]` and `O(t^{-2})` on `[-1, 1]ᶜ`
  have hint_tail : ∀ δ : ℝ, 0 < δ → IntegrableOn (fejer1D M) (Set.Icc (-δ) δ)ᶜ volume ∧
      (∫ t in (Set.Icc (-δ) δ)ᶜ, fejer1D M t) ≤ 4 / (Real.pi * M * δ) := by
    intro δ hδ
    have hcompl : (Set.Icc (-δ) δ)ᶜ = Set.Iio (-δ) ∪ Set.Ioi δ := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and_or, not_le]
    have hint_pos : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi δ) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hδ
    have hpos_int : (∫ t in Set.Ioi δ, t ^ (-2 : ℝ)) = δ⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hδ]
      norm_num
      rw [Real.rpow_neg_one]
    have hIoi : IntegrableOn (fejer1D M) (Set.Ioi δ) volume ∧
        (∫ t in Set.Ioi δ, fejer1D M t) ≤ 2 / (Real.pi * M * δ) := by
      have hi : IntegrableOn (fejer1D M) (Set.Ioi δ) volume := by
        refine (hint_pos.const_mul (2 / (Real.pi * M))).mono' (fejer1D_continuous hM_pos).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (fejer1D_nonneg hM_pos t)]
        have ht0 : t ≠ 0 := (lt_trans hδ ht).ne'
        simpa [Real.rpow_intCast] using hle_tail t ht0
      refine ⟨hi, ?_⟩
      calc ∫ t in Set.Ioi δ, fejer1D M t
          ≤ ∫ t in Set.Ioi δ, (2 / (Real.pi * M)) * t ^ (-2 : ℝ) := by
            refine setIntegral_mono_ae_restrict hi (hint_pos.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            simpa [Real.rpow_intCast] using hle_tail t (lt_trans hδ ht).ne'
        _ = (2 / (Real.pi * M)) * δ⁻¹ := by rw [integral_const_mul, hpos_int]
        _ = 2 / (Real.pi * M * δ) := by field_simp [Real.pi_ne_zero, hM_pos.ne', hδ.ne']
    have heven : ∀ t : ℝ, fejer1D M (-t) = fejer1D M t := fun t => by
      unfold fejer1D; by_cases ht : t = 0
      · subst ht; simp
      · rw [if_neg (neg_ne_zero.mpr ht), if_neg ht, mul_neg, Real.cos_neg, neg_sq]
    have hIio : IntegrableOn (fejer1D M) (Set.Iio (-δ)) volume ∧
        (∫ t in Set.Iio (-δ), fejer1D M t) ≤ 2 / (Real.pi * M * δ) := by
      have hpre : Set.Iio (-δ) = Neg.neg ⁻¹' Set.Ioi δ := by ext t; simp
      have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi δ) (f := fejer1D M)
      have hi : IntegrableOn (fejer1D M) (Set.Iio (-δ)) volume := by
        rw [hpre]
        exact (hcomp.mpr hIoi.1).congr_fun (fun t _ => heven t) (measurableSet_Ioi.preimage measurable_neg)
      have hval : (∫ t in Set.Iio (-δ), fejer1D M t) = ∫ t in Set.Ioi δ, fejer1D M t := by
        rw [hpre]
        have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fejer1D M) (Set.Ioi δ)
        rw [← h1]
        exact setIntegral_congr_fun (measurableSet_Ioi.preimage measurable_neg) (fun t _ => (heven t).symm)
      exact ⟨hi, hval ▸ hIoi.2⟩
    rw [hcompl]
    refine ⟨hIio.1.union hIoi.1, ?_⟩
    rw [setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 => by
      have h1 : t < -δ := ht1
      have h2 : δ < t := ht2
      linarith)
      measurableSet_Ioi hIio.1 hIoi.1]
    have hsum4 : 2 / (Real.pi * M * δ) + 2 / (Real.pi * M * δ) = 4 / (Real.pi * M * δ) := by ring
    linarith [hIio.2, hIoi.2]
  have hint_all : Integrable (fejer1D M) volume := by
    have h1 : IntegrableOn (fejer1D M) (Set.Icc (-1 : ℝ) 1) volume :=
      (fejer1D_continuous hM_pos).continuousOn.integrableOn_Icc
    have h2 := (hint_tail 1 one_pos).1
    have hunion := h1.union h2
    rw [Set.union_compl_self] at hunion
    exact integrableOn_univ.mp hunion
  refine ⟨hint_all, ?_, fun δ hδ => (hint_tail δ hδ).2⟩
  -- Lower bound on `[-δ, δ]` when `1 / M ≤ δ`: on `[-1/M, 1/M]`, `1 - cos(M t) ≥ (M t)^2 / 4`!
  intro δ hδ
  have h1M_pos : 0 < 1 / M := div_pos one_pos hM_pos
  have hsub : Set.Icc (-(1 / M)) (1 / M) ⊆ Set.Icc (-δ) δ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos_ub : ∀ θ : ℝ, |θ| ≤ 1 → θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
    intro θ hθ
    -- From Taylor `Real.cos_le_one_sub_mul_cos_sq`: actually `cos θ ≤ 1 - θ^2/2 + θ^4/24 ≤ 1 - θ^2/4` for `|θ| ≤ 1`!
    -- Even simpler: `cos θ = 1 - 2 sin^2(θ/2)`, and for `|u| ≤ 1/2`, `|sin u| ≥ |u| / √2`?
    -- Wait: `Real.sin_gt_sub_cube` gives for `0 < u ≤ 1`, `u - u^3/6 < sin u`, so `sin u ≥ (5/6) u`!
    -- Thus `1 - cos θ = 2 sin^2(θ/2) ≥ 2 * ((5/6) * |θ|/2)^2 = (25/72) θ^2 ≥ θ^2 / 4`!!
    have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    rw [h2]
    rcases eq_or_ne θ 0 with rfl | hθ0
    · simp
    · have ha_pos : 0 < |θ| / 2 := by positivity
      have ha_le1 : |θ| / 2 ≤ 1 := by linarith
      have hsin_gt := Real.sin_gt_sub_cube ha_pos
      have hsin_ge : (5 / 6 : ℝ) * (|θ| / 2) ≤ Real.sin (|θ| / 2) := by
        have hsq1 : (|θ| / 2) ^ 2 ≤ 1 := by nlinarith
        have hcube : (|θ| / 2) ^ 3 ≤ |θ| / 2 := by
          rw [pow_succ]; nlinarith
        linarith
      have hsin_sq : Real.sin (θ / 2) ^ 2 = Real.sin (|θ| / 2) ^ 2 := by
        rcases le_total 0 θ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
      rw [hsin_sq]
      have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
      have h25 : 2 * (((5 / 6 : ℝ) * (|θ| / 2)) ^ 2) = (25 / 72 : ℝ) * θ ^ 2 := by
        rw [mul_pow, div_pow, div_pow, sq_abs]; ring
      nlinarith [sq_nonneg θ]
  have hlb_in : ∀ t ∈ Set.Icc (-(1 / M)) (1 / M), M / (4 * Real.pi) ≤ fejer1D M t := by
    intro t ht
    unfold fejer1D
    split_ifs with h0
    · have hpos : 0 < M / Real.pi := by positivity
      have h1 : M / (4 * Real.pi) = (1 / 4) * (M / Real.pi) := by ring
      have h2 : M / (2 * Real.pi) = (1 / 2) * (M / Real.pi) := by ring
      linarith
    · have hMt : |M * t| ≤ 1 := by
        rw [abs_mul, abs_of_pos hM_pos]
        have habs : |t| ≤ 1 / M := abs_le.mpr ⟨ht.1, ht.2⟩
        have hmul := mul_le_mul_of_nonneg_left habs hM_pos.le
        rwa [mul_one_div_cancel hM_pos.ne'] at hmul
      have hc := hcos_ub (M * t) hMt
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero h0
      calc M / (4 * Real.pi) = (1 / (Real.pi * M)) * (((M * t) ^ 2 / 4) / t ^ 2) := by
            field_simp [Real.pi_ne_zero, hM_pos.ne', ht2.ne']
        _ ≤ (1 / (Real.pi * M)) * ((1 - Real.cos (M * t)) / t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc ht2.le) (by positivity)
  calc 1 / (4 * Real.pi) ≤ ∫ _t in Set.Icc (-(1 / M)) (1 / M), M / (4 * Real.pi) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        have hlen : 1 / M - -(1 / M) = 2 / M := by ring
        rw [hlen]
        have heq : (2 / M) * (M / (4 * Real.pi)) = 1 / (2 * Real.pi) := by
          field_simp [hM_pos.ne', Real.pi_ne_zero]; ring
        rw [heq]
        have hpos : 0 < 1 / Real.pi := by positivity
        have h1 : 1 / (4 * Real.pi) = (1 / 4) * (1 / Real.pi) := by ring
        have h2 : 1 / (2 * Real.pi) = (1 / 2) * (1 / Real.pi) := by ring
        linarith
    _ ≤ ∫ t in Set.Icc (-(1 / M)) (1 / M), fejer1D M t :=
        setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
          (hint_all.integrableOn) measurableSet_Icc hlb_in
    _ ≤ ∫ t in Set.Icc (-δ) δ, fejer1D M t :=
        setIntegral_mono_set hint_all.integrableOn (Filter.Eventually.of_forall (fejer1D_nonneg hM_pos))
          (Filter.Eventually.of_forall hsub)

set_option maxHeartbeats 800000 in
/-- **Proposition 3.1 (`gap:main`, eq. `gap:eq`): Uniform local upper mass gap above `m(u₀)`.** -/
theorem prop_3_1_uniform_upper_gap {F : ModelFamily} (qft : ContinuumQFTInputs F)
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∃ δ₁ κ : ℝ, 0 < δ₁ ∧ δ₁ < u₀ ∧ 0 < κ ∧
      ∀ u ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁),
        Disjoint (qft.spectral.massSpectrum u) (Set.Ioo (qft.m u) (qft.m u + 3 * κ)) := by
  -- Continuity of `m` from Prop 2.4
  have hm_cont := (prop_2_4_mass_continuity qft.m_pos qft.timeSlice).2.1
  have hm_contAt : ContinuousAt qft.m u₀ := hm_cont.continuousAt (Ioi_mem_nhds hu₀)
  have hm₀_pos : 0 < qft.m u₀ := qft.m_pos u₀ hu₀
  -- Pick `I = [u_min, u_max]` around `u₀` with `qft.m u₀ < 2 * qft.m u_min`
  obtain ⟨δ_I0, hδ_I0, hδ_I0_bd⟩ := Metric.tendsto_nhds_nhds.mp hm_contAt.tendsto
    (qft.m u₀ / 4) (by positivity)
  set δ_I : ℝ := min (u₀ / 2) (δ_I0 / 2)
  have hδ_I : 0 < δ_I := lt_min (half_pos hu₀) (half_pos hδ_I0)
  set u_min : ℝ := u₀ - δ_I
  set u_max : ℝ := u₀ + δ_I
  have hu_min_pos : 0 < u_min := by dsimp [u_min]; linarith [min_le_left (u₀ / 2) (δ_I0 / 2)]
  have hu_min_le : u_min ≤ u_max := by dsimp [u_min, u_max]; linarith
  have hm_umin_ge : (3 / 4 : ℝ) * qft.m u₀ < qft.m u_min := by
    have h1 := hδ_I0_bd (x := u_min) (by
      rw [Real.dist_eq]; dsimp [u_min]; rw [show u₀ - δ_I - u₀ = -δ_I by ring, abs_neg, abs_of_pos hδ_I]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_I0))
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hm0_lt_2m : qft.m u₀ < 2 * qft.m u_min := by linarith
  -- Suppose for contradiction that Proposition 3.1 fails at `u₀`
  by_contra hfail
  push Not at hfail
  -- Extract sequence `u_seq j → u₀` in `(u_min, u_max)` with `s_j ∈ massSpectrum (u_seq j) ∩ (m(u_seq j), m(u_seq j) + 3 / (j + 1))`
  have hbad_seq : ∀ j : ℕ, ∃ u : ℝ,
      u ∈ Set.Icc (u₀ - min (δ_I / 2) (1 / ((j : ℝ) + 1))) (u₀ + min (δ_I / 2) (1 / ((j : ℝ) + 1))) ∧
      (qft.spectral.massSpectrum u ∩ Set.Ioo (qft.m u) (qft.m u + 3 * (1 / ((j : ℝ) + 1)))).Nonempty := by
    intro j
    set d_j : ℝ := min (δ_I / 2) (1 / ((j : ℝ) + 1))
    have hd_j : 0 < d_j := lt_min (half_pos hδ_I) (by positivity)
    have hd_lt : d_j < u₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left (u₀ / 2) (δ_I0 / 2)])
    obtain ⟨u, hu, hnd⟩ := hfail d_j (1 / ((j : ℝ) + 1)) hd_j hd_lt (by positivity)
    exact ⟨u, hu, Set.not_disjoint_iff_nonempty_inter.mp hnd⟩
  choose u_seq hu_seq hspec_ne using hbad_seq
  have hu_tend : Tendsto u_seq atTop (nhds u₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hle : min (δ_I / 2) (1 / ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) := min_le_right _ _
    have hlt : 1 / ((j : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      have hJ_le : (J : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      have h1 : 1 < ε * (J : ℝ) := (div_lt_iff₀ hε).mp hJ |>.trans_eq (mul_comm _ _)
      nlinarith
    exact ⟨by linarith [(hu_seq j).1], by linarith [(hu_seq j).2]⟩
  have hu_in_I : ∀ j : ℕ, u_seq j ∈ Set.Icc u_min u_max := fun j =>
    ⟨by dsimp [u_min]; linarith [(hu_seq j).1, min_le_left (δ_I / 2) (1 / ((j : ℝ) + 1))],
     by dsimp [u_max]; linarith [(hu_seq j).2, min_le_left (δ_I / 2) (1 / ((j : ℝ) + 1))]⟩
  have hu_pos : ∀ j : ℕ, 0 < u_seq j := fun j => lt_of_lt_of_le hu_min_pos (hu_in_I j).1
  -- Choose `y, y', η, δ₀` satisfying `m u₀ < y < y' < 2 m u_min`, `m u₀ + η < min (m_sharp u₀) y`,
  -- and `√((m u₀ + η/4)^2 + δ₀^2) ≤ y`
  set y : ℝ := (qft.m u₀ + 2 * qft.m u_min) / 2
  set y' : ℝ := (y + 2 * qft.m u_min) / 2
  have hy_gt : qft.m u_min < y := by
    have : qft.m u_min ≤ qft.m u₀ := (prop_2_4_mass_continuity qft.m_pos qft.timeSlice).1
      hu_min_pos hu₀ (by dsimp [u_min]; linarith)
    dsimp [y]; linarith
  have hy_gt_m0 : qft.m u₀ < y := by dsimp [y]; linarith
  have hyy' : y < y' := by dsimp [y, y']; linarith
  have hy'_lt : y' < 2 * qft.m u_min := by dsimp [y, y']; linarith
  have hm_sharp_gt := qft.spectral.m_sharp_gt u₀ hu₀
  set η : ℝ := min (qft.spectral.m_sharp u₀ - qft.m u₀) (y - qft.m u₀) / 2
  have hη_pos : 0 < η := half_pos (lt_min (sub_pos.mpr hm_sharp_gt) (sub_pos.mpr hy_gt_m0))
  have hη_lt_sharp : qft.m u₀ + η < qft.spectral.m_sharp u₀ := by
    have : η ≤ (qft.spectral.m_sharp u₀ - qft.m u₀) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hη_lt_y : qft.m u₀ + η < y := by
    have : η ≤ (y - qft.m u₀) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  set s_plus : ℝ := qft.m u₀ + η / 4
  have hs_plus_pos : 0 < s_plus := by dsimp [s_plus]; linarith
  set δ₀ : ℝ := Real.sqrt ((qft.m u₀ + η / 2) ^ 2 - s_plus ^ 2) / 2
  have hs_lt_half : s_plus < qft.m u₀ + η / 2 := by dsimp [s_plus]; linarith
  have hs_lt_y : s_plus < y := by dsimp [s_plus]; linarith
  have hδ₀_pos : 0 < δ₀ := half_pos (Real.sqrt_pos.mpr (by nlinarith))
  have hroot_lt_half : Real.sqrt (s_plus ^ 2 + δ₀ ^ 2) < qft.m u₀ + η / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    dsimp [δ₀]; rw [div_pow, Real.sq_sqrt (by nlinarith)]
    nlinarith
  have hroot_lt_y : Real.sqrt (s_plus ^ 2 + δ₀ ^ 2) < y := lt_trans hroot_lt_half (by linarith)
  -- Step 1: Apply Lemma 3.2 (`gap:loc`) to fix `ρ ≥ 1` and `c_loc > 0`
  obtain ⟨ρ, c_loc, hρ1, hc_loc, _, hTfiber⟩ :=
    lemma_3_2_static_localization qft.tower hu_min_pos hu_min_le hy_gt hyy' hy'_lt
  -- Shift `u_seq` by `J₀` so `m(u_seq (j + J₀)) + 3 / (j + J₀ + 1) ≤ s_plus < 2 * m(u_seq (j + J₀))`
  have hm_tend : Tendsto (fun j : ℕ => qft.m (u_seq j)) atTop (nhds (qft.m u₀)) :=
    hm_contAt.tendsto.comp hu_tend
  have hshift_ex : ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      qft.m (u_seq j) + 3 * (1 / ((j : ℝ) + 1)) ≤ s_plus ∧
      s_plus < 2 * qft.m (u_seq j) := by
    have h1 := Metric.tendsto_atTop.mp hm_tend (min (η / 8) (qft.m u₀ / 8)) (lt_min (by positivity) (by positivity))
    obtain ⟨J₁, hJ₁⟩ := h1
    obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (24 / η)
    refine ⟨max J₁ J₂, fun j hj => ?_⟩
    have hcl := hJ₁ j (le_trans (le_max_left _ _) hj)
    rw [Real.dist_eq] at hcl
    have hm_cl1 : |qft.m (u_seq j) - qft.m u₀| < η / 8 := lt_of_lt_of_le hcl (min_le_left _ _)
    have hm_cl2 : |qft.m (u_seq j) - qft.m u₀| < qft.m u₀ / 8 := lt_of_lt_of_le hcl (min_le_right _ _)
    have h3j : 3 * (1 / ((j : ℝ) + 1)) < η / 8 := by
      have hj_gt : 24 / η < (j : ℝ) + 1 := by
        have : (J₂ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hj)
        linarith
      have hmul := (div_lt_iff₀ hη_pos).mp hj_gt
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      linarith
    have hm_le_2m : s_plus < 2 * qft.m (u_seq j) := by
      have hm_ge_umin : qft.m u_min ≤ qft.m (u_seq j) :=
        (prop_2_4_mass_continuity qft.m_pos qft.timeSlice).1 hu_min_pos (hu_pos j) (hu_in_I j).1
      linarith
    exact ⟨by dsimp [s_plus]; linarith [(abs_lt.mp hm_cl1).2], hm_le_2m⟩
  obtain ⟨J₀, hJ₀⟩ := hshift_ex
  let u' : ℕ → ℝ := fun j => u_seq (j + J₀)
  let s_seq : ℕ → ℝ := fun j => qft.m (u' j) + 3 * (1 / (((j + J₀ : ℕ) : ℝ) + 1))
  have hu'_tend : Tendsto u' atTop (nhds u₀) := hu_tend.comp (tendsto_add_atTop_nat J₀)
  have hu'_pos : ∀ j : ℕ, 0 < u' j := fun j => hu_pos (j + J₀)
  have hs_seq_tend : Tendsto s_seq atTop (nhds (qft.m u₀)) := by
    have h1 : Tendsto (fun j : ℕ => qft.m (u' j)) atTop (nhds (qft.m u₀)) :=
      hm_tend.comp (tendsto_add_atTop_nat J₀)
    have h2 : Tendsto (fun j : ℕ => 3 * (1 / (((j + J₀ : ℕ) : ℝ) + 1))) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (hinv.comp (tendsto_add_atTop_nat J₀)).const_mul (3 : ℝ)
    simpa [s_seq, add_zero] using h1.add h2
  -- Extract orthonormal pairs `φ₁ j, φ₂ j ∈ inMassSubspace (u' j) (s_seq j)` via `discrete_below_2m`
  have hpair : ∀ j : ℕ, ∃ φ₁ φ₂ : qft.tower.FiberH (u' j),
      ‖φ₁‖ = 1 ∧ ‖φ₂‖ = 1 ∧ @inner ℂ _ _ φ₁ φ₂ = 0 ∧
      φ₁ ∈ qft.tower.inMassSubspace (u' j) (s_seq j) ∧
      φ₂ ∈ qft.tower.inMassSubspace (u' j) (s_seq j) := by
    intro j
    have hj_ge : J₀ ≤ j + J₀ := Nat.le_add_left J₀ j
    obtain ⟨hs_le, hs_lt2⟩ := hJ₀ (j + J₀) hj_ge
    obtain ⟨s_val, hs_spec, hs_lo, hs_hi⟩ := hspec_ne (j + J₀)
    have hs_pos_lt : qft.m (u' j) < s_seq j := by
      dsimp [s_seq]; linarith [show (0 : ℝ) < 3 * (1 / (((j + J₀ : ℕ) : ℝ) + 1)) by positivity]
    exact qft.spectral.discrete_below_2m (hu'_pos j) hs_pos_lt (lt_of_le_of_lt hs_le hs_lt2)
      ⟨s_val, hs_spec, hs_lo, hs_hi⟩
  choose φ₁ φ₂ hφ₁_n hφ₂_n hφ_orth hφ₁_sub hφ₂_sub using hpair
  -- Localization lower bound on `span{φ₁ j, φ₂ j}` via `inMassSubspace_mono`, `inMassSubspace_span`, and Lemma 3.2
  have hspan_lb : ∀ j : ℕ, ∀ P : Fin F.spatialDim → ℝ, (∑ i, (P i) ^ 2) ≤ δ₀ ^ 2 →
      ∀ ψ : qft.tower.FiberH (u' j),
        (∃ α β : ℂ, ψ = α • φ₁ j + β • φ₂ j) → ‖ψ‖ = 1 →
        c_loc ≤ (@inner ℂ _ _ ψ (qft.tower.T_rho_fiber (u' j) ρ P ψ)).re := by
    intro j P hP ψ ⟨α, β, hψeq⟩ hψn
    have hs_le : s_seq j ≤ s_plus := (hJ₀ (j + J₀) (Nat.le_add_left J₀ j)).1
    have hψsub : ψ ∈ qft.tower.inMassSubspace (u' j) s_plus := by
      rw [hψeq]
      exact qft.tower.inMassSubspace_span (u' j) s_plus (φ₁ j) (φ₂ j) α β
        (qft.tower.inMassSubspace_mono (u' j) (s_seq j) s_plus hs_le (hφ₁_sub j))
        (qft.tower.inMassSubspace_mono (u' j) (s_seq j) s_plus hs_le (hφ₂_sub j))
    exact hTfiber s_plus δ₀ hs_plus_pos hδ₀_pos hroot_lt_y (u' j) (hu_in_I (j + J₀)) P hP ψ hψn hψsub
  -- Volume properties of the momentum ball `B_δ₀`
  let B_δ₀ : Set (Fin F.spatialDim → ℝ) := {P | (∑ i : Fin F.spatialDim, (P i) ^ 2) ≤ δ₀ ^ 2}
  have hd_pos_nat : 0 < F.spatialDim := by cases F <;> norm_num [ModelFamily.spatialDim]
  have hd_pos : (0 : ℝ) < (F.spatialDim : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hB_closed : IsClosed B_δ₀ := isClosed_le (by fun_prop) continuous_const
  have hB_meas : MeasurableSet B_δ₀ := hB_closed.measurableSet
  have hB_compact : IsCompact B_δ₀ := by
    have hsub : B_δ₀ ⊆ Set.pi Set.univ (fun _ : Fin F.spatialDim => Set.Icc (-δ₀) δ₀) := by
      intro P hP i _
      have hsq : (P i) ^ 2 ≤ δ₀ ^ 2 :=
        le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (P j)) (Finset.mem_univ i)) hP
      have habs : |P i| ≤ δ₀ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hδ₀_pos.le]; exact Real.sqrt_le_sqrt hsq
      exact abs_le.mp habs
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hB_closed hsub
  have hB_vol_pos : 0 < (volume B_δ₀).toReal := by
    set r_c : ℝ := δ₀ / Real.sqrt (F.spatialDim : ℝ)
    have hr_c : 0 < r_c := div_pos hδ₀_pos (Real.sqrt_pos.mpr hd_pos)
    let Q_c : Set (Fin F.spatialDim → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (-r_c) r_c)
    have hQ_sub : Q_c ⊆ B_δ₀ := by
      intro P hP
      change (∑ i : Fin F.spatialDim, (P i) ^ 2) ≤ δ₀ ^ 2
      calc ∑ i : Fin F.spatialDim, (P i) ^ 2
          ≤ ∑ _i : Fin F.spatialDim, r_c ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := hP i (Set.mem_univ i)
            have habs : |P i| ≤ r_c := abs_le.mpr ⟨hi.1.le, hi.2.le⟩
            rw [← sq_abs (P i)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (F.spatialDim : ℝ) * r_c ^ 2 := by simp
        _ = δ₀ ^ 2 := by
            dsimp [r_c]; rw [div_pow, Real.sq_sqrt hd_pos.le]
            field_simp [hd_pos.ne']
    have hQ_open : IsOpen Q_c := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hQ_ne : Q_c.Nonempty := ⟨0, fun i _ => ⟨neg_lt_zero.mpr hr_c, hr_c⟩⟩
    have hvol_gt : 0 < volume B_δ₀ := lt_of_lt_of_le (hQ_open.measure_pos volume hQ_ne) (measure_mono hQ_sub)
    exact ENNReal.toReal_pos hvol_gt.ne' hB_compact.measure_lt_top.ne
  -- Step 2: Obtain `C_star > 0`, choose `ε > 0` for Markov on `B_δ₀`, and invoke Lemma 3.3 (`gap:hs`)
  obtain ⟨C_star, hC_star, hdata⟩ :=
    qft.spectral.fiber_gram_data u₀ ρ δ₀ η hu₀ hρ1 hδ₀_pos hη_pos hη_lt_sharp hroot_lt_half
      u' s_seq hu'_tend hs_seq_tend hu'_pos c_loc hc_loc φ₁ φ₂
      (fun j => ⟨hφ₁_n j, hφ₂_n j, hφ_orth j, hφ₁_sub j, hφ₂_sub j⟩) hspan_lb
  set volB : ℝ := (volume B_δ₀).toReal
  set ε : ℝ := Real.sqrt (c_loc * volB / (32 * C_star ^ 2 * (2 * Real.pi) ^ F.spatialDim))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hhs33 := lemma_3_3_hilbert_schmidt hu₀ (qft.spectral.hsInputs u₀ ρ hu₀ hρ1) ε hε_pos
  obtain ⟨N, v_fib, trQ, M_eq, eucCorr, chiSq, hN1, hM_eq, htrQ_meas, htrQ_nn, htrQ_int,
      htrQ_bd, hfiber_ub, hrank1, hG_bdd, hG_holder, hchi_cont, hchi0, hchi1,
      heuc_meas, heuc_tend, heuc_bdd, hpairing⟩ :=
    hdata ε hε_pos hhs33
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN1)
  -- Gram matrices `G u P a b = ⟨v_fib u a P, v_fib u b P⟩`
  let G : ℝ → (Fin F.spatialDim → ℝ) → Fin N → Fin N → ℂ :=
    fun u P a b => @inner ℂ _ _ (v_fib u a P) (v_fib u b P)
  have hG_cont : ∀ u : ℝ, ∀ a b : Fin N, Continuous (fun P : Fin F.spatialDim → ℝ => G u P a b) := by
    intro u a b
    rw [continuous_iff_continuousAt]
    intro P₀
    set R₀ : ℝ := Real.sqrt (∑ i, (P₀ i) ^ 2) + 2
    have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
    obtain ⟨L_eq, hL_eq, hHold⟩ := hG_holder R₀ hR₀
    rw [Metric.continuousAt_iff]
    intro r hr
    set δ_c : ℝ := min (1 / Real.sqrt (F.spatialDim : ℝ))
      ((r / (2 * L_eq)) ^ 2 / Real.sqrt (F.spatialDim : ℝ))
    have hδ_c : 0 < δ_c := lt_min (by positivity) (by positivity)
    refine ⟨δ_c, hδ_c, fun P hP => ?_⟩
    have hP0_R : (∑ i, (P₀ i) ^ 2) ≤ R₀ ^ 2 := by
      have h1 : Real.sqrt (∑ i, (P₀ i) ^ 2) ≤ R₀ := by dsimp [R₀]; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (P₀ i))] at h2
    have hdiff_sq : (∑ i, (P i - P₀ i) ^ 2) ≤ (F.spatialDim : ℝ) * δ_c ^ 2 := by
      calc ∑ i : Fin F.spatialDim, (P i - P₀ i) ^ 2
          ≤ ∑ _i : Fin F.spatialDim, δ_c ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : |P i - P₀ i| < δ_c := by
              have := (dist_pi_lt_iff hδ_c).mp hP i
              simpa [Real.dist_eq] using this
            rw [← sq_abs (P i - P₀ i)]
            exact pow_le_pow_left₀ (abs_nonneg _) hi.le 2
        _ = (F.spatialDim : ℝ) * δ_c ^ 2 := by simp
    have hP_R : (∑ i, (P i) ^ 2) ≤ R₀ ^ 2 := by
      -- Minkowski / triangle inequality in `ℝ^d`
      have htri : Real.sqrt (∑ i, (P i) ^ 2) ≤
          Real.sqrt (∑ i, (P₀ i) ^ 2) + Real.sqrt (∑ i, (P i - P₀ i) ^ 2) := by
        have hsq_nn : ∀ x : Fin F.spatialDim → ℝ, 0 ≤ ∑ i, (x i) ^ 2 :=
          fun x => Finset.sum_nonneg fun i _ => sq_nonneg (x i)
        have hcs : (∑ i, P₀ i * (P i - P₀ i)) ≤
            Real.sqrt (∑ i, (P₀ i) ^ 2) * Real.sqrt (∑ i, (P i - P₀ i) ^ 2) := by
          have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ P₀ (fun i => P i - P₀ i)
          exact h1
        rw [Real.sqrt_le_left (by positivity)]
        have hexp : (∑ i, (P i) ^ 2) =
            (∑ i, (P₀ i) ^ 2) + 2 * (∑ i, P₀ i * (P i - P₀ i)) + (∑ i, (P i - P₀ i) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, add_sq, Real.sq_sqrt (hsq_nn P₀), Real.sq_sqrt (hsq_nn (fun i => P i - P₀ i))]
        linarith
      have hdiff_le1 : Real.sqrt (∑ i, (P i - P₀ i) ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]
        have h1 : δ_c ≤ 1 / Real.sqrt (F.spatialDim : ℝ) := min_le_left _ _
        have h2 := pow_le_pow_left₀ hδ_c.le h1 2
        rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hd_pos.le
        rw [mul_one_div_cancel hd_pos.ne'] at h3
        exact hdiff_sq.trans h3
      have hle : Real.sqrt (∑ i, (P i) ^ 2) ≤ R₀ := by dsimp [R₀]; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (P i))] at h2
    rw [dist_eq_norm]
    have hh := hHold u P P₀ hP_R hP0_R a b
    have hsqrt_le : Real.sqrt (Real.sqrt (∑ i, (P i - P₀ i) ^ 2)) ≤ r / (2 * L_eq) := by
      have h1 : δ_c ≤ (r / (2 * L_eq)) ^ 2 / Real.sqrt (F.spatialDim : ℝ) := min_le_right _ _
      have h2 : Real.sqrt (∑ i, (P i - P₀ i) ^ 2) ≤ (r / (2 * L_eq)) ^ 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hsq := pow_le_pow_left₀ hδ_c.le h1 2
        rw [div_pow, Real.sq_sqrt hd_pos.le] at hsq
        have hm := mul_le_mul_of_nonneg_left hsq hd_pos.le
        rw [mul_div_cancel₀ _ hd_pos.ne'] at hm
        exact hdiff_sq.trans hm
      calc Real.sqrt (Real.sqrt (∑ i, (P i - P₀ i) ^ 2))
          ≤ Real.sqrt ((r / (2 * L_eq)) ^ 2) := Real.sqrt_le_sqrt h2
        _ = r / (2 * L_eq) := Real.sqrt_sq (by positivity)
    calc ‖G u P a b - G u P₀ a b‖
        ≤ L_eq * Real.sqrt (Real.sqrt (∑ i, (P i - P₀ i) ^ 2)) := hh
      _ ≤ L_eq * (r / (2 * L_eq)) := mul_le_mul_of_nonneg_left hsqrt_le hL_eq.le
      _ = r / 2 := by field_simp [hL_eq.ne']
      _ < r := half_lt_self hr
  -- Step 3: Pointwise convergence `G (u' j) P₀ a b → G u₀ P₀ a b` for all `P₀ ∈ B_δ₀`, `a, b : Fin N`
  -- via explicit `d`-dimensional Fejér kernel + Stone–Weierstrass + DCT!
  have hG_pointwise : ∀ P₀ ∈ B_δ₀, ∀ a b : Fin N,
      Tendsto (fun j : ℕ => G (u' j) P₀ a b) atTop (nhds (G u₀ P₀ a b)) := by
    intro P₀ hP₀ a b
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    obtain ⟨L_eq, hL_eq, hHold⟩ := hG_holder (δ₀ + 2) (by positivity)
    -- Pick `δ ∈ (0, 1 / √d]` so Hölder-1/2 error on `C_δ(P₀)` is `< ε₀ / 12`
    set δ : ℝ := min (1 / Real.sqrt (F.spatialDim : ℝ))
      ((ε₀ / (12 * L_eq)) ^ 2 / Real.sqrt (F.spatialDim : ℝ))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    -- Pick `M ≥ max 1 (1 / δ)` so Fejér tail error `< ε₀ / 12`
    set M : ℝ := max (max 1 (1 / δ)) (384 * M_eq * (F.spatialDim : ℝ) / (ε₀ * δ) + 1)
    have hM1 : 1 ≤ M := le_trans (le_max_left 1 (1 / δ)) (le_max_left _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
    have h1M_le_δ : 1 / M ≤ δ := by
      have h1 : 1 / δ ≤ M := le_trans (le_max_right 1 (1 / δ)) (le_max_left _ _)
      rw [div_le_iff₀ hM_pos]
      have h2 := (div_le_iff₀ hδ_pos).mp h1
      linarith
    have hM_big : 384 * M_eq * (F.spatialDim : ℝ) / (ε₀ * δ) < M := by
      have h1 : 384 * M_eq * (F.spatialDim : ℝ) / (ε₀ * δ) + 1 ≤ M := le_max_right _ _
      linarith
    obtain ⟨hfej_int, hfej_in, hfej_out⟩ := fejer1D_integrable_and_bounds hM1
    set I_M : ℝ := ∫ t : ℝ, fejer1D M t
    have hI_M_ge : 1 / (4 * Real.pi) ≤ I_M := by
      calc 1 / (4 * Real.pi)
          ≤ ∫ t in Set.Icc (-δ) δ, fejer1D M t := hfej_in δ h1M_le_δ
        _ ≤ ∫ t : ℝ, fejer1D M t :=
            setIntegral_le_integral hfej_int (Filter.Eventually.of_forall (fejer1D_nonneg hM_pos))
    have hI_M_pos : 0 < I_M := lt_of_lt_of_le (by positivity) hI_M_ge
    have hI_pow_pos : 0 < I_M ^ F.spatialDim := pow_pos hI_M_pos _
    -- Define `d`-dimensional Fejér kernel `ψ_M` centered at `P₀` and its Fourier transform `ψ_hat`
    let ψ_M : (Fin F.spatialDim → ℝ) → ℂ :=
      fun P => ((∏ i : Fin F.spatialDim, fejer1D M (P i - P₀ i) : ℝ) : ℂ)
    let ψ_hat : (Fin F.spatialDim → ℝ) → ℂ :=
      fun x => Complex.exp (-(Complex.I * ((∑ i : Fin F.spatialDim, P₀ i * x i : ℝ) : ℂ))) *
        ∏ i : Fin F.spatialDim, (tent1D M (x i) : ℂ)
    let K_M : Set (Fin F.spatialDim → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-M) M)
    have hK_compact : IsCompact K_M := isCompact_univ_pi fun _ => isCompact_Icc
    have hcont_prod_R : ∀ (f : Fin F.spatialDim → (Fin F.spatialDim → ℝ) → ℝ),
        (∀ i : Fin F.spatialDim, Continuous (f i)) →
        Continuous (fun x : Fin F.spatialDim → ℝ => ∏ i : Fin F.spatialDim, f i x) := by
      intro f hf
      have hgen : ∀ S : Finset (Fin F.spatialDim), Continuous (fun x => ∏ i ∈ S, f i x) := by
        intro S; induction S using Finset.induction with
        | empty => simp [continuous_const]
        | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hf a).mul ih
      exact hgen Finset.univ
    have hcont_prod_C : ∀ (f : Fin F.spatialDim → (Fin F.spatialDim → ℝ) → ℂ),
        (∀ i : Fin F.spatialDim, Continuous (f i)) →
        Continuous (fun x : Fin F.spatialDim → ℝ => ∏ i : Fin F.spatialDim, f i x) := by
      intro f hf
      have hgen : ∀ S : Finset (Fin F.spatialDim), Continuous (fun x => ∏ i ∈ S, f i x) := by
        intro S; induction S using Finset.induction with
        | empty => simp [continuous_const]
        | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hf a).mul ih
      exact hgen Finset.univ
    have hψ_cont : Continuous ψ_M :=
      Complex.continuous_ofReal.comp
        (hcont_prod_R (fun i P => fejer1D M (P i - P₀ i)) fun i =>
          (fejer1D_continuous hM_pos).comp ((continuous_apply i).sub continuous_const))
    have hψhat_cont : Continuous ψ_hat := by
      have h1 : Continuous (fun x : Fin F.spatialDim → ℝ =>
          Complex.exp (-(Complex.I * ((∑ i : Fin F.spatialDim, P₀ i * x i : ℝ) : ℂ)))) := by
        fun_prop
      have h2 : Continuous (fun x : Fin F.spatialDim → ℝ =>
          ∏ i : Fin F.spatialDim, (tent1D M (x i) : ℂ)) :=
        hcont_prod_C (fun i x => (tent1D M (x i) : ℂ)) fun i =>
          Complex.continuous_ofReal.comp ((tent1D_continuous hM_pos).comp (continuous_apply i))
      exact h1.mul h2
    have hψhat_supp : ∀ x : Fin F.spatialDim → ℝ, x ∉ K_M → ψ_hat x = 0 := by
      intro x hx
      have hex : ∃ i : Fin F.spatialDim, x i ∉ Set.Icc (-M) M := by
        by_contra hall; push Not at hall; exact hx (fun i _ => hall i)
      obtain ⟨i, hi⟩ := hex
      have hti : tent1D M (x i) = 0 := by
        unfold tent1D
        have hge : M ≤ |x i| := by
          rw [Set.mem_Icc, not_and_or] at hi
          rcases hi with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        rw [max_eq_left (by linarith [(one_le_div hM_pos).mpr hge]), mul_zero]
      dsimp [ψ_hat]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hti]), mul_zero]
    have hψR_int : Integrable (fun P : Fin F.spatialDim → ℝ =>
        ∏ i : Fin F.spatialDim, fejer1D M (P i - P₀ i)) volume := by
      exact Integrable.fintype_prod (f := fun i t => fejer1D M (t - P₀ i))
        (fun i => hfej_int.comp_sub_right (P₀ i))
    have hψ_int : Integrable ψ_M volume := Complex.ofRealCLM.integrable_comp hψR_int
    have hψ_fourier : ∀ P : Fin F.spatialDim → ℝ,
        ψ_M P = ∫ x : Fin F.spatialDim → ℝ,
          Complex.exp (Complex.I * ((∑ i, P i * x i : ℝ) : ℂ)) * ψ_hat x := by
      intro P
      have hpt : ∀ x : Fin F.spatialDim → ℝ,
          Complex.exp (Complex.I * ((∑ i, P i * x i : ℝ) : ℂ)) * ψ_hat x =
            ∏ i : Fin F.spatialDim,
              (Complex.exp (Complex.I * (((P i - P₀ i) * x i : ℝ) : ℂ)) * (tent1D M (x i) : ℂ)) := by
        intro x
        dsimp [ψ_hat]
        rw [← mul_assoc, ← Complex.exp_add, Finset.prod_mul_distrib, ← Complex.exp_sum]
        congr 2
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hpt]
      rw [integral_fintype_prod_volume_eq_prod
        (f := fun i t => Complex.exp (Complex.I * (((P i - P₀ i) * t : ℝ) : ℂ)) * (tent1D M t : ℂ))]
      dsimp [ψ_M]
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => fejer1D_eq_fourier hM_pos (P i - P₀ i)
    have hψ_int_val : (∫ P : Fin F.spatialDim → ℝ,
        ∏ i : Fin F.spatialDim, fejer1D M (P i - P₀ i)) = I_M ^ F.spatialDim := by
      rw [integral_fintype_prod_volume_eq_prod (f := fun i t => fejer1D M (t - P₀ i))]
      have heach : ∀ i : Fin F.spatialDim, (∫ t : ℝ, fejer1D M (t - P₀ i)) = I_M :=
        fun i => integral_sub_right_eq_self (fejer1D M) (P₀ i)
      simp [heach]
    -- Approximate-identity bound for EVERY `u : ℝ`:
    -- `‖∫ ψ_M(P) G(u, P, a, b) dP - I_M^d * G(u, P₀, a, b)‖ ≤ I_M^d * (ε₀ / 6)`
    have happrox_id : ∀ u : ℝ,
        ‖(∫ P : Fin F.spatialDim → ℝ, ψ_M P * G u P a b) - (I_M ^ F.spatialDim : ℂ) * G u P₀ a b‖ ≤
          I_M ^ F.spatialDim * (ε₀ / 6) := by
      intro u
      have hG_int : Integrable (fun P : Fin F.spatialDim → ℝ => ψ_M P * G u P a b) volume := by
        refine (hψR_int.const_mul M_eq).mono'
          (hψ_cont.mul (hG_cont u a b)).aestronglyMeasurable ?_
        filter_upwards with P
        rw [norm_mul]
        have hψn : ‖ψ_M P‖ = ∏ i, fejer1D M (P i - P₀ i) := by
          dsimp [ψ_M]
          rw [Complex.norm_real, Real.norm_of_nonneg
            (Finset.prod_nonneg fun i _ => fejer1D_nonneg hM_pos _)]
        rw [hψn, mul_comm]
        exact mul_le_mul_of_nonneg_right (hG_bdd u P a b)
          (Finset.prod_nonneg fun i _ => fejer1D_nonneg hM_pos _)
      have hconst_int : Integrable (fun P : Fin F.spatialDim → ℝ => ψ_M P * G u P₀ a b) volume :=
        hψ_int.mul_const _
      have hconst_val : (∫ P : Fin F.spatialDim → ℝ, ψ_M P * G u P₀ a b) =
          (I_M ^ F.spatialDim : ℂ) * G u P₀ a b := by
        rw [integral_mul_const]
        congr 1
        dsimp [ψ_M]
        have hcomp := Complex.ofRealCLM.integral_comp_comm hψR_int
        simpa only [Complex.ofRealCLM_apply, hψ_int_val, Complex.ofReal_pow] using hcomp
      rw [← hconst_val, ← integral_sub hG_int hconst_int]
      have hrew : (fun P : Fin F.spatialDim → ℝ => ψ_M P * G u P a b - ψ_M P * G u P₀ a b) =
          fun P => ψ_M P * (G u P a b - G u P₀ a b) := by ext P; ring
      rw [hrew]
      let C_δ : Set (Fin F.spatialDim → ℝ) := Set.pi Set.univ (fun i => Set.Icc (P₀ i - δ) (P₀ i + δ))
      have hC_meas : MeasurableSet C_δ := MeasurableSet.univ_pi fun _ => measurableSet_Icc
      have hnorm_int : Integrable (fun P : Fin F.spatialDim → ℝ =>
          (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) volume := by
        refine (hψR_int.const_mul (2 * M_eq)).mono'
          (((hcont_prod_R (fun i P => fejer1D M (P i - P₀ i)) fun i =>
            (fejer1D_continuous hM_pos).comp ((continuous_apply i).sub continuous_const)).mul
              ((hG_cont u a b).sub continuous_const).norm).aestronglyMeasurable) ?_
        filter_upwards with P
        rw [Real.norm_of_nonneg (mul_nonneg
          (Finset.prod_nonneg fun i _ => fejer1D_nonneg hM_pos _) (norm_nonneg _)), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => fejer1D_nonneg hM_pos _)
        calc ‖G u P a b - G u P₀ a b‖ ≤ ‖G u P a b‖ + ‖G u P₀ a b‖ := norm_sub_le _ _
          _ ≤ M_eq + M_eq := add_le_add (hG_bdd u P a b) (hG_bdd u P₀ a b)
          _ = 2 * M_eq := by ring
      have hstep1 : ‖∫ P : Fin F.spatialDim → ℝ, ψ_M P * (G u P a b - G u P₀ a b)‖ ≤
          ∫ P : Fin F.spatialDim → ℝ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
        change ‖ψ_M P * (G u P a b - G u P₀ a b)‖ = _
        rw [norm_mul]; dsimp [ψ_M]
        rw [Complex.norm_real, Real.norm_of_nonneg
          (Finset.prod_nonneg fun i _ => fejer1D_nonneg hM_pos _)]
      -- Split integral over `C_δ` and `C_δᶜ`
      have hsplit : (∫ P : Fin F.spatialDim → ℝ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) =
          (∫ P in C_δ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) +
          (∫ P in C_δᶜ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) :=
        (integral_add_compl hC_meas hnorm_int).symm
      -- Inside `C_δ`: Hölder-1/2 gives `‖G u P a b - G u P₀ a b‖ ≤ ε₀ / 12`
      have hin_bd : (∫ P in C_δ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) ≤
          I_M ^ F.spatialDim * (ε₀ / 12) := by
        have hpt_in : ∀ P ∈ C_δ, ‖G u P a b - G u P₀ a b‖ ≤ ε₀ / 12 := by
          intro P hP
          have hdiff_sq : (∑ i, (P i - P₀ i) ^ 2) ≤ (F.spatialDim : ℝ) * δ ^ 2 := by
            calc ∑ i : Fin F.spatialDim, (P i - P₀ i) ^ 2
                ≤ ∑ _i : Fin F.spatialDim, δ ^ 2 := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hi := hP i (Set.mem_univ i)
                  have habs : |P i - P₀ i| ≤ δ := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
                  rw [← sq_abs (P i - P₀ i)]
                  exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ = (F.spatialDim : ℝ) * δ ^ 2 := by simp
          have hP0_R : (∑ i, (P₀ i) ^ 2) ≤ (δ₀ + 2) ^ 2 := by
            have : (∑ i, (P₀ i) ^ 2) ≤ δ₀ ^ 2 := hP₀; nlinarith
          have hP_R : (∑ i, (P i) ^ 2) ≤ (δ₀ + 2) ^ 2 := by
            have hdiff1 : (∑ i, (P i - P₀ i) ^ 2) ≤ 1 := by
              have h1 : δ ≤ 1 / Real.sqrt (F.spatialDim : ℝ) := min_le_left _ _
              have h2 := pow_le_pow_left₀ hδ_pos.le h1 2
              rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at h2
              have h3 := mul_le_mul_of_nonneg_left h2 hd_pos.le
              rw [mul_one_div_cancel hd_pos.ne'] at h3
              exact hdiff_sq.trans h3
            have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ P₀ (fun i => P i - P₀ i)
            have hexp : (∑ i, (P i) ^ 2) =
                (∑ i, (P₀ i) ^ 2) + 2 * (∑ i, P₀ i * (P i - P₀ i)) + (∑ i, (P i - P₀ i) ^ 2) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            have hs0 : Real.sqrt (∑ i, (P₀ i) ^ 2) ≤ δ₀ := by
              rw [Real.sqrt_le_iff]; exact ⟨hδ₀_pos.le, hP₀⟩
            have hs1 : Real.sqrt (∑ i, (P i - P₀ i) ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hdiff1
            have hcs2 : (∑ i, P₀ i * (P i - P₀ i)) ≤ δ₀ * 1 :=
              hcs.trans (mul_le_mul hs0 hs1 (Real.sqrt_nonneg _) hδ₀_pos.le)
            have hP₀_le : (∑ i, (P₀ i) ^ 2) ≤ δ₀ ^ 2 := hP₀
            nlinarith
          have hh := hHold u P P₀ hP_R hP0_R a b
          have hsqrt_le : Real.sqrt (Real.sqrt (∑ i, (P i - P₀ i) ^ 2)) ≤ ε₀ / (12 * L_eq) := by
            have h1 : δ ≤ (ε₀ / (12 * L_eq)) ^ 2 / Real.sqrt (F.spatialDim : ℝ) := min_le_right _ _
            have h2 : Real.sqrt (∑ i, (P i - P₀ i) ^ 2) ≤ (ε₀ / (12 * L_eq)) ^ 2 := by
              rw [Real.sqrt_le_iff]
              refine ⟨by positivity, ?_⟩
              have hsq := pow_le_pow_left₀ hδ_pos.le h1 2
              rw [div_pow, Real.sq_sqrt hd_pos.le] at hsq
              have hm := mul_le_mul_of_nonneg_left hsq hd_pos.le
              rw [mul_div_cancel₀ _ hd_pos.ne'] at hm
              exact hdiff_sq.trans hm
            calc Real.sqrt (Real.sqrt (∑ i, (P i - P₀ i) ^ 2))
                ≤ Real.sqrt ((ε₀ / (12 * L_eq)) ^ 2) := Real.sqrt_le_sqrt h2
              _ = ε₀ / (12 * L_eq) := Real.sqrt_sq (by positivity)
          calc ‖G u P a b - G u P₀ a b‖
              ≤ L_eq * Real.sqrt (Real.sqrt (∑ i, (P i - P₀ i) ^ 2)) := hh
            _ ≤ L_eq * (ε₀ / (12 * L_eq)) := mul_le_mul_of_nonneg_left hsqrt_le hL_eq.le
            _ = ε₀ / 12 := by field_simp [hL_eq.ne']
        calc ∫ P in C_δ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖
            ≤ ∫ P in C_δ, (∏ i, fejer1D M (P i - P₀ i)) * (ε₀ / 12) := by
              refine setIntegral_mono_on hnorm_int.integrableOn (hψR_int.mul_const _).integrableOn hC_meas
                fun P hP => mul_le_mul_of_nonneg_left (hpt_in P hP)
                  (Finset.prod_nonneg fun i _ => fejer1D_nonneg hM_pos _)
          _ ≤ ∫ P : Fin F.spatialDim → ℝ, (∏ i, fejer1D M (P i - P₀ i)) * (ε₀ / 12) :=
              setIntegral_le_integral (hψR_int.mul_const _)
                (Filter.Eventually.of_forall fun P => mul_nonneg
                  (Finset.prod_nonneg fun i _ => fejer1D_nonneg hM_pos _) (by positivity))
          _ = I_M ^ F.spatialDim * (ε₀ / 12) := by rw [integral_mul_const, hψ_int_val]
      -- Outside `C_δ`: union bound over coordinates `i₀ : Fin d`
      have hout_bd : (∫ P in C_δᶜ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) ≤
          I_M ^ F.spatialDim * (ε₀ / 12) := by
        -- First bound `‖G u P - G u P₀‖ ≤ 2 M_eq`
        have h1 : (∫ P in C_δᶜ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) ≤
            (2 * M_eq) * (∫ P in C_δᶜ, ∏ i, fejer1D M (P i - P₀ i)) := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on hnorm_int.integrableOn (hψR_int.const_mul _).integrableOn
            hC_meas.compl fun P _ => ?_
          rw [mul_comm (2 * M_eq)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => fejer1D_nonneg hM_pos _)
          calc ‖G u P a b - G u P₀ a b‖ ≤ ‖G u P a b‖ + ‖G u P₀ a b‖ := norm_sub_le _ _
            _ ≤ M_eq + M_eq := add_le_add (hG_bdd u P a b) (hG_bdd u P₀ a b)
            _ = 2 * M_eq := by ring
        -- Pointwise union bound: `1_{C_δᶜ} ≤ ∑ i₀, 1_{P i₀ - P₀ i₀ ∉ [-δ, δ]}`
        let tail_ind : Fin F.spatialDim → (Fin F.spatialDim → ℝ) → ℝ := fun i₀ P =>
          ∏ i : Fin F.spatialDim,
            if i = i₀ then Set.indicator (Set.Icc (-δ) δ)ᶜ (fejer1D M) (P i - P₀ i)
            else fejer1D M (P i - P₀ i)
        have htail_int : ∀ i₀ : Fin F.spatialDim, Integrable (tail_ind i₀) volume := fun i₀ => by
          refine Integrable.fintype_prod (f := fun i t =>
            if i = i₀ then Set.indicator (Set.Icc (-δ) δ)ᶜ (fejer1D M) (t - P₀ i)
            else fejer1D M (t - P₀ i)) fun i => ?_
          split_ifs
          · exact (hfej_int.indicator measurableSet_Icc.compl).comp_sub_right (P₀ i)
          · exact hfej_int.comp_sub_right (P₀ i)
        have htail_val : ∀ i₀ : Fin F.spatialDim,
            (∫ P : Fin F.spatialDim → ℝ, tail_ind i₀ P) * I_M ≤
              (4 / (Real.pi * M * δ)) * I_M ^ F.spatialDim := by
          intro i₀
          have hprod : (∫ P : Fin F.spatialDim → ℝ, tail_ind i₀ P) =
              ∏ i : Fin F.spatialDim,
                if i = i₀ then (∫ t in (Set.Icc (-δ) δ)ᶜ, fejer1D M t) else I_M := by
            dsimp [tail_ind]
            rw [integral_fintype_prod_volume_eq_prod (f := fun i t =>
              if i = i₀ then Set.indicator (Set.Icc (-δ) δ)ᶜ (fejer1D M) (t - P₀ i)
              else fejer1D M (t - P₀ i))]
            refine Finset.prod_congr rfl fun i _ => ?_
            split_ifs
            · rw [integral_sub_right_eq_self (Set.indicator (Set.Icc (-δ) δ)ᶜ (fejer1D M)) (P₀ i),
                integral_indicator measurableSet_Icc.compl]
            · exact integral_sub_right_eq_self (fejer1D M) (P₀ i)
          rw [hprod]
          have hmul_prod : (∏ i : Fin F.spatialDim,
              if i = i₀ then (∫ t in (Set.Icc (-δ) δ)ᶜ, fejer1D M t) else I_M) * I_M =
              (∫ t in (Set.Icc (-δ) δ)ᶜ, fejer1D M t) * I_M ^ F.spatialDim := by
            have hpow : (∏ _j ∈ Finset.univ.erase i₀, I_M) * I_M = I_M ^ F.spatialDim := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin, ← pow_succ, Nat.sub_add_cancel hd_pos_nat]
            have hsplit_p : (∏ i : Fin F.spatialDim,
                if i = i₀ then (∫ t in (Set.Icc (-δ) δ)ᶜ, fejer1D M t) else I_M) =
                (∫ t in (Set.Icc (-δ) δ)ᶜ, fejer1D M t) * ∏ j ∈ Finset.univ.erase i₀, I_M := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              simp only [↓reduceIte]
              congr 1
              refine Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
            rw [hsplit_p, mul_assoc, hpow]
          rw [hmul_prod]
          exact mul_le_mul_of_nonneg_right (hfej_out δ hδ_pos) hI_pow_pos.le
        have htail_sum : (∫ P in C_δᶜ, ∏ i, fejer1D M (P i - P₀ i)) ≤
            ∑ i₀ : Fin F.spatialDim, ∫ P : Fin F.spatialDim → ℝ, tail_ind i₀ P := by
          have hsum_tail_int : ∀ S : Finset (Fin F.spatialDim),
              Integrable (fun P => ∑ i₀ ∈ S, tail_ind i₀ P) volume ∧
              (∫ P, (∑ i₀ ∈ S, tail_ind i₀ P)) = ∑ i₀ ∈ S, ∫ P, tail_ind i₀ P := by
            intro S; induction S using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact ⟨(htail_int a).add ih.1, by rw [integral_add (htail_int a) ih.1, ih.2]⟩
          rw [← integral_indicator hC_meas.compl, ← (hsum_tail_int Finset.univ).2]
          refine integral_mono (hψR_int.indicator hC_meas.compl)
            (hsum_tail_int Finset.univ).1 fun P => ?_
          by_cases hP : P ∈ C_δᶜ
          · rw [Set.indicator_of_mem hP]
            have hex : ∃ i₀ : Fin F.spatialDim, P i₀ - P₀ i₀ ∉ Set.Icc (-δ) δ := by
              by_contra hall; push Not at hall
              exact hP (fun i _ => ⟨by linarith [(hall i).1], by linarith [(hall i).2]⟩)
            obtain ⟨i₀, hi₀⟩ := hex
            have heq : tail_ind i₀ P = ∏ i, fejer1D M (P i - P₀ i) := by
              dsimp [tail_ind]; refine Finset.prod_congr rfl fun i _ => ?_
              split_ifs with h
              · subst h; exact Set.indicator_of_mem hi₀ _
              · rfl
            rw [← heq]
            exact Finset.single_le_sum (f := fun j => tail_ind j P) (fun j _ => by
              dsimp [tail_ind]
              exact Finset.prod_nonneg fun i _ => by
                split_ifs
                · exact Set.indicator_nonneg (fun _ _ => fejer1D_nonneg hM_pos _) _
                · exact fejer1D_nonneg hM_pos _) (Finset.mem_univ i₀)
          · rw [Set.indicator_of_notMem hP]
            exact Finset.sum_nonneg fun j _ => by
              dsimp [tail_ind]
              exact Finset.prod_nonneg fun i _ => by
                split_ifs
                · exact Set.indicator_nonneg (fun _ _ => fejer1D_nonneg hM_pos _) _
                · exact fejer1D_nonneg hM_pos _
        have htail_I : (∫ P in C_δᶜ, ∏ i, fejer1D M (P i - P₀ i)) * I_M ≤
            (F.spatialDim : ℝ) * (4 / (Real.pi * M * δ)) * I_M ^ F.spatialDim := by
          calc (∫ P in C_δᶜ, ∏ i, fejer1D M (P i - P₀ i)) * I_M
              ≤ (∑ i₀ : Fin F.spatialDim, ∫ P, tail_ind i₀ P) * I_M :=
                mul_le_mul_of_nonneg_right htail_sum hI_M_pos.le
            _ = ∑ i₀ : Fin F.spatialDim, (∫ P, tail_ind i₀ P) * I_M := Finset.sum_mul ..
            _ ≤ ∑ _i₀ : Fin F.spatialDim, (4 / (Real.pi * M * δ)) * I_M ^ F.spatialDim :=
                Finset.sum_le_sum fun i₀ _ => htail_val i₀
            _ = (F.spatialDim : ℝ) * (4 / (Real.pi * M * δ)) * I_M ^ F.spatialDim := by simp; ring
        have htail_div : (∫ P in C_δᶜ, ∏ i, fejer1D M (P i - P₀ i)) ≤
            (16 * (F.spatialDim : ℝ) / (M * δ)) * I_M ^ F.spatialDim := by
          have hle := (le_div_iff₀ hI_M_pos).mpr htail_I
          calc (∫ P in C_δᶜ, ∏ i, fejer1D M (P i - P₀ i))
              ≤ (F.spatialDim : ℝ) * (4 / (Real.pi * M * δ)) * I_M ^ F.spatialDim / I_M := hle
            _ ≤ (F.spatialDim : ℝ) * (4 / (Real.pi * M * δ)) * I_M ^ F.spatialDim / (1 / (4 * Real.pi)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hI_M_ge
            _ = (16 * (F.spatialDim : ℝ) / (M * δ)) * I_M ^ F.spatialDim := by
                field_simp [Real.pi_ne_zero, hM_pos.ne', hδ_pos.ne']; ring
        calc (∫ P in C_δᶜ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖)
            ≤ (2 * M_eq) * ((16 * (F.spatialDim : ℝ) / (M * δ)) * I_M ^ F.spatialDim) :=
              h1.trans (mul_le_mul_of_nonneg_left htail_div (by positivity))
          _ = I_M ^ F.spatialDim * (32 * M_eq * (F.spatialDim : ℝ) / (M * δ)) := by ring
          _ ≤ I_M ^ F.spatialDim * (ε₀ / 12) := by
              refine mul_le_mul_of_nonneg_left ?_ hI_pow_pos.le
              rw [div_le_div_iff₀ (mul_pos hM_pos hδ_pos) (by norm_num)]
              have hmul := (div_lt_iff₀ (mul_pos hε₀ hδ_pos)).mp hM_big
              linarith
      calc ‖∫ P : Fin F.spatialDim → ℝ, ψ_M P * (G u P a b - G u P₀ a b)‖
          ≤ (∫ P in C_δ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) +
            (∫ P in C_δᶜ, (∏ i, fejer1D M (P i - P₀ i)) * ‖G u P a b - G u P₀ a b‖) :=
              hstep1.trans_eq hsplit
        _ ≤ I_M ^ F.spatialDim * (ε₀ / 12) + I_M ^ F.spatialDim * (ε₀ / 12) :=
              add_le_add hin_bd hout_bd
        _ = I_M ^ F.spatialDim * (ε₀ / 6) := by ring
    -- Step 3b: Stone–Weierstrass polynomial approximation `p(s) = ∑_{k=1}^{M_deg} c_k s^k` of `chiSq` on `[0, 1]`
    set C_hat : ℝ := (∫ x : Fin F.spatialDim → ℝ, ‖ψ_hat x‖) + 1
    have hC_hat : 0 < C_hat := by
      dsimp [C_hat]; linarith [integral_nonneg (μ := volume) (f := fun x : Fin F.spatialDim → ℝ => ‖ψ_hat x‖) (fun _ => norm_nonneg _)]
    set ζ : ℝ := I_M ^ F.spatialDim * (ε₀ / 6) / (M_eq * C_hat)
    have hζ_pos : 0 < ζ := by positivity
    let f_chi : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun s => chiSq s.1, hchi_cont.comp_continuous continuous_subtype_val (fun s => s.2)⟩
    obtain ⟨poly, hpoly⟩ := exists_polynomial_near_continuousMap 0 1 f_chi (ζ / 2) (half_pos hζ_pos)
    have hpoly_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1, |poly.eval s - chiSq s| < ζ / 2 := by
      intro s hs
      have h1 := (ContinuousMap.norm_lt_iff _ (half_pos hζ_pos)).mp hpoly ⟨s, hs⟩
      simpa [f_chi, Real.norm_eq_abs, abs_sub_comm] using h1
    have hp0 : |poly.coeff 0| < ζ / 2 := by
      have h := hpoly_pt 0 ⟨le_rfl, zero_le_one⟩
      rwa [← Polynomial.coeff_zero_eq_eval_zero, hchi0, sub_zero] at h
    let M_deg : ℕ := poly.natDegree
    let coeffs : Fin M_deg → ℝ := fun k => poly.coeff (k.1 + 1)
    have hpoly_approx : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |chiSq s - ∑ k : Fin M_deg, coeffs k * s ^ (k.1 + 1)| ≤ ζ := by
      intro s hs
      have heval : poly.eval s = poly.coeff 0 + ∑ k : Fin M_deg, coeffs k * s ^ (k.1 + 1) := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
        congr 1
        exact (Fin.sum_univ_eq_sum_range (fun k => poly.coeff (k + 1) * s ^ (k + 1)) M_deg).symm
      have hsub : chiSq s - ∑ k : Fin M_deg, coeffs k * s ^ (k.1 + 1) =
          (chiSq s - poly.eval s) + poly.coeff 0 := by linarith
      rw [hsub]
      calc |(chiSq s - poly.eval s) + poly.coeff 0|
          ≤ |chiSq s - poly.eval s| + |poly.coeff 0| := abs_add_le _ _
        _ = |poly.eval s - chiSq s| + |poly.coeff 0| := by rw [abs_sub_comm]
        _ ≤ ζ / 2 + ζ / 2 := add_le_add (hpoly_pt s hs).le hp0.le
        _ = ζ := add_halves ζ
    -- Spectral pairing bound for `u' j` and `u₀`:
    have hpair_bd : ∀ u : ℝ, 0 < u →
        ‖(∫ P : Fin F.spatialDim → ℝ, ψ_M P * G u P a b) -
          ∑ k : Fin M_deg, (coeffs k : ℂ) *
            (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr u (k.1 + 1) a b x)‖ ≤
          I_M ^ F.spatialDim * (ε₀ / 6) := by
      intro u hu
      have hp := hpairing ψ_M ψ_hat K_M hK_compact hψ_cont hψhat_cont hψhat_supp hψ_int hψ_fourier
        M_deg coeffs ζ hζ_pos.le hpoly_approx u hu a b
      refine hp.trans ?_
      have hle : (∫ x, ‖ψ_hat x‖) ≤ C_hat := by dsimp [C_hat]; linarith
      calc ζ * M_eq * (∫ x, ‖ψ_hat x‖)
          ≤ ζ * M_eq * C_hat := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = I_M ^ F.spatialDim * (ε₀ / 6) := by
            dsimp [ζ]; field_simp [hM_eq.ne', hC_hat.ne']
    -- Step 3c: Dominated convergence on `K_M` for each `k : Fin M_deg`!
    have hpoly_tend : Tendsto (fun j : ℕ =>
        ∑ k : Fin M_deg, (coeffs k : ℂ) *
          (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr (u' j) (k.1 + 1) a b x))
        atTop (nhds (∑ k : Fin M_deg, (coeffs k : ℂ) *
          (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr u₀ (k.1 + 1) a b x))) := by
      have heach_k : ∀ k : Fin M_deg, Tendsto (fun j : ℕ =>
          (coeffs k : ℂ) * (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr (u' j) (k.1 + 1) a b x))
          atTop (nhds ((coeffs k : ℂ) *
            (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr u₀ (k.1 + 1) a b x))) := by
        intro k
        refine Tendsto.const_mul (coeffs k : ℂ) ?_
        obtain ⟨B_k, hB_k⟩ := heuc_bdd K_M hK_compact (k.1 + 1) (Nat.succ_pos _) a b
        have hψhat_int : Integrable (fun x : Fin F.spatialDim → ℝ => ‖ψ_hat x‖) volume := by
          have hcomp : HasCompactSupport (fun x : Fin F.spatialDim → ℝ => ‖ψ_hat x‖) :=
            HasCompactSupport.of_support_subset_isCompact hK_compact (fun x hx => by
              by_contra hnot; exact hx (by simp [hψhat_supp x hnot]))
          exact hψhat_cont.norm.integrable_of_hasCompactSupport hcomp
        refine tendsto_integral_of_dominated_convergence (fun x => (max B_k 0) * ‖ψ_hat x‖) ?_
          (hψhat_int.const_mul _) ?_ ?_
        · intro j
          exact (hψhat_cont.measurable.mul (heuc_meas (u' j) (k.1 + 1) (Nat.succ_pos _) a b)).aestronglyMeasurable
        · intro j
          filter_upwards with x
          by_cases hx : x ∈ K_M
          · rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hB_k j x hx).trans (le_max_left _ _)) (norm_nonneg _)
          · simp [hψhat_supp x hx]
        · filter_upwards with x
          exact (heuc_tend (k.1 + 1) (Nat.succ_pos _) a b x).const_mul (ψ_hat x)
      have hgen : ∀ S : Finset (Fin M_deg), Tendsto (fun j : ℕ =>
          ∑ k ∈ S, (coeffs k : ℂ) * (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr (u' j) (k.1 + 1) a b x))
          atTop (nhds (∑ k ∈ S, (coeffs k : ℂ) *
            (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr u₀ (k.1 + 1) a b x))) := by
        intro S; induction S using Finset.induction with
        | empty => simp [tendsto_const_nhds]
        | insert a' s ha' ih => simp_rw [Finset.sum_insert ha']; exact (heach_k a').add ih
      exact hgen Finset.univ
    -- Combine the 5 triangle-inequality pieces!
    obtain ⟨J_p, hJ_p⟩ := Metric.tendsto_atTop.mp hpoly_tend (I_M ^ F.spatialDim * (ε₀ / 6)) (by positivity)
    refine ⟨J_p, fun j hj => ?_⟩
    rw [dist_eq_norm]
    have h5 : ‖(I_M ^ F.spatialDim : ℂ) * (G (u' j) P₀ a b - G u₀ P₀ a b)‖ <
        I_M ^ F.spatialDim * ε₀ := by
      set A₁ := (I_M ^ F.spatialDim : ℂ) * G (u' j) P₀ a b
      set A₂ := ∫ P : Fin F.spatialDim → ℝ, ψ_M P * G (u' j) P a b
      set A₃ := ∑ k : Fin M_deg, (coeffs k : ℂ) *
        (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr (u' j) (k.1 + 1) a b x)
      set A₄ := ∑ k : Fin M_deg, (coeffs k : ℂ) *
        (∫ x : Fin F.spatialDim → ℝ, ψ_hat x * eucCorr u₀ (k.1 + 1) a b x)
      set A₅ := ∫ P : Fin F.spatialDim → ℝ, ψ_M P * G u₀ P a b
      set A₆ := (I_M ^ F.spatialDim : ℂ) * G u₀ P₀ a b
      have hdecomp : (I_M ^ F.spatialDim : ℂ) * (G (u' j) P₀ a b - G u₀ P₀ a b) =
          (A₁ - A₂) + (A₂ - A₃) + (A₃ - A₄) + (A₄ - A₅) + (A₅ - A₆) := by dsimp [A₁, A₆]; ring
      rw [hdecomp]
      have h12 : ‖A₁ - A₂‖ ≤ I_M ^ F.spatialDim * (ε₀ / 6) := by
        rw [norm_sub_rev]; exact happrox_id (u' j)
      have h23 : ‖A₂ - A₃‖ ≤ I_M ^ F.spatialDim * (ε₀ / 6) := hpair_bd (u' j) (hu'_pos j)
      have h34 : ‖A₃ - A₄‖ < I_M ^ F.spatialDim * (ε₀ / 6) := by
        simpa [dist_eq_norm] using hJ_p j hj
      have h45 : ‖A₄ - A₅‖ ≤ I_M ^ F.spatialDim * (ε₀ / 6) := by
        rw [norm_sub_rev]; exact hpair_bd u₀ hu₀
      have h56 : ‖A₅ - A₆‖ ≤ I_M ^ F.spatialDim * (ε₀ / 6) := happrox_id u₀
      have htri := norm_add_le ((A₁ - A₂) + (A₂ - A₃) + (A₃ - A₄) + (A₄ - A₅)) (A₅ - A₆)
      have htri2 := norm_add_le ((A₁ - A₂) + (A₂ - A₃) + (A₃ - A₄)) (A₄ - A₅)
      have htri3 := norm_add_le ((A₁ - A₂) + (A₂ - A₃)) (A₃ - A₄)
      have htri4 := norm_add_le (A₁ - A₂) (A₂ - A₃)
      have hpos_eps : 0 < I_M ^ F.spatialDim * (ε₀ / 6) := by positivity
      linarith
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hI_M_pos.le] at h5
    exact lt_of_mul_lt_mul_left h5 hI_pow_pos.le
  -- Step 4: Upgrade pointwise convergence to uniform convergence on compact `B_δ₀` via finite ε-net!
  set c₁ : ℝ := c_loc / (8 * (2 * Real.pi) ^ F.spatialDim)
  have hc₁_pos : 0 < c₁ := by positivity
  set r_unif : ℝ := c₁ / (2 * (N : ℝ))
  have hr_unif : 0 < r_unif := by positivity
  obtain ⟨L_B, hL_B, hHold_B⟩ := hG_holder δ₀ hδ₀_pos
  set δ_net : ℝ := (r_unif / (3 * L_B)) ^ 2 / Real.sqrt (F.spatialDim : ℝ)
  have hδ_net : 0 < δ_net := by positivity
  have hcov_B : B_δ₀ ⊆ ⋃ Q ∈ B_δ₀, Metric.ball Q δ_net :=
    fun P hP => Set.mem_iUnion₂.mpr ⟨P, hP, Metric.mem_ball_self hδ_net⟩
  obtain ⟨S_net, hS_sub, hS_fin, hS_cov⟩ := hB_compact.elim_finite_subcover_image
    (fun Q _ => Metric.isOpen_ball) hcov_B
  have hnet_wait : ∃ J_u : ℕ, ∀ j : ℕ, J_u ≤ j → ∀ Q ∈ S_net, ∀ a b : Fin N,
      ‖G (u' j) Q a b - G u₀ Q a b‖ < r_unif / 3 := by
    have hpt_idx : ∀ Q ∈ S_net, ∀ a b : Fin N, ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
        ‖G (u' j) Q a b - G u₀ Q a b‖ < r_unif / 3 := fun Q hQ a b => by
      obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hG_pointwise Q (hS_sub hQ) a b)
        (r_unif / 3) (by positivity)
      exact ⟨J, fun j hj => by simpa [dist_eq_norm] using hJ j hj⟩
    classical
    let Jfun : (Fin F.spatialDim → ℝ) × Fin N × Fin N → ℕ := fun p =>
      if h : p.1 ∈ S_net then Classical.choose (hpt_idx p.1 h p.2.1 p.2.2) else 0
    refine ⟨(hS_fin.toFinset ×ˢ (Finset.univ ×ˢ Finset.univ)).sup Jfun, fun j hj Q hQ a b => ?_⟩
    have hmem : (Q, a, b) ∈ hS_fin.toFinset ×ˢ (Finset.univ ×ˢ Finset.univ) :=
      Finset.mem_product.mpr ⟨hS_fin.mem_toFinset.mpr hQ,
        Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩⟩
    have hle : Jfun (Q, a, b) ≤ j := (Finset.le_sup hmem).trans hj
    dsimp [Jfun] at hle; rw [dif_pos hQ] at hle
    exact Classical.choose_spec (hpt_idx Q hQ a b) j hle
  obtain ⟨J_u, hJ_u⟩ := hnet_wait
  obtain ⟨J_tr, hJ_tr⟩ := Filter.eventually_atTop.mp htrQ_bd
  obtain ⟨J_ub, hJ_ub⟩ := Filter.eventually_atTop.mp hfiber_ub
  set j₀ : ℕ := max J_u (max J_tr J_ub)
  have hj₀_u : J_u ≤ j₀ := le_max_left _ _
  have hj₀_tr : J_tr ≤ j₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hj₀_ub : J_ub ≤ j₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 5: Markov shows `∃ P ∈ B_δ₀` with `2 * C_star^2 * trQ j₀ P ≤ c_loc / 2`!
  have hgood_ex : ∃ P ∈ B_δ₀, 2 * C_star ^ 2 * trQ j₀ P ≤ c_loc / 2 := by
    by_contra hnone; push Not at hnone
    have hlb : ∀ P ∈ B_δ₀, c_loc / (4 * C_star ^ 2) ≤ trQ j₀ P := fun P hP => by
      have h := hnone P hP
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * C_star ^ 2)]
      linarith
    have hint_lb : (c_loc / (4 * C_star ^ 2)) * volB ≤ ∫ P in B_δ₀, trQ j₀ P := by
      calc (c_loc / (4 * C_star ^ 2)) * volB
          = ∫ _P in B_δ₀, c_loc / (4 * C_star ^ 2) := by
            rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
        _ ≤ ∫ P in B_δ₀, trQ j₀ P :=
            setIntegral_mono_on (integrableOn_const hB_compact.measure_lt_top.ne)
              (htrQ_int j₀) hB_meas hlb
    have hint_ub := hJ_tr j₀ hj₀_tr
    have hε_sq : 2 * (2 * Real.pi) ^ F.spatialDim * ε ^ 2 = c_loc * volB / (16 * C_star ^ 2) := by
      dsimp [ε]
      rw [Real.sq_sqrt (by positivity)]
      have hpi : (2 * Real.pi) ^ F.spatialDim ≠ 0 := by positivity
      field_simp [hpi, hC_star.ne']; ring
    have hbad : (c_loc / (4 * C_star ^ 2)) * volB ≤ c_loc * volB / (16 * C_star ^ 2) :=
      hint_lb.trans (hint_ub.trans_eq hε_sq)
    have hpos_val : 0 < c_loc * volB / (16 * C_star ^ 2) := by positivity
    have heq4 : (c_loc / (4 * C_star ^ 2)) * volB = 4 * (c_loc * volB / (16 * C_star ^ 2)) := by
      field_simp [hC_star.ne']; ring
    linarith
  obtain ⟨P_good, hP_good_B, hP_good_tr⟩ := hgood_ex
  -- Lower bound: `c₁ ≤ secondEigenvalue (G (u' j₀) P_good)` via `secondEigenvalue_gram_ge`!
  have h2_ge : c₁ ≤ secondEigenvalue (G (u' j₀) P_good) := by
    refine secondEigenvalue_gram_ge hN1 (hφ₁_n j₀) (hφ₂_n j₀) (hφ_orth j₀)
      (fun a => v_fib (u' j₀) a P_good) hc₁_pos ?_
    intro ψ hψ_span hψ_norm
    have hlb := hspan_lb j₀ P_good hP_good_B ψ hψ_span hψ_norm
    have hub := hJ_ub j₀ hj₀_ub P_good hP_good_B ψ hψ_span hψ_norm
    have hsum_ge : c_loc / 2 ≤ 4 * (2 * Real.pi) ^ F.spatialDim *
        ∑ a : Fin N, ‖@inner ℂ _ _ ψ (v_fib (u' j₀) a P_good)‖ ^ 2 := by
      linarith
    have hdiv := (div_le_iff₀' (by positivity : (0 : ℝ) < 4 * (2 * Real.pi) ^ F.spatialDim)).mpr hsum_ge
    have hc1_eq : c₁ = (c_loc / 2) / (4 * (2 * Real.pi) ^ F.spatialDim) := by
      dsimp [c₁]; field_simp [(by positivity : (2 * Real.pi) ^ F.spatialDim ≠ 0)]; ring
    rwa [hc1_eq]
  -- Upper bound: `secondEigenvalue (G (u' j₀) P_good) ≤ c₁ / 2` via uniform approximation + rank 1!
  obtain ⟨Q_net, hQ_net, hP_close⟩ := Set.mem_iUnion₂.mp (hS_cov hP_good_B)
  have hdiff_unif : ∀ a b : Fin N, ‖G (u' j₀) P_good a b - G u₀ P_good a b‖ ≤ r_unif := by
    intro a b
    have hdist_sq : (∑ i, (P_good i - Q_net i) ^ 2) ≤ (F.spatialDim : ℝ) * δ_net ^ 2 := by
      calc ∑ i : Fin F.spatialDim, (P_good i - Q_net i) ^ 2
          ≤ ∑ _i : Fin F.spatialDim, δ_net ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : |P_good i - Q_net i| < δ_net := by
              have := (dist_pi_lt_iff hδ_net).mp hP_close i
              simpa [Real.dist_eq] using this
            rw [← sq_abs (P_good i - Q_net i)]
            exact pow_le_pow_left₀ (abs_nonneg _) hi.le 2
        _ = (F.spatialDim : ℝ) * δ_net ^ 2 := by simp
    have hsqrt_net : Real.sqrt (Real.sqrt (∑ i, (P_good i - Q_net i) ^ 2)) ≤ r_unif / (3 * L_B) := by
      have h2 : Real.sqrt (∑ i, (P_good i - Q_net i) ^ 2) ≤ (r_unif / (3 * L_B)) ^ 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        calc ∑ i, (P_good i - Q_net i) ^ 2
            ≤ (F.spatialDim : ℝ) * δ_net ^ 2 := hdist_sq
          _ = ((r_unif / (3 * L_B)) ^ 2) ^ 2 := by
              dsimp [δ_net]; rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
      calc Real.sqrt (Real.sqrt (∑ i, (P_good i - Q_net i) ^ 2))
          ≤ Real.sqrt ((r_unif / (3 * L_B)) ^ 2) := Real.sqrt_le_sqrt h2
        _ = r_unif / (3 * L_B) := Real.sqrt_sq (by positivity)
    have h1 : ‖G (u' j₀) P_good a b - G (u' j₀) Q_net a b‖ ≤ r_unif / 3 := by
      calc ‖G (u' j₀) P_good a b - G (u' j₀) Q_net a b‖
          ≤ L_B * Real.sqrt (Real.sqrt (∑ i, (P_good i - Q_net i) ^ 2)) :=
            hHold_B (u' j₀) P_good Q_net hP_good_B (hS_sub hQ_net) a b
        _ ≤ L_B * (r_unif / (3 * L_B)) := mul_le_mul_of_nonneg_left hsqrt_net hL_B.le
        _ = r_unif / 3 := by field_simp [hL_B.ne']
    have h2 : ‖G (u' j₀) Q_net a b - G u₀ Q_net a b‖ ≤ r_unif / 3 := (hJ_u j₀ hj₀_u Q_net hQ_net a b).le
    have h3 : ‖G u₀ Q_net a b - G u₀ P_good a b‖ ≤ r_unif / 3 := by
      rw [norm_sub_rev]
      calc ‖G u₀ P_good a b - G u₀ Q_net a b‖
          ≤ L_B * Real.sqrt (Real.sqrt (∑ i, (P_good i - Q_net i) ^ 2)) :=
            hHold_B u₀ P_good Q_net hP_good_B (hS_sub hQ_net) a b
        _ ≤ L_B * (r_unif / (3 * L_B)) := mul_le_mul_of_nonneg_left hsqrt_net hL_B.le
        _ = r_unif / 3 := by field_simp [hL_B.ne']
    have hsplit : G (u' j₀) P_good a b - G u₀ P_good a b =
        (G (u' j₀) P_good a b - G (u' j₀) Q_net a b) +
        (G (u' j₀) Q_net a b - G u₀ Q_net a b) +
        (G u₀ Q_net a b - G u₀ P_good a b) := by ring
    rw [hsplit]
    have ht1 := norm_add_le ((G (u' j₀) P_good a b - G (u' j₀) Q_net a b) +
        (G (u' j₀) Q_net a b - G u₀ Q_net a b)) (G u₀ Q_net a b - G u₀ P_good a b)
    have ht2 := norm_add_le (G (u' j₀) P_good a b - G (u' j₀) Q_net a b)
        (G (u' j₀) Q_net a b - G u₀ Q_net a b)
    linarith
  have h2_le0 : secondEigenvalue (G u₀ P_good) ≤ 0 := by
    obtain ⟨e₀, coeff, hcoeff⟩ := hrank1 P_good hP_good_B
    exact secondEigenvalue_rank_one_le_zero (fun a => v_fib u₀ a P_good) e₀ coeff hcoeff
  have h2_lip : |secondEigenvalue (G (u' j₀) P_good) - secondEigenvalue (G u₀ P_good)| ≤
      (N : ℝ) * r_unif :=
    secondEigenvalue_lip (G (u' j₀) P_good) (G u₀ P_good) hr_unif.le hdiff_unif
  have hNr : (N : ℝ) * r_unif = c₁ / 2 := by
    dsimp [r_unif]; field_simp [hN_pos.ne']
  linarith [(abs_le.mp h2_lip).2]

end ContinuumAnalyticMass
