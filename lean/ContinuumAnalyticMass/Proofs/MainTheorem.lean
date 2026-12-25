-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ContinuumAnalyticMass.Defs.Core
public import ContinuumAnalyticMass.External.AnalyticImplicit
public import ContinuumAnalyticMass.Proofs.ComplexPairCont
public import ContinuumAnalyticMass.Proofs.CrossLemma
public import ContinuumAnalyticMass.Proofs.ReciprocalStieltjes
public import ContinuumAnalyticMass.Proofs.SpectralGap

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

/-!
# Section 4.3 & Main Theorem: Proposition 4.3 (`ana:mono`) and Theorem 1.1 (`thm:main`)

1. **Helper `analyticAt_of_differentiableOn_prod_C`:** Converts joint complex differentiability
   `DifferentiableOn ℂ (Function.uncurry F) (Metric.ball u₀ R₁ ×ˢ Metric.ball z₀ R₂)` into
   `AnalyticAt ℂ (Function.uncurry F) (u₀, z₀)` via iterated 1D Cauchy power series and explicit
   homogeneous multilinear polynomials on `ℂ × ℂ`.
2. **Proposition 4.3 (`prop_4_3_growth_and_strict_mono`):**
   - For planar 2D Ising (Family (A)), proves `m(u) → ∞` as `u → ∞` via the `u^{8/15}` scaling bound.
   - For 3D Ising (Family (D)), proves `m(u) → ∞` as `u → ∞` via the scale-selection argument
     `r(R, u) = max {r ∈ {1,…,R} : u S_{β_c}(r) ≤ S(R)}` and `R / r(R, u) ≥ c₁ u^{1/(3 - p/2)}`.
   - Deduces strict monotonicity on `(0, ∞)` (and strict antitonicity on `(-∞, 0)`) from real
     analyticity, monotonicity, and nonconstancy via the identity theorem.
3. **Theorem 1.1 (`thm_1_1_real_analytic_and_strict_mono`):**
   Combines Propositions 2.3–2.4, Proposition 3.1, Lemma 4.1, Lemma 4.2, and the real-analytic
   implicit function theorem (`AnalyticAt.analyticAt_of_implicit_scalar`) to prove that `m(u)` is
   real-analytic and nondecreasing on `(0, ∞)` (and even, real-analytic, nonincreasing on
   `(-∞, 0)`) in all four families (A)–(D), and grows strictly to `∞` in the Ising families (A), (D).
-/

namespace ContinuumAnalyticMass

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

/-! ### Part 1: Joint `DifferentiableOn ℂ` on `ℂ × ℂ` implies `AnalyticAt ℂ` -/

/-- Auxiliary `n`-linear monomial map on `ℂ × ℂ` taking `(v₀, ..., v_{n-1})` to
`(∏_{i < j} (v_i).1) * (∏_{i ≥ j} (v_i).2)`. -/
private noncomputable def prodMonomialC (n : ℕ) (j : Fin (n + 1)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
    (fun i : Fin n => if i.1 < j.1 then ContinuousLinearMap.fst ℂ ℂ ℂ
      else ContinuousLinearMap.snd ℂ ℂ ℂ)

private lemma prodMonomialC_apply_diag (n : ℕ) (j : Fin (n + 1)) (du dz : ℂ) :
    prodMonomialC n j (fun _ : Fin n => (du, dz)) = du ^ j.1 * dz ^ (n - j.1) := by
  dsimp [prodMonomialC]
  rw [List.prod_ofFn]
  have hprod : (∏ i : Fin n,
      (if i.1 < j.1 then ContinuousLinearMap.fst ℂ ℂ ℂ
       else ContinuousLinearMap.snd ℂ ℂ ℂ) (du, dz)) =
      du ^ j.1 * dz ^ (n - j.1) := by
    have hsplit : (∏ i : Fin n, if i.1 < j.1 then du else dz) =
        (∏ _i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), du) *
        (∏ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < j.1), dz) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < j.1)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
      · refine Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2
    have hcard1 : (Finset.univ.filter (fun i : Fin n => i.1 < j.1)).card = j.1 := by
      have hj_le : j.1 ≤ n := Nat.le_of_lt_succ j.2
      have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < j.1)).card =
          (Finset.range j.1).card := by
        refine Finset.card_bij (fun (i : Fin n) _ => i.1)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h) ?_
        intro k hk
        have hklt : k < j.1 := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_of_lt_of_le hklt hj_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hcard2 : (Finset.univ.filter (fun i : Fin n => ¬ i.1 < j.1)).card = n - j.1 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n => i.1 < j.1)
      rw [hcard1, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    have hsimp : (∏ i : Fin n,
        (if i.1 < j.1 then ContinuousLinearMap.fst ℂ ℂ ℂ
         else ContinuousLinearMap.snd ℂ ℂ ℂ) (du, dz)) =
        ∏ i : Fin n, if i.1 < j.1 then du else dz := by
      refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
    rw [hsimp, hsplit, Finset.prod_const, Finset.prod_const, hcard1, hcard2]
  exact hprod

private lemma norm_prodMonomialC_le_one (n : ℕ) (j : Fin (n + 1)) :
    ‖prodMonomialC n j‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul]
  dsimp [prodMonomialC]
  rw [List.prod_ofFn, norm_prod]
  have hgen : ∀ S : Finset (Fin n),
      (∏ i ∈ S, ‖(if i.1 < j.1 then ContinuousLinearMap.fst ℂ ℂ ℂ
        else ContinuousLinearMap.snd ℂ ℂ ℂ) (v i)‖) ≤ ∏ i ∈ S, ‖v i‖ := by
    intro S; induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
      split_ifs
      · exact norm_fst_le (v a)
      · exact norm_snd_le (v a)
  exact hgen Finset.univ

set_option maxHeartbeats 600000 in
/-- Joint `DifferentiableOn ℂ` on a bidisc `B(u₀, R₁) × B(z₀, R₂)` implies `AnalyticAt ℂ` at
`(u₀, z₀)`. Proved via iterated 1D Cauchy power series and explicit homogeneous multilinear maps. -/
lemma analyticAt_of_differentiableOn_prod_C {u₀ z₀ : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (Function.uncurry F) (Metric.ball u₀ R₁ ×ˢ Metric.ball z₀ R₂)) :
    AnalyticAt ℂ (Function.uncurry F) (u₀, z₀) := by
  set s : ℝ := min (R₁ / 2) (R₂ / 2)
  have hs_pos : 0 < s := lt_min (half_pos hR₁) (half_pos hR₂)
  have hs_lt1 : s < R₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₁)
  have hs_lt2 : s < R₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR₂)
  let sNN : NNReal := ⟨s, hs_pos.le⟩
  have hsNN_pos : (0 : NNReal) < sNN := hs_pos
  have hcb_sub : Metric.closedBall u₀ s ×ˢ Metric.closedBall z₀ s ⊆
      Metric.ball u₀ R₁ ×ˢ Metric.ball z₀ R₂ :=
    Set.prod_mono (Metric.closedBall_subset_ball hs_lt1) (Metric.closedBall_subset_ball hs_lt2)
  have hcb_comp : IsCompact (Metric.closedBall u₀ s ×ˢ Metric.closedBall z₀ s) :=
    (isCompact_closedBall u₀ s).prod (isCompact_closedBall z₀ s)
  have hF_cont : ContinuousOn (Function.uncurry F) (Metric.closedBall u₀ s ×ˢ Metric.closedBall z₀ s) :=
    hF.continuousOn.mono hcb_sub
  obtain ⟨M, hM_bd⟩ := hcb_comp.exists_bound_of_continuousOn hF_cont
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hF_bdd : ∀ u ∈ Metric.closedBall u₀ s, ∀ z ∈ Metric.closedBall z₀ s, ‖F u z‖ ≤ M₀ :=
    fun u hu z hz => (hM_bd (u, z) ⟨hu, hz⟩).trans (le_max_left _ _)
  -- Step 1: 1D Cauchy coefficients `a k u` in the `z`-variable on `C(z₀, s)`
  let a : ℕ → ℂ → ℂ := fun k u =>
    cauchyPowerSeries (fun ζ => F u ζ) z₀ sNN k (fun _ => 1)
  have ha_eq_int : ∀ (k : ℕ) (u : ℂ),
      a k u = (2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (k + 1) * F u (z₀ + circleMap 0 s θ)) := by
    intro k u
    dsimp [a]
    rw [cauchyPowerSeries_apply]
    simp only [Finset.prod_const_one, one_mul, circleIntegral, deriv_circleMap, smul_eq_mul,
      circleMap_sub_center]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hs_coe : (sNN : ℝ) = s := rfl
    have hcm : circleMap z₀ s θ = z₀ + circleMap 0 s θ := by simp [circleMap]
    rw [hs_coe, hcm, one_div, pow_succ']; ring
  have ha_bdd : ∀ (k : ℕ) (u : ℂ), u ∈ Metric.closedBall u₀ s → ‖a k u‖ ≤ M₀ / s ^ k := by
    intro k u hu
    rw [ha_eq_int, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hint_bd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (k + 1) * F u (z₀ + circleMap 0 s θ))‖ ≤
        (s * (s⁻¹ ^ (k + 1) * M₀)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      have hns : ‖circleMap 0 s θ‖ = s := by rw [norm_circleMap_zero, abs_of_pos hs_pos]
      have hmem : z₀ + circleMap 0 s θ ∈ Metric.closedBall z₀ s := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hns]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hns, norm_pow, norm_inv, hns]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF_bdd u hu _ hmem) (by positivity)) hs_pos.le
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
        ≤ (2 * Real.pi)⁻¹ * ((s * (s⁻¹ ^ (k + 1) * M₀)) * |2 * Real.pi - 0|) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = M₀ / s ^ k := by
          rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_succ', inv_pow]
          field_simp [Real.pi_ne_zero, hs_pos.ne']
  -- Differentiability of `u ↦ a k u` on `Metric.closedBall u₀ s` (in fact on `Metric.ball u₀ R₁`!)
  have ha_diff : ∀ k : ℕ, DifferentiableOn ℂ (a k) (Metric.closedBall u₀ s) := by
    intro k v₀ hv₀
    -- `v₀ ∈ Metric.closedBall u₀ s ⊆ Metric.ball u₀ R₁`, so pick `δ_v > 0` with `B(v₀, δ_v) ⊆ B(u₀, R₁)`
    have hv₀_in : v₀ ∈ Metric.ball u₀ R₁ := Metric.closedBall_subset_ball hs_lt1 hv₀
    obtain ⟨δ_v, hδ_v, hball_v⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball v₀ hv₀_in
    -- Compact bound on `closedBall v₀ (δ_v / 2) × closedBall z₀ s`
    have hsub_v : Metric.closedBall v₀ (δ_v / 2) ×ˢ Metric.closedBall z₀ s ⊆
        Metric.ball u₀ R₁ ×ˢ Metric.ball z₀ R₂ :=
      Set.prod_mono ((Metric.closedBall_subset_ball (half_lt_self hδ_v)).trans hball_v)
        (Metric.closedBall_subset_ball hs_lt2)
    obtain ⟨M_v, hMv_bd⟩ := ((isCompact_closedBall v₀ (δ_v / 2)).prod (isCompact_closedBall z₀ s)).exists_bound_of_continuousOn
      (hF.continuousOn.mono hsub_v)
    set M_v0 : ℝ := max M_v 1
    have hMv0_pos : 0 < M_v0 := lt_of_lt_of_le one_pos (le_max_right _ _)
    let K_int : ℂ → ℝ → ℂ := fun u θ =>
      (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (k + 1) * F u (z₀ + circleMap 0 s θ))
    let K_int' : ℂ → ℝ → ℂ := fun u θ =>
      (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (k + 1) *
        deriv (fun v => F v (z₀ + circleMap 0 s θ)) u)
    have hcm_mem : ∀ θ : ℝ, z₀ + circleMap 0 s θ ∈ Metric.closedBall z₀ s := fun θ => by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hs_pos]
    have hFu_diff : ∀ θ : ℝ, DifferentiableOn ℂ (fun v => F v (z₀ + circleMap 0 s θ)) (Metric.ball u₀ R₁) :=
      fun θ v hv =>
        ((hF.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          (Set.mk_mem_prod hv (Metric.closedBall_subset_ball hs_lt2 (hcm_mem θ))))).comp v
            (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
    have hderiv_bd : ∀ u ∈ Metric.ball v₀ (δ_v / 4), ∀ θ : ℝ,
        ‖K_int' u θ‖ ≤ s * (s⁻¹ ^ (k + 1) * (M_v0 / (δ_v / 4))) := by
      intro u hu θ
      have hcb_u : Metric.closedBall u (δ_v / 4) ⊆ Metric.closedBall v₀ (δ_v / 2) := fun v hv => by
        rw [Metric.mem_closedBall] at hv ⊢; rw [Metric.mem_ball] at hu
        linarith [dist_triangle v u v₀]
      have hdu : ‖deriv (fun v => F v (z₀ + circleMap 0 s θ)) u‖ ≤ M_v0 / (δ_v / 4) := by
        rw [← Complex.cderiv_eq_deriv Metric.isOpen_ball (hFu_diff θ) (by positivity : 0 < δ_v / 4)
          (hcb_u.trans ((Metric.closedBall_subset_ball (half_lt_self hδ_v)).trans hball_v))]
        exact Complex.norm_cderiv_le (by positivity) fun v hv =>
          (hMv_bd (v, z₀ + circleMap 0 s θ) ⟨hcb_u (Metric.sphere_subset_closedBall hv), hcm_mem θ⟩).trans
            (le_max_left _ _)
      have hns : ‖circleMap 0 s θ‖ = s := by rw [norm_circleMap_zero, abs_of_pos hs_pos]
      dsimp [K_int']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hns, norm_pow, norm_inv, hns]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu (by positivity)) hs_pos.le
    have hK_cont : ∀ u ∈ Metric.ball v₀ (δ_v / 4), Continuous (K_int u) := fun u hu => by
      have hu_in : u ∈ Metric.ball u₀ R₁ := hball_v (Metric.ball_subset_ball (by linarith) hu)
      have hFu : Continuous (fun θ : ℝ => F u (z₀ + circleMap 0 s θ)) :=
        hF.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.add (continuous_circleMap 0 s)))
          (fun θ => Set.mk_mem_prod hu_in (Metric.closedBall_subset_ball hs_lt2 (hcm_mem θ)))
      exact (continuous_const.mul (continuous_circleMap 0 s)).mul
        ((((continuous_circleMap 0 s).inv₀ (fun _ => circleMap_ne_center hs_pos.ne')).pow (k + 1)).mul hFu)
    have hhas := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := K_int) (F' := K_int') (x₀ := v₀) (s := Metric.ball v₀ (δ_v / 4))
      (bound := fun _ : ℝ => s * (s⁻¹ ^ (k + 1) * (M_v0 / (δ_v / 4))))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < δ_v / 4))] with u hu
        exact (hK_cont u hu).aestronglyMeasurable)
      ((hK_cont v₀ (Metric.mem_ball_self (by positivity))).intervalIntegrable _ _)
      (by
        have hderiv_meas : Continuous (fun θ : ℝ => deriv (fun v => F v (z₀ + circleMap 0 s θ)) v₀) := by
          have heq : (fun θ : ℝ => deriv (fun v => F v (z₀ + circleMap 0 s θ)) v₀) =
              fun θ => (2 * Real.pi * Complex.I)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
                (Complex.I * circleMap 0 (δ_v / 4) φ) *
                  ((circleMap 0 (δ_v / 4) φ)⁻¹ ^ 2 * F (v₀ + circleMap 0 (δ_v / 4) φ) (z₀ + circleMap 0 s θ)) := by
            ext θ
            rw [← Complex.cderiv_eq_deriv Metric.isOpen_ball (hFu_diff θ) (by positivity : 0 < δ_v / 4)
              ((Metric.closedBall_subset_ball (by linarith : δ_v / 4 < δ_v)).trans hball_v)]
            unfold Complex.cderiv
            simp only [circleIntegral, deriv_circleMap, smul_eq_mul, circleMap_sub_center]
            congr 1
            refine intervalIntegral.integral_congr fun φ _ => ?_
            have h1 : circleMap v₀ (δ_v / 4) φ = v₀ + circleMap 0 (δ_v / 4) φ := by simp [circleMap]
            rw [h1]; ring
          rw [heq]
          refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi))
          have hF_p : Continuous (fun p : ℝ × ℝ => F (v₀ + circleMap 0 (δ_v / 4) p.2) (z₀ + circleMap 0 s p.1)) :=
            hF.continuousOn.comp_continuous
              ((continuous_const.add ((continuous_circleMap 0 (δ_v / 4)).comp continuous_snd)).prodMk
                (continuous_const.add ((continuous_circleMap 0 s).comp continuous_fst)))
              (fun p => Set.mk_mem_prod
                (hball_v (by
                  rw [Metric.mem_ball, dist_eq_norm]
                  change ‖v₀ + circleMap 0 (δ_v / 4) p.2 - v₀‖ < δ_v
                  rw [add_sub_cancel_left, norm_circleMap_zero,
                    abs_of_pos (by positivity : 0 < δ_v / 4)]
                  linarith))
                (Metric.closedBall_subset_ball hs_lt2 (hcm_mem p.1)))
          exact (continuous_const.mul ((continuous_circleMap 0 (δ_v / 4)).comp continuous_snd)).mul
            (((((continuous_circleMap 0 (δ_v / 4)).comp continuous_snd).inv₀
              (fun _ => circleMap_ne_center (by positivity))).pow 2).mul hF_p)
        exact ((continuous_const.mul (continuous_circleMap 0 s)).mul
          ((((continuous_circleMap 0 s).inv₀ (fun _ => circleMap_ne_center hs_pos.ne')).pow (k + 1)).mul
            hderiv_meas)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ _ u hu => hderiv_bd u hu θ)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ u hu => by
        have hu_in : u ∈ Metric.ball u₀ R₁ := hball_v (Metric.ball_subset_ball (by linarith) hu)
        have hhd := ((hFu_diff θ).differentiableAt (Metric.isOpen_ball.mem_nhds hu_in)).hasDerivAt
        exact (hhd.const_mul _).const_mul _)
    have hda : DifferentiableAt ℂ (a k) v₀ := by
      have heq : a k = fun u => (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), K_int u θ := by
        ext u; exact ha_eq_int k u
      rw [heq]
      exact (hhas.2.const_mul _).differentiableAt
    exact hda.differentiableWithinAt
  -- Step 2: 2D Cauchy coefficients `c j k` from expanding `a k` on `C(u₀, s)`
  let c : ℕ → ℕ → ℂ := fun j k => cauchyPowerSeries (a k) u₀ sNN j (fun _ => 1)
  have hc_bdd : ∀ j k : ℕ, ‖c j k‖ ≤ M₀ / s ^ (j + k) := by
    intro j k
    have hc_int : c j k = (2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (j + 1) * a k (u₀ + circleMap 0 s θ)) := by
      dsimp [c]
      rw [cauchyPowerSeries_apply]
      simp only [Finset.prod_const_one, one_mul, circleIntegral, deriv_circleMap, smul_eq_mul,
        circleMap_sub_center]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hs_coe : (sNN : ℝ) = s := rfl
      have hcm : circleMap u₀ s θ = u₀ + circleMap 0 s θ := by simp [circleMap]
      rw [hs_coe, hcm, one_div, pow_succ']; ring
    rw [hc_int, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hint_bd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * circleMap 0 s θ) * ((circleMap 0 s θ)⁻¹ ^ (j + 1) * a k (u₀ + circleMap 0 s θ))‖ ≤
        (s * (s⁻¹ ^ (j + 1) * (M₀ / s ^ k))) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      have hns : ‖circleMap 0 s θ‖ = s := by rw [norm_circleMap_zero, abs_of_pos hs_pos]
      have hmem : u₀ + circleMap 0 s θ ∈ Metric.closedBall u₀ s := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hns]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hns, norm_pow, norm_inv, hns]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha_bdd k _ hmem) (by positivity)) hs_pos.le
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
        ≤ (2 * Real.pi)⁻¹ * ((s * (s⁻¹ ^ (j + 1) * (M₀ / s ^ k))) * |2 * Real.pi - 0|) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = M₀ / s ^ (j + k) := by
          rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_succ', inv_pow, pow_add]
          field_simp [Real.pi_ne_zero, hs_pos.ne']
  -- Step 3: Build formal multilinear series `P : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ`
  let P : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ := fun n =>
    ∑ j : Fin (n + 1), c j.1 (n - j.1) • prodMonomialC n j
  have hP_norm : ∀ n : ℕ, ‖P n‖ ≤ ((n : ℝ) + 1) * M₀ / s ^ n := by
    intro n
    dsimp [P]
    calc ‖∑ j : Fin (n + 1), c j.1 (n - j.1) • prodMonomialC n j‖
        ≤ ∑ j : Fin (n + 1), ‖c j.1 (n - j.1) • prodMonomialC n j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (n + 1), M₀ / s ^ n := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul]
          have hj_add : j.1 + (n - j.1) = n := Nat.add_sub_cancel' (Nat.le_of_lt_succ j.2)
          have hcj := hc_bdd j.1 (n - j.1)
          rw [hj_add] at hcj
          calc ‖c j.1 (n - j.1)‖ * ‖prodMonomialC n j‖
              ≤ (M₀ / s ^ n) * 1 := mul_le_mul hcj (norm_prodMonomialC_le_one n j) (norm_nonneg _) (by positivity)
            _ = M₀ / s ^ n := mul_one _
      _ = ((n : ℝ) + 1) * M₀ / s ^ n := by simp; ring
  have hP_eval : ∀ (n : ℕ) (du dz : ℂ),
      P n (fun _ => (du, dz)) = ∑ j : Fin (n + 1), c j.1 (n - j.1) * du ^ j.1 * dz ^ (n - j.1) := by
    intro n du dz
    dsimp [P]
    rw [ContinuousMultilinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousMultilinearMap.smul_apply, smul_eq_mul, prodMonomialC_apply_diag, mul_assoc]
  -- Radius of `P` is at least `s / 2`
  let r_ser : NNReal := ⟨s / 2, (half_pos hs_pos).le⟩
  have hr_ser_pos : (0 : ENNReal) < (r_ser : ENNReal) := ENNReal.coe_pos.mpr (half_pos hs_pos)
  have hP_rad : (r_ser : ENNReal) ≤ P.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound P (2 * M₀) fun n => ?_
    have hpow : (r_ser : ℝ) ^ n = (s / 2) ^ n := rfl
    rw [hpow]
    calc ‖P n‖ * (s / 2) ^ n
        ≤ (((n : ℝ) + 1) * M₀ / s ^ n) * (s / 2) ^ n :=
          mul_le_mul_of_nonneg_right (hP_norm n) (by positivity)
      _ = ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n * M₀ := by
          have hsn : s ^ n ≠ 0 := pow_ne_zero n hs_pos.ne'
          rw [div_pow, one_div, inv_pow]; field_simp [hsn]
      _ ≤ 2 * M₀ := by
          have h2n : ((n : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ n := by
            clear hpow
            induction n with
            | zero => norm_num
            | succ k ih =>
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              calc ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
                _ ≤ 2 * (2 : ℝ) ^ k + 2 * (2 : ℝ) ^ k := by linarith
                _ = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          have hmul : ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n ≤ 2 := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
            exact h2n
          nlinarith
  -- Prove `HasFPowerSeriesOnBall (Function.uncurry F) P (u₀, z₀) r_ser`
  refine ⟨P, (r_ser : ENNReal), ⟨hP_rad, hr_ser_pos, ?_⟩⟩
  intro y hy
  have hy_lt : ‖y‖ < s / 2 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    exact ENNReal.coe_lt_coe.mp hy
  have hy1 : ‖y.1‖ < s / 2 := lt_of_le_of_lt (norm_fst_le y) hy_lt
  have hy2 : ‖y.2‖ < s / 2 := lt_of_le_of_lt (norm_snd_le y) hy_lt
  -- 1D Cauchy expansion in `z` at `u = u₀ + y.1`: `F (u₀ + y.1) (z₀ + y.2) = ∑' k, y.2^k * a k (u₀ + y.1)`
  have hu_mem : u₀ + y.1 ∈ Metric.closedBall u₀ s := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
  have hf_z_diff : DifferentiableOn ℂ (fun ζ => F (u₀ + y.1) ζ) (Metric.closedBall z₀ s) := fun ζ hζ =>
    ((hF.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      (Set.mk_mem_prod (Metric.closedBall_subset_ball hs_lt1 hu_mem)
        (Metric.closedBall_subset_ball hs_lt2 hζ)))).comp ζ
          ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  have hsum_z := (hf_z_diff.hasFPowerSeriesOnBall hsNN_pos).hasSum (y := y.2) (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (show ‖y.2‖ < s by linarith))
  have hsum_z' : HasSum (fun k : ℕ => a k (u₀ + y.1) * y.2 ^ k) (F (u₀ + y.1) (z₀ + y.2)) := by
    refine hsum_z.congr_fun fun k => ?_
    have h1 := (cauchyPowerSeries (fun ζ => F (u₀ + y.1) ζ) z₀ sNN k).map_smul_univ
      (fun _ => y.2) (fun _ => (1 : ℂ))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    dsimp [a]; rw [h1, mul_comm]
  -- 1D Cauchy expansion in `u` for each `k`: `a k (u₀ + y.1) = ∑' j, c j k * y.1^j`
  have hsum_u : ∀ k : ℕ, HasSum (fun j : ℕ => c j k * y.1 ^ j) (a k (u₀ + y.1)) := by
    intro k
    have hsu := ((ha_diff k).hasFPowerSeriesOnBall hsNN_pos).hasSum (y := y.1) (by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact ENNReal.coe_lt_coe.mpr (show ‖y.1‖ < s by linarith))
    refine hsu.congr_fun fun j => ?_
    have h1 := (cauchyPowerSeries (a k) u₀ sNN j).map_smul_univ (fun _ => y.1) (fun _ => (1 : ℂ))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    dsimp [c]; rw [h1, mul_comm]
  -- Absolute summability of `(j, k) ↦ c j k * y.1^j * y.2^k` on `ℕ × ℕ`
  have hsumm_prod : Summable (fun p : ℕ × ℕ => c p.1 p.2 * y.1 ^ p.1 * y.2 ^ p.2) := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => M₀ * (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) ?_ ?_
    · have hg1 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hprod := hg1.mul_of_nonneg hg1 (fun _ => by positivity) (fun _ => by positivity)
      simpa only [mul_assoc] using hprod.mul_left M₀
    · intro p
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 : ‖y.1‖ / s ≤ 1 / 2 := (div_le_iff₀ hs_pos).mpr (by linarith)
      have h2 : ‖y.2‖ / s ≤ 1 / 2 := (div_le_iff₀ hs_pos).mpr (by linarith)
      calc ‖c p.1 p.2‖ * ‖y.1‖ ^ p.1 * ‖y.2‖ ^ p.2
          ≤ (M₀ / s ^ (p.1 + p.2)) * ‖y.1‖ ^ p.1 * ‖y.2‖ ^ p.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_bdd p.1 p.2) (by positivity)) (by positivity)
        _ = M₀ * (‖y.1‖ / s) ^ p.1 * (‖y.2‖ / s) ^ p.2 := by
            rw [pow_add, div_pow, div_pow]; field_simp [hs_pos.ne']
        _ ≤ M₀ * (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) hM₀_pos.le)
              (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
  -- Sum over `ℕ × ℕ` equals `F (u₀ + y.1) (z₀ + y.2)`
  have hsum_2d : HasSum (fun p : ℕ × ℕ => c p.1 p.2 * y.1 ^ p.1 * y.2 ^ p.2)
      (F (u₀ + y.1) (z₀ + y.2)) := by
    have hsw := hsumm_prod.hasSum
    have heq : (∑' p : ℕ × ℕ, c p.1 p.2 * y.1 ^ p.1 * y.2 ^ p.2) = F (u₀ + y.1) (z₀ + y.2) := by
      have hswap_summ : Summable (fun p : ℕ × ℕ => c p.2 p.1 * y.1 ^ p.2 * y.2 ^ p.1) :=
        (Equiv.prodComm ℕ ℕ).summable_iff.mpr hsumm_prod
      have hswap_eq : (∑' p : ℕ × ℕ, c p.1 p.2 * y.1 ^ p.1 * y.2 ^ p.2) =
          ∑' p : ℕ × ℕ, c p.2 p.1 * y.1 ^ p.2 * y.2 ^ p.1 :=
        ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => c p.1 p.2 * y.1 ^ p.1 * y.2 ^ p.2)).symm
      rw [hswap_eq, Summable.tsum_prod' hswap_summ
        (fun k => hswap_summ.comp_injective (Prod.mk_right_injective k))]
      have hinner : ∀ k : ℕ, (∑' j : ℕ, c j k * y.1 ^ j * y.2 ^ k) = a k (u₀ + y.1) * y.2 ^ k := by
        intro k
        rw [tsum_mul_right, (hsum_u k).tsum_eq]
      simp_rw [hinner]
      exact hsum_z'.tsum_eq
    rwa [heq] at hsw
  -- Regroup `ℕ × ℕ` by `n = j + k` (`Sigma (fun n => Fin (n + 1))`)!
  let e_anti : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, j⟩ => (j.1, n - j.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨n, j⟩ => by
        have hlen : j.1 + (n - j.1) = n := Nat.add_sub_cancel' (Nat.le_of_lt_succ j.2)
        refine Sigma.ext hlen ?_
        exact (Fin.heq_ext_iff (by dsimp only; rw [hlen])).mpr rfl
      right_inv := fun ⟨a, b⟩ => by simp }
  have hsum_sig := (e_anti.hasSum_iff).mpr hsum_2d
  have hhas_n := hsum_sig.sigma (fun n => hasSum_fintype (fun j : Fin (n + 1) =>
    c j.1 (n - j.1) * y.1 ^ j.1 * y.2 ^ (n - j.1)))
  change HasSum (fun n : ℕ => P n (fun _ => y)) (F (u₀ + y.1) (z₀ + y.2))
  refine hhas_n.congr_fun fun n => ?_
  rw [show y = (y.1, y.2) from Prod.eta y, hP_eval n y.1 y.2]

/-! ### Part 2: Proposition 4.3 (`ana:mono`) — Unbounded Growth and Strict Monotonicity -/

/-- Elementary identity-theorem step of Proposition 4.3: a real-analytic, nondecreasing function on
`(0, ∞)` that tends to `∞` as `u → ∞` is strictly increasing on `(0, ∞)`. -/
lemma strictMono_of_analytic_mono_tendsto {m : ℝ → ℝ}
    (hana : AnalyticOnNhd ℝ m (Set.Ioi 0))
    (hmono : MonotoneOn m (Set.Ioi 0))
    (hgrow : Tendsto m atTop atTop) :
    StrictMonoOn m (Set.Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hle : m u₁ ≤ m u₂ := hmono hu₁ hu₂ hlt.le
  rcases hle.lt_or_eq with h | heq
  · exact h
  · exfalso
    -- On `[u₁, u₂]`, `m` is identically equal to `m u₁`
    have hconst_seg : ∀ u ∈ Set.Ioo u₁ u₂, m u = m u₁ := fun u hu =>
      le_antisymm (heq ▸ hmono (Set.mem_Ioi.mpr (lt_trans hu₁ hu.1)) hu₂ hu.2.le)
        (hmono hu₁ (Set.mem_Ioi.mpr (lt_trans hu₁ hu.1)) hu.1.le)
    set u_mid : ℝ := (u₁ + u₂) / 2
    have hmid_in : u_mid ∈ Set.Ioi (0 : ℝ) := by
      rw [Set.mem_Ioi]; dsimp [u_mid]; linarith [Set.mem_Ioi.mp hu₁]
    have hmid_oo : u_mid ∈ Set.Ioo u₁ u₂ := ⟨by dsimp [u_mid]; linarith, by dsimp [u_mid]; linarith⟩
    have hfreq : ∃ᶠ u : ℝ in 𝓝[≠] u_mid, m u = m u₁ := by
      rw [Filter.frequently_iff]
      intro W hW
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hW
      set s : ℝ := min (δ / 2) ((u₂ - u₁) / 4)
      have hs_pos : 0 < s := lt_min (half_pos hδ) (by linarith)
      have hmemW : u_mid + s ∈ Metric.ball u_mid δ ∩ ({u_mid} : Set ℝ)ᶜ := by
        refine ⟨?_, by simp [hs_pos.ne']⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hs_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      refine ⟨u_mid + s, hsub hmemW, hconst_seg (u_mid + s) ⟨?_, ?_⟩⟩
      · dsimp [u_mid]; linarith
      · have hs_le : s ≤ (u₂ - u₁) / 4 := min_le_right _ _
        dsimp [u_mid]; linarith
    have hall : ∀ u ∈ Set.Ioi (0 : ℝ), m u = m u₁ :=
      AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hana (analyticOnNhd_const)
        (convex_Ioi (0 : ℝ)).isPreconnected hmid_in hfreq
    -- Contradict `Tendsto m atTop atTop`
    obtain ⟨U, hU⟩ := (Filter.tendsto_atTop.mp hgrow (m u₁ + 1)).exists_forall_of_atTop
    have hbig := hU (max U 1) (le_max_left _ _)
    have hpos : max U 1 ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le one_pos (le_max_right _ _)
    linarith [hall (max U 1) hpos]

/-- Family (A) (2D planar Ising): `m(u) → ∞` as `u → ∞` via `m_{2D}(c, u) = u^{8/15} m_{2D}(c u^{-8/15}, 1)`. -/
lemma planarIsing_tendsto_atTop {c : ℝ} {m : ℝ → ℝ} (P : PlanarIsingScalingInputs c m) :
    Tendsto m atTop atTop := by
  obtain ⟨ν₁, hν₁, hunif⟩ := P.unif_lower
  have hpow_tend : Tendsto (fun u : ℝ => ν₁ * u ^ ((8 : ℝ) / 15)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (8 : ℝ) / 15)).const_mul_atTop hν₁
  refine tendsto_atTop_mono' atTop ?_ hpow_tend
  filter_upwards [Filter.eventually_ge_atTop (max 1 (|c| ^ ((15 : ℝ) / 8) + 1))] with u hu
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu1
  have hc_le : |c * u ^ (-((8 : ℝ) / 15))| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hc_pow : |c| ≤ u ^ ((8 : ℝ) / 15) := by
      have h1 : |c| ^ ((15 : ℝ) / 8) ≤ u := by
        have := le_trans (le_max_right _ _) hu; linarith
      calc |c| = (|c| ^ ((15 : ℝ) / 8)) ^ ((8 : ℝ) / 15) := by
              rw [← Real.rpow_mul (abs_nonneg c)]; norm_num
        _ ≤ u ^ ((8 : ℝ) / 15) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hu_pos _)).mpr hc_pow
  rw [← P.m2D_eq u hu_pos, P.scaling_id c u hu_pos, mul_comm ν₁]
  exact mul_le_mul_of_nonneg_left (hunif _ hc_le) (Real.rpow_pos_of_pos hu_pos _).le

/-- Family (D) (3D Ising): `m(u) → ∞` as `u → ∞` via scale selection
`r(R, u) = max {r ∈ {1,…,R} : u S_{β_c}(r) ≤ S(R)}` and `R / r(R, u) ≥ c₁ u^{1 / (3 - p / 2)}`. -/
lemma ising3D_tendsto_atTop {regime : Ising3DRegime} {m : ℝ → ℝ}
    (I3 : Ising3DScalingInputs regime m) :
    Tendsto m atTop atTop := by
  obtain ⟨R₀, hR₀, hS_comp⟩ := I3.S_comparable
  have hexp_p : 0 < 3 - I3.p / 2 := by linarith [I3.hp_le, I3.hp_hi]
  have hexp_pp : 0 < 3 - I3.p_plus / 2 := by linarith [I3.hp_hi]
  set c₀ : ℝ := min 1 (I3.c_star * (1 / 2 : ℝ) ^ (3 - I3.p / 2))
  have hc₀_pos : 0 < c₀ := lt_min one_pos (mul_pos I3.hc_star (Real.rpow_pos_of_pos (by norm_num) _))
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
  obtain ⟨ν₁, u_thresh, hν₁, hu_th1, hrescaled⟩ := I3.rescaled_mass_lower c₀ hc₀_pos hc₀_le1
  -- Growth lower bound `m u ≥ ν₁ * ((c_star / C_S) * u) ^ (1 / (3 - p / 2))` for `u ≥ max u_thresh (2 * C_S + 1)`
  have hlower : ∀ u : ℝ, max u_thresh (2 * I3.C_S + 1) ≤ u →
      ν₁ * ((I3.c_star / I3.C_S) * u) ^ (1 / (3 - I3.p / 2)) ≤ m u := by
    intro u hu
    have hu_th : u_thresh ≤ u := le_trans (le_max_left _ _) hu
    have hu_gt_CS : I3.C_S < u := by linarith [le_trans (le_max_right _ _) hu, I3.hC_S]
    have hu_pos : 0 < u := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hu_th1) hu_th
    set L : ℝ := ((I3.c_star / I3.C_S) * u) ^ (1 / (3 - I3.p / 2))
    have hL_pos : 0 < L := Real.rpow_pos_of_pos (by have := I3.hc_star; have := I3.hC_S; positivity) _
    -- Scale selection `r_seq R = max {k ∈ [1, R] : u * S_bc k ≤ S_reg R}`
    classical
    let A : ℕ → Finset ℕ := fun R =>
      (Finset.Icc 1 R).filter (fun k => u * I3.S_bc k ≤ I3.S_reg R)
    let r_seq : ℕ → ℕ := fun R => if h : (A R).Nonempty then (A R).max' h else 1
    -- For large `R`, `1 ∈ A R` because `S_bc R ≥ (S_bc 1 / C_star) * R^{3 - p_+/2} → ∞`
    have h1_mem : ∀ᶠ R : ℕ in atTop, R₀ ≤ R ∧ 1 ∈ A R := by
      have hlim : Tendsto (fun R : ℕ => (I3.c_S * I3.S_bc 1 / I3.C_star) * (R : ℝ) ^ (3 - I3.p_plus / 2))
          atTop atTop :=
        ((tendsto_rpow_atTop hexp_pp).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by have := I3.hc_S; have := I3.S_bc_pos 1 le_rfl; have := I3.hC_star; positivity)
      filter_upwards [Filter.eventually_ge_atTop (max R₀ 1),
        Filter.tendsto_atTop.mp hlim (u * I3.S_bc 1)] with R hR1 hR2
      have hRR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR1
      have hR_ge1 : 1 ≤ R := le_trans (le_max_right _ _) hR1
      refine ⟨hRR₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR_ge1⟩, ?_⟩⟩
      have hrat := (I3.ratio_bound 1 R le_rfl hR_ge1).2
      have hSbcR_pos : 0 < I3.S_bc R := I3.S_bc_pos R hR_ge1
      have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_ge1
      have hSbc_ge : (I3.S_bc 1 / I3.C_star) * (R : ℝ) ^ (3 - I3.p_plus / 2) ≤ I3.S_bc R := by
        have h1 : I3.S_bc 1 ≤ I3.C_star * (1 / (R : ℝ)) ^ (3 - I3.p_plus / 2) * I3.S_bc R := by
          have := (div_le_iff₀ hSbcR_pos).mp hrat; simpa using this
        rw [one_div, Real.inv_rpow hR_pos.le] at h1
        rw [div_mul_eq_mul_div, div_le_iff₀ I3.hC_star]
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hR_pos (3 - I3.p_plus / 2)).le
        have h2 : I3.S_bc 1 * (R : ℝ) ^ (3 - I3.p_plus / 2) ≤ I3.C_star * I3.S_bc R := by
          calc I3.S_bc 1 * (R : ℝ) ^ (3 - I3.p_plus / 2)
              ≤ I3.C_star * ((R : ℝ) ^ (3 - I3.p_plus / 2))⁻¹ * I3.S_bc R * (R : ℝ) ^ (3 - I3.p_plus / 2) := hmul
            _ = I3.C_star * I3.S_bc R * (((R : ℝ) ^ (3 - I3.p_plus / 2))⁻¹ * (R : ℝ) ^ (3 - I3.p_plus / 2)) := by ring
            _ = I3.C_star * I3.S_bc R := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hR_pos (3 - I3.p_plus / 2)).ne', mul_one]
        linarith
      have hcomp := (hS_comp R hRR₀).1
      calc u * I3.S_bc 1
          ≤ (I3.c_S * I3.S_bc 1 / I3.C_star) * (R : ℝ) ^ (3 - I3.p_plus / 2) := hR2
        _ = I3.c_S * ((I3.S_bc 1 / I3.C_star) * (R : ℝ) ^ (3 - I3.p_plus / 2)) := by ring
        _ ≤ I3.c_S * I3.S_bc R := mul_le_mul_of_nonneg_left hSbc_ge I3.hc_S.le
        _ ≤ I3.S_reg R := hcomp
    -- All 5 scale-selection properties hold eventually
    have hprops : ∀ᶠ R : ℕ in atTop,
        1 ≤ r_seq R ∧ r_seq R ≤ R ∧
        c₀ ≤ u * I3.S_bc (r_seq R) / I3.S_reg R ∧
        u * I3.S_bc (r_seq R) / I3.S_reg R ≤ 1 ∧
        L ≤ (R : ℝ) / (r_seq R : ℝ) ∧
        (c₀ * I3.c_S / (u * I3.C_star)) ^ (1 / (3 - I3.p_plus / 2)) * (R : ℝ) ≤ (r_seq R : ℝ) := by
      filter_upwards [h1_mem] with R ⟨hRR₀, h1A⟩
      have hR_ge1 : 1 ≤ R := le_trans hR₀ hRR₀
      have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_ge1
      have hAne : (A R).Nonempty := ⟨1, h1A⟩
      have hr_eq : r_seq R = (A R).max' hAne := dif_pos hAne
      have hr_mem : r_seq R ∈ A R := hr_eq ▸ Finset.max'_mem (A R) hAne
      have hr_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1
      have hr_ub : u * I3.S_bc (r_seq R) ≤ I3.S_reg R := (Finset.mem_filter.mp hr_mem).2
      have hSreg_pos : 0 < I3.S_reg R := I3.S_reg_pos R hR_ge1
      have hSbcR_pos : 0 < I3.S_bc R := I3.S_bc_pos R hR_ge1
      have hr_pos : (0 : ℝ) < (r_seq R : ℝ) := Nat.cast_pos.mpr hr_icc.1
      -- `r_seq R < R` since `u > C_S` implies `S_reg R ≤ C_S * S_bc R < u * S_bc R`
      have hr_lt_R : r_seq R < R := by
        rcases lt_or_eq_of_le hr_icc.2 with hlt | heq
        · exact hlt
        · exfalso
          rw [heq] at hr_ub
          have hcomp2 := (hS_comp R hRR₀).2
          nlinarith
      -- Maximality: `r_seq R + 1 ∉ A R`, so `S_reg R < u * S_bc (r_seq R + 1)`
      have hnext_gt : I3.S_reg R < u * I3.S_bc (r_seq R + 1) := by
        by_contra hle; push Not at hle
        have hmem_next : r_seq R + 1 ∈ A R :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr_lt_R⟩, hle⟩
        have hmax := Finset.le_max' (A R) (r_seq R + 1) hmem_next
        omega
      -- Lower bound `c₀ ≤ u * S_bc (r_seq R) / S_reg R`
      have hlow_u : c₀ ≤ u * I3.S_bc (r_seq R) / I3.S_reg R := by
        have hrat := (I3.ratio_bound (r_seq R) (r_seq R + 1) hr_icc.1 (Nat.le_succ _)).1
        have hhalf : (1 / 2 : ℝ) ≤ (r_seq R : ℝ) / ((r_seq R + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (1 : ℝ) ≤ (r_seq R : ℝ) := Nat.one_le_cast.mpr hr_icc.1
          linarith
        have hSbc_ratio : c₀ ≤ I3.S_bc (r_seq R) / I3.S_bc (r_seq R + 1) := by
          calc c₀ ≤ I3.c_star * (1 / 2 : ℝ) ^ (3 - I3.p / 2) := min_le_right _ _
            _ ≤ I3.c_star * ((r_seq R : ℝ) / ((r_seq R + 1 : ℕ) : ℝ)) ^ (3 - I3.p / 2) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hhalf hexp_p.le) I3.hc_star.le
            _ ≤ I3.S_bc (r_seq R) / I3.S_bc (r_seq R + 1) := hrat
        have hSbc1_pos : 0 < I3.S_bc (r_seq R + 1) := I3.S_bc_pos _ (by omega)
        have h1 : c₀ * I3.S_bc (r_seq R + 1) ≤ I3.S_bc (r_seq R) := (le_div_iff₀ hSbc1_pos).mp hSbc_ratio
        rw [le_div_iff₀ hSreg_pos]
        nlinarith
      -- Lower bound `L ≤ R / r_seq R`
      have hL_le : L ≤ (R : ℝ) / (r_seq R : ℝ) := by
        have hrat := (I3.ratio_bound (r_seq R) R hr_icc.1 hr_icc.2).1
        have hcomp2 := (hS_comp R hRR₀).2
        have h1 : I3.c_star * ((r_seq R : ℝ) / (R : ℝ)) ^ (3 - I3.p / 2) ≤ I3.C_S / u := by
          have hS : I3.S_bc (r_seq R) / I3.S_bc R ≤ I3.C_S / u := by
            rw [div_le_div_iff₀ hSbcR_pos hu_pos]
            nlinarith
          exact hrat.trans hS
        have h2 : (I3.c_star / I3.C_S) * u ≤ ((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2) := by
          have hinv : ((r_seq R : ℝ) / (R : ℝ)) ^ (3 - I3.p / 2) =
              (((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2))⁻¹ := by
            rw [← Real.inv_rpow (div_pos hR_pos hr_pos).le, inv_div]
          rw [hinv] at h1
          have hpos_pow : 0 < ((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2) :=
            Real.rpow_pos_of_pos (div_pos hR_pos hr_pos) _
          have h3 : I3.c_star * u ≤ I3.C_S * ((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2) := by
            have := (mul_inv_le_iff₀ hpos_pow).mp (by simpa [div_eq_mul_inv] using h1)
            have h4 := mul_le_mul_of_nonneg_right h1 hu_pos.le
            have h5 : I3.c_star * (((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2))⁻¹ * u ≤ I3.C_S := by
              calc I3.c_star * (((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2))⁻¹ * u
                  ≤ (I3.C_S / u) * u := h4
                _ = I3.C_S := div_mul_cancel₀ _ hu_pos.ne'
            have h6 := mul_le_mul_of_nonneg_right h5 hpos_pow.le
            have h7 : I3.c_star * (((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2))⁻¹ * u *
                ((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2) = I3.c_star * u := by
              field_simp [hpos_pow.ne']
            linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ I3.hC_S]
          linarith
        calc L = ((I3.c_star / I3.C_S) * u) ^ (1 / (3 - I3.p / 2)) := rfl
          _ ≤ (((R : ℝ) / (r_seq R : ℝ)) ^ (3 - I3.p / 2)) ^ (1 / (3 - I3.p / 2)) :=
              Real.rpow_le_rpow (by have := I3.hc_star; have := I3.hC_S; positivity) h2 (by positivity)
          _ = (R : ℝ) / (r_seq R : ℝ) := by
              rw [← Real.rpow_mul (div_pos hR_pos hr_pos).le, mul_one_div_cancel hexp_p.ne', Real.rpow_one]
      -- Linear lower bound `r_seq R ≥ const * R` (for `r_seq R → ∞`)
      have hr_lin : (c₀ * I3.c_S / (u * I3.C_star)) ^ (1 / (3 - I3.p_plus / 2)) * (R : ℝ) ≤ (r_seq R : ℝ) := by
        have hrat := (I3.ratio_bound (r_seq R) R hr_icc.1 hr_icc.2).2
        have hcomp1 := (hS_comp R hRR₀).1
        have h1 : c₀ * I3.c_S / (u * I3.C_star) ≤ ((r_seq R : ℝ) / (R : ℝ)) ^ (3 - I3.p_plus / 2) := by
          have hS_ge : c₀ * I3.c_S / u ≤ I3.S_bc (r_seq R) / I3.S_bc R := by
            rw [div_le_div_iff₀ hu_pos hSbcR_pos]
            have hlow_m := (le_div_iff₀ hSreg_pos).mp hlow_u
            nlinarith
          have h2 : c₀ * I3.c_S / u ≤ I3.C_star * ((r_seq R : ℝ) / (R : ℝ)) ^ (3 - I3.p_plus / 2) :=
            hS_ge.trans hrat
          rw [show c₀ * I3.c_S / (u * I3.C_star) = (c₀ * I3.c_S / u) / I3.C_star by ring]
          exact (div_le_iff₀' I3.hC_star).mpr h2
        have hpow := Real.rpow_le_rpow (by have := I3.hc_S; have := I3.hC_star; positivity) h1
          (by positivity : (0 : ℝ) ≤ 1 / (3 - I3.p_plus / 2))
        rw [← Real.rpow_mul (div_pos hr_pos hR_pos).le, mul_one_div_cancel hexp_pp.ne', Real.rpow_one] at hpow
        exact (le_div_iff₀ hR_pos).mp hpow
      exact ⟨hr_icc.1, hr_icc.2, hlow_u, (div_le_one hSreg_pos).mpr hr_ub, hL_le, hr_lin⟩
    have hr_tend : Tendsto (fun R : ℕ => (r_seq R : ℝ)) atTop atTop := by
      have hlin_tend : Tendsto (fun R : ℕ =>
          (c₀ * I3.c_S / (u * I3.C_star)) ^ (1 / (3 - I3.p_plus / 2)) * (R : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop
          (Real.rpow_pos_of_pos (by have := I3.hc_S; have := I3.hC_star; positivity) _)
      refine tendsto_atTop_mono' atTop ?_ hlin_tend
      filter_upwards [hprops] with R hR
      exact hR.2.2.2.2.2
    exact hrescaled u L hu_th hL_pos r_seq hr_tend
      (hprops.mono fun R hR => ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1⟩)
  have hpow_tend : Tendsto (fun u : ℝ => ν₁ * ((I3.c_star / I3.C_S) * u) ^ (1 / (3 - I3.p / 2)))
      atTop atTop := by
    have hmul : Tendsto (fun u : ℝ => (I3.c_star / I3.C_S) * u) atTop atTop :=
      tendsto_id.const_mul_atTop (div_pos I3.hc_star I3.hC_S)
    exact ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (3 - I3.p / 2))).comp hmul).const_mul_atTop hν₁
  refine tendsto_atTop_mono' atTop ?_ hpow_tend
  filter_upwards [Filter.eventually_ge_atTop (max u_thresh (2 * I3.C_S + 1))] with u hu
  exact hlower u hu

/-- **Proposition 4.3 (`ana:mono`): Unbounded growth and strict monotonicity in the Ising families
(A) and (D), and strict-monotonicity dichotomy in all families (including (B) and (C)).** -/
theorem prop_4_3_growth_and_strict_mono {F : ModelFamily}
    (qft : ContinuumQFTInputs F) (ig : IsingGrowthInputs F qft.m)
    (hana : AnalyticOnNhd ℝ qft.m (Set.Ioi 0)) :
    (F.isIsing = true →
      Tendsto qft.m atTop atTop ∧
      StrictMonoOn qft.m (Set.Ioi 0) ∧
      Tendsto qft.m atBot atTop ∧
      StrictAntiOn qft.m (Set.Iio 0)) ∧
    (MonotoneOn qft.m (Set.Ioi 0) ∧
      (StrictMonoOn qft.m (Set.Ioi 0) ↔ ¬ ∃ c : ℝ, ∀ u ∈ Set.Ioi (0 : ℝ), qft.m u = c)) := by
  have hmono : MonotoneOn qft.m (Set.Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ hle
    exact (prop_2_4_mass_continuity qft.m_pos qft.timeSlice).1 hu₁ hu₂ hle
  have hising : F.isIsing = true →
      Tendsto qft.m atTop atTop ∧
      StrictMonoOn qft.m (Set.Ioi 0) ∧
      Tendsto qft.m atBot atTop ∧
      StrictAntiOn qft.m (Set.Iio 0) := by
    intro hIsing
    have hgrow : Tendsto qft.m atTop atTop := by
      cases F with
      | planarIsing c => exact planarIsing_tendsto_atTop ig
      | phi4Two _ _ _ => simp [ModelFamily.isIsing] at hIsing
      | phi4Three _ _ _ _ _ => simp [ModelFamily.isIsing] at hIsing
      | ising3D regime => exact ising3D_tendsto_atTop ig
    have hstrict : StrictMonoOn qft.m (Set.Ioi 0) :=
      strictMono_of_analytic_mono_tendsto hana hmono hgrow
    have hbot : Tendsto qft.m atBot atTop := by
      have heq : qft.m = fun u => qft.m (-u) := by ext u; exact (qft.m_even u).symm
      rw [heq]
      exact hgrow.comp tendsto_neg_atBot_atTop
    have hanti : StrictAntiOn qft.m (Set.Iio 0) := by
      intro u₁ hu₁ u₂ hu₂ hlt
      rw [← qft.m_even u₁, ← qft.m_even u₂]
      exact hstrict (neg_pos.mpr hu₂) (neg_pos.mpr hu₁) (neg_lt_neg hlt)
    exact ⟨hgrow, hstrict, hbot, hanti⟩
  have hiff : StrictMonoOn qft.m (Set.Ioi 0) ↔ ¬ ∃ c : ℝ, ∀ u ∈ Set.Ioi (0 : ℝ), qft.m u = c := by
    constructor
    · rintro hsm ⟨c, hc⟩
      have hlt := hsm (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num)
      rw [hc 1 (by norm_num), hc 2 (by norm_num)] at hlt
      exact lt_irrefl c hlt
    · intro hnotconst u₁ hu₁ u₂ hu₂ hlt
      by_contra hnotlt
      have hle : qft.m u₁ ≤ qft.m u₂ := hmono hu₁ hu₂ hlt.le
      have heq : qft.m u₁ = qft.m u₂ := le_antisymm hle (not_lt.mp hnotlt)
      have hconst_Icc : ∀ u ∈ Set.Icc u₁ u₂, qft.m u = qft.m u₁ := fun u hu => by
        have h1 : qft.m u₁ ≤ qft.m u := hmono hu₁ (lt_of_lt_of_le hu₁ hu.1) hu.1
        have h2 : qft.m u ≤ qft.m u₂ := hmono (lt_of_lt_of_le hu₁ hu.1) hu₂ hu.2
        linarith
      have hu_mid : (u₁ + u₂) / 2 ∈ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi] at hu₁ hu₂ ⊢; linarith
      have hev : qft.m =ᶠ[nhds ((u₁ + u₂) / 2)] fun _ => qft.m u₁ := by
        filter_upwards [Ioo_mem_nhds (by linarith : u₁ < (u₁ + u₂) / 2) (by linarith : (u₁ + u₂) / 2 < u₂)] with u hu
        exact hconst_Icc u ⟨hu.1.le, hu.2.le⟩
      have hconst_all : Set.EqOn qft.m (fun _ => qft.m u₁) (Set.Ioi 0) :=
        hana.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const) isPreconnected_Ioi hu_mid hev
      exact hnotconst ⟨qft.m u₁, fun u hu => hconst_all hu⟩
  exact ⟨hising, hmono, hiff⟩

/-! ### Part 3: Theorem 1.1 (`thm:main`) — Main Theorem -/

set_option maxHeartbeats 600000 in
/-- **Theorem 1.1 (`thm:main`): Real-analyticity and monotonicity of the lightest particle mass
`m(u)` in all four continuum families (A)–(D), and unbounded strict monotonicity in the Ising
families (A) and (D).** -/
theorem thm_1_1_real_analytic_and_strict_mono {F : ModelFamily}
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
      StrictAntiOn qft.m (Set.Iio 0)) := by
  -- 1. Continuity & monotonicity on `(0, ∞)` from Proposition 2.4
  have h24 := prop_2_4_mass_continuity qft.m_pos qft.timeSlice
  have hmono : MonotoneOn qft.m (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ hle => h24.1 hu₁ hu₂ hle
  have hm_cont : ContinuousOn qft.m (Set.Ioi 0) := h24.2.1
  -- 2. Complex continuation of `k_u(n)` from Proposition 2.3
  obtain ⟨_, k_ext, _, hk_prop, hk_decay⟩ := prop_2_3_complex_pair_and_kn qft.timeSlice
  -- 3. Real analyticity at an arbitrary `u₀ > 0`
  have hana_pos : AnalyticOnNhd ℝ qft.m (Set.Ioi 0) := by
    intro u₀ hu₀
    have hm₀_pos : 0 < qft.m u₀ := qft.m_pos u₀ hu₀
    -- Step A: Uniform local upper mass gap from Proposition 3.1
    obtain ⟨δ₁_gap, κ, hδ₁_gap, hδ₁_gap_lt, hκ, hgap_spec⟩ := prop_3_1_uniform_upper_gap qft hu₀
    have hgap_σ : ∀ u ∈ Set.Icc (u₀ - δ₁_gap) (u₀ + δ₁_gap),
        qft.timeSlice.σ_u u (Set.Ioo (qft.m u) (qft.m u + 3 * κ)) = 0 := by
      intro u hu
      exact qft.spectral.massSpectrum_gap_to_σ u κ (by linarith [hu.1]) hκ (hgap_spec u hu)
    -- Step B: Uniform real-parameter continuation of `1 / g_u(z)` from Lemma 4.1
    obtain ⟨δ₁, D, M₁, F_u, hδ₁_pos, hδ₁_le, hD_open, hD_conn, hseg_D, hM₁_pos, hF_u⟩ :=
      lemma_4_1_reciprocal_stieltjes qft.m_pos qft.timeSlice hu₀ hδ₁_gap hδ₁_gap_lt hκ hgap_σ
    -- Step C: Joint analyticity of `g_bi(u, z) = ∑'_{n : ℤ} k_ext n u * exp (n * z)` near `(u₀, 0)`
    set r_K0 : ℝ := min (u₀ / 2) (δ₁ / 2)
    have hr_K0 : 0 < r_K0 := lt_min (half_pos hu₀) (half_pos hδ₁_pos)
    have hcb_rhp : Metric.closedBall (u₀ : ℂ) r_K0 ⊆ rightHalfPlane := by
      intro u hu
      have hre : |(u - (u₀ : ℂ)).re| ≤ r_K0 :=
        (Complex.abs_re_le_norm _).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      have hr_le : r_K0 ≤ u₀ / 2 := min_le_left _ _
      show (0 : ℝ) < u.re
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      linarith [(abs_le.mp hre).1]
    obtain ⟨_, C'_K, ν_K, _, hC'_K, hν_K, _, hk_bd⟩ :=
      hk_decay (Metric.closedBall (u₀ : ℂ) r_K0) (isCompact_closedBall _ _) hcb_rhp
    set r_u0 : ℝ := r_K0 / 2
    set r_z0 : ℝ := min (ν_K / 2) (qft.m u₀ / 2)
    have hr_u0 : 0 < r_u0 := half_pos hr_K0
    have hr_z0 : 0 < r_z0 := lt_min (half_pos hν_K) (half_pos hm₀_pos)
    let g_bi : ℂ → ℂ → ℂ := fun u z => ∑' n : ℤ, k_ext n u * Complex.exp ((n : ℂ) * z)
    -- Summability & uniform M-test on `B(u₀, r_u0) × B(0, r_z0)`
    have hg_term_bd : ∀ u ∈ Metric.closedBall (u₀ : ℂ) r_K0, ∀ z ∈ Metric.ball (0 : ℂ) r_z0,
        ∀ n : ℤ, ‖k_ext n u * Complex.exp ((n : ℂ) * z)‖ ≤ C'_K * Real.exp (-(ν_K / 2) * (|n| : ℝ)) := by
      intro u hu z hz n
      rw [norm_mul, Complex.norm_exp]
      have hzr : |z.re| ≤ ν_K / 2 := by
        have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        have h2 : ‖z‖ < r_z0 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        exact (h1.trans h2.le).trans (min_le_left _ _)
      have hre_le : ((n : ℂ) * z).re ≤ (|n| : ℝ) * (ν_K / 2) := by
        simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
        calc (n : ℝ) * z.re ≤ |(n : ℝ) * z.re| := le_abs_self _
          _ = (|n| : ℝ) * |z.re| := by rw [abs_mul]
          _ ≤ (|n| : ℝ) * (ν_K / 2) := mul_le_mul_of_nonneg_left hzr (by positivity)
      calc ‖k_ext n u‖ * Real.exp ((n : ℂ) * z).re
          ≤ (C'_K * Real.exp (-ν_K * (|n| : ℝ))) * Real.exp ((|n| : ℝ) * (ν_K / 2)) :=
            mul_le_mul (hk_bd u hu n) (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (by positivity)
        _ = C'_K * Real.exp (-(ν_K / 2) * (|n| : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hsumm_geom : ∀ α : ℝ, 0 < α → Summable (fun n : ℤ => Real.exp (-α * (|n| : ℝ))) := by
      intro α hα
      have hr : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hpos : Summable (fun k : ℕ => Real.exp (-α * (|(k : ℤ)| : ℝ))) := by
        have heq : (fun k : ℕ => Real.exp (-α * (|(k : ℤ)| : ℝ))) = fun k => (Real.exp (-α)) ^ k := by
          ext k; rw [← Real.exp_natCast_mul]; congr 1
          have h1 : (|(k : ℤ)| : ℝ) = (k : ℝ) := by simp
          rw [h1]; ring
        rw [heq]; exact summable_geometric_of_lt_one (Real.exp_pos _).le hr
      have hneg : Summable (fun k : ℕ => Real.exp (-α * (|Int.negSucc k| : ℝ))) := by
        have heq : (fun k : ℕ => Real.exp (-α * (|Int.negSucc k| : ℝ))) = fun k => (Real.exp (-α)) ^ (k + 1) := by
          ext k; rw [← Real.exp_natCast_mul]; congr 1
          have h1 : (|Int.negSucc k| : ℝ) = ((k + 1 : ℕ) : ℝ) := by
            have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
            rw [this]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
          rw [h1]; push_cast; ring
        rw [heq]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).comp_injective (add_left_injective 1)
      have h1 : Summable (fun n : ℤ => if 0 ≤ n then Real.exp (-α * (|n| : ℝ)) else 0) := by
        rw [← (Function.Injective.summable_iff (g := Int.ofNat) (fun _ _ h => Int.ofNat.inj h) ?_)]
        · exact hpos.congr fun k => by simp [Function.comp_def]
        · intro n hn
          rcases n with k | k
          · exact False.elim (hn ⟨k, rfl⟩)
          · exact if_neg (by omega)
      have h2 : Summable (fun n : ℤ => if n < 0 then Real.exp (-α * (|n| : ℝ)) else 0) := by
        rw [← (Function.Injective.summable_iff (g := Int.negSucc) (fun _ _ h => Int.negSucc.inj h) ?_)]
        · exact hneg.congr fun k => by simp [Function.comp_def]
        · intro n hn
          rcases n with k | k
          · exact if_neg (Int.not_lt.mpr (Int.ofNat_nonneg k))
          · exact False.elim (hn ⟨k, rfl⟩)
      refine (h1.add h2).congr fun n => ?_
      by_cases hn : 0 ≤ n
      · simp [hn, not_lt.mpr hn]
      · simp [hn, lt_of_not_ge hn]
    have hsumm_n_geom : Summable (fun n : ℤ => (|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))) := by
      -- `|n| * exp(-(ν_K/2) |n|) ≤ (4 / ν_K) * exp(-(ν_K/4) |n|)` since `x ≤ exp x`
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        ((hsumm_geom (ν_K / 4) (by positivity)).mul_left (4 / ν_K))
      have hle : (ν_K / 4) * (|n| : ℝ) ≤ Real.exp ((ν_K / 4) * (|n| : ℝ)) := by
        linarith [Real.add_one_le_exp ((ν_K / 4) * (|n| : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(ν_K / 2) * (|n| : ℝ))).le
      have hexp_eq : Real.exp ((ν_K / 4) * (|n| : ℝ)) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) =
          Real.exp (-(ν_K / 4) * (|n| : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 4 / ν_K)
      have hcancel : (4 / ν_K) * ((ν_K / 4) * (|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))) =
          (|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) := by field_simp [hν_K.ne']
      linarith
    -- Joint differentiability of `g_bi` on `Metric.ball (u₀ : ℂ) r_u0 ×ˢ Metric.ball 0 r_z0`
    -- via `hasFDerivAt_tsum` / uniform convergence of Fréchet derivatives!
    have hg_diff : DifferentiableOn ℂ (Function.uncurry g_bi)
        (Metric.ball (u₀ : ℂ) r_u0 ×ˢ Metric.ball (0 : ℂ) r_z0) := by
      -- Symmetric partial sums `S_N(u, z) = ∑ n ∈ Icc (-N) N, k_ext n u * exp (n * z)`
      let term : ℤ → ℂ × ℂ → ℂ := fun n p => k_ext n p.1 * Complex.exp ((n : ℂ) * p.2)
      let dterm : ℤ → ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun n p =>
        (deriv (k_ext n) p.1 * Complex.exp ((n : ℂ) * p.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (k_ext n p.1 * (n : ℂ) * Complex.exp ((n : ℂ) * p.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ
      have hterm_hfd : ∀ (n : ℤ) (p : ℂ × ℂ), p ∈ Metric.ball (u₀ : ℂ) r_u0 ×ˢ Metric.ball (0 : ℂ) r_z0 →
          HasFDerivAt (term n) (dterm n p) p := by
        intro n p hp
        have hp1_rhp : p.1 ∈ rightHalfPlane :=
          hcb_rhp (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hr_K0.le) hp.1))
        have hk_hd : HasDerivAt (k_ext n) (deriv (k_ext n) p.1) p.1 :=
          ((hk_prop n).1.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp1_rhp)).hasDerivAt
        have h1 : HasFDerivAt (fun q : ℂ × ℂ => k_ext n q.1)
            (deriv (k_ext n) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
          have hcomp := hk_hd.hasFDerivAt.comp p (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
          have hL : (ContinuousLinearMap.toSpanSingleton ℂ (deriv (k_ext n) p.1)).comp
              (ContinuousLinearMap.fst ℂ ℂ ℂ) =
              deriv (k_ext n) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ := by
            refine ContinuousLinearMap.ext fun q => ?_; simp [mul_comm]
          rw [hL] at hcomp
          exact hcomp
        have he_hd : HasDerivAt (fun z : ℂ => Complex.exp ((n : ℂ) * z))
            ((n : ℂ) * Complex.exp ((n : ℂ) * p.2)) p.2 := by
          have h := ((hasDerivAt_id p.2).const_mul (n : ℂ)).cexp
          dsimp only [id_eq] at h
          have heq : (Complex.exp ((n : ℂ) * p.2) * ((n : ℂ) * 1)) =
              (n : ℂ) * Complex.exp ((n : ℂ) * p.2) := by ring
          rwa [heq] at h
        have h2 : HasFDerivAt (fun q : ℂ × ℂ => Complex.exp ((n : ℂ) * q.2))
            (((n : ℂ) * Complex.exp ((n : ℂ) * p.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
          have hcomp := he_hd.hasFDerivAt.comp p (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
          have hL : (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * Complex.exp ((n : ℂ) * p.2))).comp
              (ContinuousLinearMap.snd ℂ ℂ ℂ) =
              ((n : ℂ) * Complex.exp ((n : ℂ) * p.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
            refine ContinuousLinearMap.ext fun q => ?_; simp [mul_comm]
          rw [hL] at hcomp
          exact hcomp
        have hmul := h1.fun_mul h2
        have hLm : k_ext n p.1 • (((n : ℂ) * Complex.exp ((n : ℂ) * p.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ) +
            Complex.exp ((n : ℂ) * p.2) • (deriv (k_ext n) p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) =
            dterm n p := by
          refine ContinuousLinearMap.ext fun q => ?_; simp [dterm]; ring
        rwa [hLm] at hmul
      have hdterm_bd : ∀ (n : ℤ) (p : ℂ × ℂ), p ∈ Metric.ball (u₀ : ℂ) r_u0 ×ˢ Metric.ball (0 : ℂ) r_z0 →
          ‖dterm n p‖ ≤ (C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
            C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))) := by
        intro n p hp
        -- Cauchy derivative bound `‖deriv (k_ext n) p.1‖ ≤ (C'_K / r_u0) * exp(-ν_K * |n|)`
        have hcb_p : Metric.closedBall p.1 r_u0 ⊆ Metric.closedBall (u₀ : ℂ) r_K0 := fun v hv => by
          rw [Metric.mem_closedBall] at hv ⊢
          have hp1 : dist p.1 (u₀ : ℂ) < r_u0 := Metric.mem_ball.mp hp.1
          have : r_u0 + r_u0 = r_K0 := add_halves r_K0
          linarith [dist_triangle v p.1 (u₀ : ℂ)]
        have hdk : ‖deriv (k_ext n) p.1‖ ≤ (C'_K * Real.exp (-ν_K * (|n| : ℝ))) / r_u0 := by
          rw [← Complex.cderiv_eq_deriv (isOpen_lt continuous_const Complex.continuous_re)
            (hk_prop n).1 hr_u0 (hcb_p.trans hcb_rhp)]
          exact Complex.norm_cderiv_le hr_u0 fun v hv =>
            hk_bd v (hcb_p (Metric.sphere_subset_closedBall hv)) n
        have hp2_lt : ‖p.2‖ < r_z0 := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
        have hzr : |p.2.re| ≤ ν_K / 2 :=
          ((Complex.abs_re_le_norm p.2).trans hp2_lt.le).trans (min_le_left _ _)
        have hre_le : ((n : ℂ) * p.2).re ≤ (|n| : ℝ) * (ν_K / 2) := by
          simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
          calc (n : ℝ) * p.2.re ≤ |(n : ℝ) * p.2.re| := le_abs_self _
            _ = (|n| : ℝ) * |p.2.re| := by rw [abs_mul]
            _ ≤ (|n| : ℝ) * (ν_K / 2) := mul_le_mul_of_nonneg_left hzr (by positivity)
        have h1 : ‖(deriv (k_ext n) p.1 * Complex.exp ((n : ℂ) * p.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤
            (C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) := by
          rw [norm_smul, norm_mul, Complex.norm_exp]
          have hfst : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_fst_le q
          calc ‖deriv (k_ext n) p.1‖ * Real.exp ((n : ℂ) * p.2).re * ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖
              ≤ ((C'_K * Real.exp (-ν_K * (|n| : ℝ))) / r_u0 * Real.exp ((|n| : ℝ) * (ν_K / 2))) * 1 :=
                mul_le_mul (mul_le_mul hdk (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (by positivity))
                  hfst (norm_nonneg _) (by positivity)
            _ = (C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) := by
                rw [mul_one, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, mul_div_right_comm]
                congr 2; ring
        have h2 : ‖(k_ext n p.1 * (n : ℂ) * Complex.exp ((n : ℂ) * p.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤
            C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))) := by
          rw [norm_smul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_exp]
          have hsnd : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_snd_le q
          have hkp : ‖k_ext n p.1‖ ≤ C'_K * Real.exp (-ν_K * (|n| : ℝ)) :=
            hk_bd p.1 (hcb_p (Metric.mem_closedBall_self hr_u0.le)) n
          calc ‖k_ext n p.1‖ * (|n| : ℝ) * Real.exp ((n : ℂ) * p.2).re * ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖
              ≤ (C'_K * Real.exp (-ν_K * (|n| : ℝ)) * (|n| : ℝ) * Real.exp ((|n| : ℝ) * (ν_K / 2))) * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hkp (by positivity))
                  (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (by positivity))
                  hsnd (norm_nonneg _) (by positivity)
            _ = C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))) := by
                rw [mul_one]
                have hexp : Real.exp (-ν_K * (|n| : ℝ)) * Real.exp ((|n| : ℝ) * (ν_K / 2)) =
                    Real.exp (-(ν_K / 2) * (|n| : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
                calc C'_K * Real.exp (-ν_K * (|n| : ℝ)) * (|n| : ℝ) * Real.exp ((|n| : ℝ) * (ν_K / 2))
                    = C'_K * ((|n| : ℝ) * (Real.exp (-ν_K * (|n| : ℝ)) * Real.exp ((|n| : ℝ) * (ν_K / 2)))) := by ring
                  _ = C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))) := by rw [hexp]
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      -- Now apply `hasFDerivAt_of_tendstoLocallyUniformlyOn` to symmetric partial sums on `B(u₀, r_u0) × B(0, r_z0)`!
      let S_N : ℕ → ℂ × ℂ → ℂ := fun N p => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term n p
      let dS_N : ℕ → ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun N p => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dterm n p
      let W_open : Set (ℂ × ℂ) := Metric.ball (u₀ : ℂ) r_u0 ×ˢ Metric.ball (0 : ℂ) r_z0
      have hW_open : IsOpen W_open := Metric.isOpen_ball.prod Metric.isOpen_ball
      have hS_hfd : ∀ (N : ℕ) (p : ℂ × ℂ), p ∈ W_open → HasFDerivAt (S_N N) (dS_N N p) p :=
        fun N p hp => HasFDerivAt.fun_sum fun n _ => hterm_hfd n p hp
      have hbound_summ : Summable (fun n : ℤ => (C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
          C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ)))) :=
        ((hsumm_geom (ν_K / 2) (half_pos hν_K)).mul_left _).add (hsumm_n_geom.mul_left _)
      have hdS_unif : TendstoUniformlyOn dS_N (fun p => ∑' n : ℤ, dterm n p) atTop W_open := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have htail : Tendsto (fun N : ℕ =>
            ∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ)
              else ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
                C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))))) atTop (nhds 0) := by
          -- Equivalently `∑' n, g n - ∑ n ∈ Icc (-N) N, g n → 0`
          have hIcc_tend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
                C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))))) atTop
              (nhds (∑' n : ℤ, ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
                C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ)))))) := by
            refine hbound_summ.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s => ?_)
            -- For any `s : Finset ℤ`, pick `N = s.sup (fun n => n.natAbs)`
            refine ⟨s.sup Int.natAbs, fun N hN n hn => Finset.mem_Icc.mpr ?_⟩
            have hle : n.natAbs ≤ N := (Finset.le_sup hn).trans hN
            rcases n with k | k
            · have hk : k ≤ N := hle; omega
            · have hk : k + 1 ≤ N := hle; omega
          have heq_sub : ∀ N : ℕ,
              (∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ)
                else ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
                  C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))))) =
              (∑' n : ℤ, ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
                C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))))) -
              ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
                  C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ)))) := by
            intro N
            rw [eq_sub_iff_add_eq, ← Summable.sum_add_tsum_compl (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) hbound_summ]
            rw [add_comm]; congr 1
            have hsub := tsum_subtype_eq_of_support_subset
              (f := fun n : ℤ => if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ)
                else ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
                  C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ)))))
              (s := (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ)
              (fun n hn => by
                simp only [Function.mem_support, ne_eq] at hn
                intro hmem; exact hn (if_pos hmem))
            rw [← hsub]
            refine tsum_congr fun ⟨n, hn⟩ => ?_
            exact if_neg (by simpa using hn)
          simp_rw [heq_sub]
          have hsub0 := (tendsto_const_nhds (x := ∑' n : ℤ, ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
            C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ)))))).sub hIcc_tend
          rwa [sub_self] at hsub0
        filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp htail ε hε)] with N hN p hp
        rw [dist_eq_norm]
        have hs_p : Summable (fun n : ℤ => dterm n p) :=
          Summable.of_norm_bounded hbound_summ (fun n => hdterm_bd n p hp)
        have hdiff_eq : (∑' n : ℤ, dterm n p) - dS_N N p =
            ∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else dterm n p := by
          rw [sub_eq_iff_eq_add, add_comm,
            ← Summable.sum_add_tsum_compl (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) hs_p]
          congr 1
          have hsub := tsum_subtype_eq_of_support_subset
            (f := fun n : ℤ => if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℂ × ℂ →L[ℂ] ℂ) else dterm n p)
            (s := (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ)
            (fun n hn => by
              simp only [Function.mem_support, ne_eq] at hn
              intro hmem; exact hn (if_pos hmem))
          rw [← hsub]
          refine tsum_congr fun ⟨n, hn⟩ => ?_
          exact (if_neg (by simpa using hn)).symm
        rw [hdiff_eq]
        have hsum_if : Summable (fun n : ℤ => if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ)
            else ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
              C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))))) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
            (fun n => by split_ifs <;> [positivity; exact le_rfl]) hbound_summ
        have hnorm_if_summ : Summable (fun n : ℤ =>
            ‖if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℂ × ℂ →L[ℂ] ℂ) else dterm n p‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun n => by split_ifs <;> [simp; exact hdterm_bd n p hp]) hsum_if
        have hle1 : ‖∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else dterm n p‖ ≤
            ∑' n : ℤ, ‖if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℂ × ℂ →L[ℂ] ℂ) else dterm n p‖ :=
          norm_tsum_le_tsum_norm hnorm_if_summ
        have hle2 : (∑' n : ℤ, ‖if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℂ × ℂ →L[ℂ] ℂ) else dterm n p‖) ≤
            ∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ)
              else ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
                C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ)))) :=
          Summable.tsum_le_tsum (fun n => by split_ifs <;> [simp; exact hdterm_bd n p hp])
            hnorm_if_summ hsum_if
        have hlt_eps : (∑' n : ℤ, if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ)
            else ((C'_K / r_u0) * Real.exp (-(ν_K / 2) * (|n| : ℝ)) +
              C'_K * ((|n| : ℝ) * Real.exp (-(ν_K / 2) * (|n| : ℝ))))) < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => by split_ifs <;> positivity)] at hN
          exact hN
        exact lt_of_le_of_lt (hle1.trans hle2) hlt_eps
      have hS_pt : ∀ p ∈ W_open, Tendsto (fun N : ℕ => S_N N p) atTop (nhds (Function.uncurry g_bi p)) := by
        intro p hp
        have hsp : Summable (fun n : ℤ => term n p) :=
          Summable.of_norm_bounded ((hsumm_geom (ν_K / 2) (half_pos hν_K)).mul_left C'_K)
            (fun n => hg_term_bd p.1 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hr_K0.le) hp.1))
              p.2 hp.2 n)
        refine hsp.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s => ?_)
        refine ⟨s.sup Int.natAbs, fun N hN n hn => Finset.mem_Icc.mpr ?_⟩
        have hle : n.natAbs ≤ N := (Finset.le_sup hn).trans hN
        rcases n with k | k
        · have hk : k ≤ N := hle; omega
        · have hk : k + 1 ≤ N := hle; omega
      intro p hp
      have hhas := hasFDerivAt_of_tendstoLocallyUniformlyOn hW_open
        hdS_unif.tendstoLocallyUniformlyOn hS_hfd hS_pt hp
      exact hhas.differentiableAt.differentiableWithinAt
    -- Step D: Nonvanishing of `g_bi (u₀, 0)` and shrinking `(r_u, r_0)`
    have hg0_pos : 0 < (g_bi (u₀ : ℂ) 0).re := by
      have hsumm0 : Summable (fun n : ℤ => k_ext n (u₀ : ℂ) * Complex.exp ((n : ℂ) * 0)) :=
        Summable.of_norm_bounded ((hsumm_geom (ν_K / 2) (half_pos hν_K)).mul_left C'_K)
          (fun n => hg_term_bd (u₀ : ℂ) (Metric.mem_closedBall_self hr_K0.le) 0 (Metric.mem_ball_self hr_z0) n)
      have heq_re : (g_bi (u₀ : ℂ) 0).re = ∑' n : ℤ, timeSliceCorr qft.timeSlice u₀ n := by
        dsimp [g_bi]
        rw [Complex.re_tsum hsumm0]
        refine tsum_congr fun n => ?_
        rw [mul_zero, Complex.exp_zero, mul_one, (hk_prop n).2 u₀ hu₀, Complex.ofReal_re]
      rw [heq_re]
      have hnn : ∀ n : ℤ, 0 ≤ timeSliceCorr qft.timeSlice u₀ n := fun n => by
        unfold timeSliceCorr pairCorr
        rw [qft.timeSlice.σ_u_repr u₀ hu₀ n]
        exact integral_nonneg fun E => (Real.exp_pos _).le
      have hsumm_R : Summable (fun n : ℤ => timeSliceCorr qft.timeSlice u₀ n) := by
        have := Complex.reCLM.summable hsumm0
        refine this.congr fun n => ?_
        simp only [Complex.reCLM_apply, mul_zero, Complex.exp_zero, mul_one, (hk_prop n).2 u₀ hu₀,
          Complex.ofReal_re]
      have hge0 : timeSliceCorr qft.timeSlice u₀ 0 ≤ ∑' n : ℤ, timeSliceCorr qft.timeSlice u₀ n :=
        Summable.le_tsum hsumm_R 0 (fun n _ => hnn n)
      have hk0_pos : 0 < timeSliceCorr qft.timeSlice u₀ 0 := by
        unfold timeSliceCorr pairCorr
        rw [qft.timeSlice.σ_u_repr u₀ hu₀ 0]
        simp only [Int.cast_zero, abs_zero, neg_zero, zero_mul, Real.exp_zero]
        haveI := qft.timeSlice.σ_u_finite u₀ hu₀
        have h1 := setIntegral_le_integral (integrable_const (μ := qft.timeSlice.σ_u u₀) (1 : ℝ))
          (Filter.Eventually.of_forall fun _ => zero_le_one) (s := {qft.m u₀})
        rw [MeasureTheory.integral_singleton, Measure.real_def, smul_eq_mul, mul_one] at h1
        exact lt_of_lt_of_le (qft.timeSlice.σ_u_atom_pos u₀ hu₀) h1
      linarith
    have hg0_norm_pos : 0 < ‖g_bi (u₀ : ℂ) 0‖ :=
      lt_of_lt_of_le hg0_pos (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    -- Shrink `r_u` and `r_0` so `‖g_bi u z‖ ≥ ‖g_bi (u₀, 0)‖ / 2`, `B(0, r_0) ⊆ D`, `r_0 < m x`
    have hg_cont0 : ContinuousAt (Function.uncurry g_bi) ((u₀ : ℂ), (0 : ℂ)) :=
      (hg_diff.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        (Set.mk_mem_prod (Metric.mem_ball_self hr_u0) (Metric.mem_ball_self hr_z0)))).continuousAt
    obtain ⟨ρ_g, hρ_g, hρ_g_bd⟩ := Metric.tendsto_nhds_nhds.mp hg_cont0.tendsto
      (‖g_bi (u₀ : ℂ) 0‖ / 2) (half_pos hg0_norm_pos)
    have h0_in_D : (0 : ℂ) ∈ D := hseg_D 0 ⟨le_rfl, hm₀_pos.le⟩
    obtain ⟨ρ_D, hρ_D, hρ_D_sub⟩ := Metric.isOpen_iff.mp hD_open 0 h0_in_D
    have hm_contAt : ContinuousAt qft.m u₀ := hm_cont.continuousAt (Ioi_mem_nhds hu₀)
    obtain ⟨ρ_m, hρ_m, hρ_m_bd⟩ := Metric.tendsto_nhds_nhds.mp hm_contAt.tendsto
      (qft.m u₀ / 2) (half_pos hm₀_pos)
    set r_u : ℝ := min (min r_u0 (δ₁ / 2)) (min (ρ_g / 2) (ρ_m / 2))
    set r_0 : ℝ := min (min r_z0 (ρ_D / 2)) (min (ρ_g / 2) (qft.m u₀ / 4))
    have hr_u : 0 < r_u := lt_min (lt_min hr_u0 (half_pos hδ₁_pos)) (lt_min (half_pos hρ_g) (half_pos hρ_m))
    have hr_0 : 0 < r_0 := lt_min (lt_min hr_z0 (half_pos hρ_D)) (lt_min (half_pos hρ_g) (by positivity))
    have hru_le_u0 : r_u ≤ r_u0 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hru_le_δ1 : r_u ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr0_le_z0 : r_0 ≤ r_z0 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr0_le_D : r_0 ≤ ρ_D / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hD0_sub : Metric.ball (0 : ℂ) r_0 ⊆ D :=
      (Metric.ball_subset_ball (lt_of_le_of_lt hr0_le_D (half_lt_self hρ_D)).le).trans hρ_D_sub
    have hg_lb : ∀ u ∈ Metric.ball (u₀ : ℂ) r_u, ∀ z ∈ Metric.ball (0 : ℂ) r_0,
        ‖g_bi (u₀ : ℂ) 0‖ / 2 ≤ ‖g_bi u z‖ := by
      intro u hu z hz
      have hdist : dist (u, z) ((u₀ : ℂ), (0 : ℂ)) < ρ_g := by
        rw [Prod.dist_eq, max_lt_iff]
        have hu' : dist u (u₀ : ℂ) < ρ_g / 2 :=
          lt_of_lt_of_le (Metric.mem_ball.mp hu) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hz' : dist z (0 : ℂ) < ρ_g / 2 :=
          lt_of_lt_of_le (Metric.mem_ball.mp hz) (le_trans (min_le_right _ _) (min_le_left _ _))
        exact ⟨by linarith, by linarith⟩
      have hcl := hρ_g_bd hdist
      rw [dist_eq_norm] at hcl
      have htri := norm_sub_norm_le (g_bi (u₀ : ℂ) 0) (g_bi u z)
      have hcl' : ‖g_bi (u₀ : ℂ) 0 - g_bi u z‖ < ‖g_bi (u₀ : ℂ) 0‖ / 2 := by
        simpa [Function.uncurry, norm_sub_rev] using hcl
      linarith
    -- Step E: Build the cross function `F_cross` and apply Lemma 4.2 (`ana:cross`) on `K = [0, m u₀]`!
    classical
    let F_cross : ℂ → ℂ → ℂ := fun u z =>
      if z ∈ Metric.ball (0 : ℂ) r_0 then (g_bi u z)⁻¹
      else if u.im = 0 ∧ |u.re - u₀| < r_u then F_u u.re z
      else 0
    set M_cross : ℝ := max M₁ (2 / ‖g_bi (u₀ : ℂ) 0‖)
    have hM_cross_nn : 0 ≤ M_cross := le_trans hM₁_pos.le (le_max_left _ _)
    have hFcross_real : ∀ x : ℝ, |x - u₀| < r_u → ∀ z ∈ D, F_cross (x : ℂ) z = F_u x z := by
      intro x hx z hz
      have hx_I : x ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁) := by
        have h1 := abs_lt.mp hx; exact ⟨by linarith, by linarith⟩
      have hx_pos : 0 < x := by linarith [hx_I.1, hδ₁_le, hδ₁_gap_lt]
      have hmx_gt : r_0 < qft.m x := by
        have hru_ρm : r_u ≤ ρ_m / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have h1 := hρ_m_bd (x := x) (by rw [Real.dist_eq]; linarith)
        rw [Real.dist_eq] at h1
        have hr0_m : r_0 ≤ qft.m u₀ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [(abs_lt.mp h1).1]
      dsimp [F_cross]
      split_ifs with hz0 hcond
      · have hz_re : |z.re| < qft.m x :=
          lt_of_le_of_lt (Complex.abs_re_le_norm z)
            (lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hz0) hmx_gt)
        rw [(hF_u x hx_I).2.2.1 z hz hz_re]
        congr 1
        dsimp [g_bi, stieltjesSeries]
        refine tsum_congr fun n => ?_
        rw [(hk_prop n).2 x hx_pos]
      · rfl
      · exfalso
        exact hcond (by simpa using hx)
    let K_seg : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) (qft.m u₀)
    have hK_comp : IsCompact K_seg := isCompact_Icc.image Complex.continuous_ofReal
    have hK_sub : K_seg ⊆ D := by rintro _ ⟨t, ht, rfl⟩; exact hseg_D t ht
    obtain ⟨r_K, D_K, F_ext, hr_K, hr_K_le, hD_K_open, hK_sub_DK, hDK_sub_D,
        hFext_diff, _, hFext_real⟩ :=
      lemma_4_2_cross hr_u hM_cross_nn Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr_0⟩
        hD_open hD_conn hD0_sub hK_comp hK_sub F_cross
        (by
          intro p hp
          have hhd := (hg_diff.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
            (Set.mk_mem_prod (Metric.ball_subset_ball hru_le_u0 hp.1)
              (Metric.ball_subset_ball hr0_le_z0 hp.2))))
          have hne : g_bi p.1 p.2 ≠ 0 :=
            norm_pos_iff.mp (lt_of_lt_of_le (half_pos hg0_norm_pos) (hg_lb p.1 hp.1 p.2 hp.2))
          have hinv_d : DifferentiableAt ℂ (fun q : ℂ × ℂ => (g_bi q.1 q.2)⁻¹) p := hhd.inv hne
          have hev : Function.uncurry F_cross =ᶠ[𝓝 p] (fun q : ℂ × ℂ => (g_bi q.1 q.2)⁻¹) := by
            filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hp] with q hq
            dsimp [Function.uncurry, F_cross]; rw [if_pos hq.2]
          exact (hinv_d.congr_of_eventuallyEq hev).differentiableWithinAt)
        (by
          intro u hu z hz
          simp only [F_cross, hz, ↓reduceIte, norm_inv]
          have hlb := hg_lb u hu z hz
          calc ‖g_bi u z‖⁻¹ ≤ (‖g_bi (u₀ : ℂ) 0‖ / 2)⁻¹ := inv_anti₀ (half_pos hg0_norm_pos) hlb
            _ = 2 / ‖g_bi (u₀ : ℂ) 0‖ := by field_simp [hg0_norm_pos.ne']
            _ ≤ M_cross := le_max_right _ _)
        (by
          intro x hx
          have hx_I : x ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁) := by
            have h1 := abs_lt.mp hx; exact ⟨by linarith, by linarith⟩
          exact (hF_u x hx_I).1.congr fun z hz => hFcross_real x hx z hz)
        (by
          intro x hx z hz
          have hx_I : x ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁) := by
            have h1 := abs_lt.mp hx; exact ⟨by linarith, by linarith⟩
          rw [hFcross_real x hx z hz]
          exact ((hF_u x hx_I).2.1 z hz).trans (le_max_left _ _))
    -- Step F: Real-analytic implicit function theorem at `(u₀, m u₀)`!
    have hmu0_in_DK : (qft.m u₀ : ℂ) ∈ D_K := hK_sub_DK ⟨qft.m u₀, ⟨hm₀_pos.le, le_rfl⟩, rfl⟩
    obtain ⟨R_z, hR_z, hball_z_DK⟩ := Metric.isOpen_iff.mp hD_K_open (qft.m u₀ : ℂ) hmu0_in_DK
    have hFext_anaC : AnalyticAt ℂ (Function.uncurry F_ext) ((u₀ : ℂ), (qft.m u₀ : ℂ)) :=
      analyticAt_of_differentiableOn_prod_C hr_K hR_z
        (hFext_diff.mono (Set.prod_mono subset_rfl hball_z_DK))
    -- Restrict to real variables `f_real (x, y) = (F_ext (x : ℂ) (y : ℂ)).re`
    let f_real : ℝ × ℝ → ℝ := fun p => (F_ext (p.1 : ℂ) (p.2 : ℂ)).re
    let emb : ℝ × ℝ →L[ℝ] ℂ × ℂ :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hf_real_ana : AnalyticAt ℝ f_real (u₀, qft.m u₀) := by
      have h1 : AnalyticAt ℝ (Function.uncurry F_ext) (emb (u₀, qft.m u₀)) :=
        hFext_anaC.restrictScalars
      have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ => Function.uncurry F_ext (emb p)) (u₀, qft.m u₀) :=
        h1.comp (emb.analyticAt (u₀, qft.m u₀))
      exact (Complex.reCLM.analyticAt _).comp h2
    have hmu_ev_DK : ∀ᶠ x : ℝ in 𝓝 u₀, |x - u₀| < r_K ∧ (qft.m x : ℂ) ∈ D_K := by
      have h1 : ∀ᶠ x : ℝ in 𝓝 u₀, |x - u₀| < r_K := by
        filter_upwards [Metric.ball_mem_nhds u₀ hr_K] with x hx
        simpa [Metric.mem_ball, Real.dist_eq] using hx
      have h2 : ∀ᶠ x : ℝ in 𝓝 u₀, (qft.m x : ℂ) ∈ D_K :=
        (Complex.continuous_ofReal.continuousAt.comp hm_contAt).eventually
          (hD_K_open.mem_nhds hmu0_in_DK)
      exact h1.and h2
    have hf_real_zero : ∀ᶠ x : ℝ in 𝓝 u₀, f_real (x, qft.m x) = 0 := by
      filter_upwards [hmu_ev_DK] with x ⟨hxK, hmxDK⟩
      have hx_I : x ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁) := by
        have h1 := abs_lt.mp (lt_of_lt_of_le hxK hr_K_le)
        exact ⟨by linarith, by linarith⟩
      dsimp [f_real]
      rw [hFext_real x hxK (qft.m x : ℂ) hmxDK,
        hFcross_real x (lt_of_lt_of_le hxK hr_K_le) (qft.m x : ℂ) (hDK_sub_D hmxDK),
        (hF_u x hx_I).2.2.2.2.1, Complex.zero_re]
    have hf_real_0 : f_real (u₀, qft.m u₀) = 0 := hf_real_zero.self_of_nhds
    -- Nonvanishing partial derivative `∂_y f_real (u₀, m u₀) = -(Z_f u₀)⁻¹ ≠ 0`
    have hf_real_dy : deriv (fun y : ℝ => f_real (u₀, y)) (qft.m u₀) ≠ 0 := by
      have hu0_I : u₀ ∈ Set.Icc (u₀ - δ₁) (u₀ + δ₁) := ⟨by linarith, by linarith⟩
      have hev_y : (fun y : ℝ => f_real (u₀, y)) =ᶠ[𝓝 (qft.m u₀)]
          (fun y : ℝ => (F_u u₀ (y : ℂ)).re) := by
        have hopen_R : IsOpen ((fun y : ℝ => (y : ℂ)) ⁻¹' D_K) :=
          hD_K_open.preimage Complex.continuous_ofReal
        filter_upwards [hopen_R.mem_nhds hmu0_in_DK] with y hy
        dsimp [f_real]
        rw [hFext_real u₀ (by simp [hr_K]) (y : ℂ) hy,
          hFcross_real u₀ (by simp [hr_u]) (y : ℂ) (hDK_sub_D hy)]
      have hFu_hd : HasDerivAt (F_u u₀) (-((qft.timeSlice.σ_u u₀ {qft.m u₀}).toReal : ℂ)⁻¹) (qft.m u₀ : ℂ) := by
        have hdiff := (hF_u u₀ hu0_I).1.differentiableAt (hD_open.mem_nhds (hDK_sub_D hmu0_in_DK))
        rw [← (hF_u u₀ hu0_I).2.2.2.2.2]
        exact hdiff.hasDerivAt
      have hcomp_R : HasDerivAt (fun y : ℝ => (F_u u₀ (y : ℂ)).re)
          (-((qft.timeSlice.σ_u u₀ {qft.m u₀}).toReal)⁻¹) (qft.m u₀) := by
        have h1 : HasDerivAt (fun y : ℝ => F_u u₀ (y : ℂ))
            (-((qft.timeSlice.σ_u u₀ {qft.m u₀}).toReal : ℂ)⁻¹) (qft.m u₀) :=
          hFu_hd.comp_ofReal
        have h2 := Complex.reCLM.hasFDerivAt.comp (qft.m u₀) h1.hasFDerivAt
        have h3 : HasDerivAt (fun y : ℝ => (F_u u₀ (y : ℂ)).re)
            (Complex.reCLM (-((qft.timeSlice.σ_u u₀ {qft.m u₀}).toReal : ℂ)⁻¹)) (qft.m u₀) := by
          simpa [Function.comp_def] using h2.hasDerivAt
        simpa using h3
      rw [hev_y.deriv_eq, hcomp_R.deriv]
      exact neg_ne_zero.mpr (inv_ne_zero (qft.timeSlice.σ_u_atom_pos u₀ hu₀).ne')
    exact hf_real_ana.analyticAt_of_implicit_scalar hf_real_0 hf_real_dy rfl hm_contAt hf_real_zero
  -- 4. Deduce `(-∞, 0)` branch by evenness `m(-u) = m(u)`
  have hana_neg : AnalyticOnNhd ℝ qft.m (Set.Iio 0) := by
    intro u hu
    have heq : qft.m = fun v => qft.m (-v) := by ext v; exact (qft.m_even v).symm
    rw [heq]
    exact (hana_pos (-u) (neg_pos.mpr hu)).comp (analyticAt_id.neg)
  have hanti_neg : AntitoneOn qft.m (Set.Iio 0) := by
    intro u₁ hu₁ u₂ hu₂ hle
    rw [← qft.m_even u₁, ← qft.m_even u₂]
    exact hmono (neg_pos.mpr hu₂) (neg_pos.mpr hu₁) (neg_le_neg hle)
  exact ⟨hana_pos, hmono, qft.m_even, hana_neg, hanti_neg,
    fun hIsing => (prop_4_3_growth_and_strict_mono qft ig hana_pos).1 hIsing⟩

end ContinuumAnalyticMass
